from __future__ import annotations
import argparse
import enum
import importlib
import pathlib
import sys
import traceback
from types import ModuleType
from typing import Optional, Callable, Any, TypedDict, Union, NamedTuple, cast
from c2po import log, cpt, util


class ReturnCode(enum.Enum):
    SUCCESS = 0
    ERROR = 1
    BAD_ARGS = 2
    FILE_NOT_FOUND = 3
    PARSE_ERROR = 4
    GUARD_CONDITION_NOT_MET = 5
    SHLEX_ERROR = 6
    NO_STATE_TO_POP = 7
    UNKNOWN_COMMAND = 8
    UNKNOWN_RESULT_TYPE = 9
    ARGPARSE_EXIT = 10
    ASSEMBLY_ERROR = 11

    def is_error(self) -> bool:
        return self.value >= 1


class _CommandOptionRequired(TypedDict):
    name: str
    description: str
    required: bool
    type: type
    default: Optional[Any]
    choices: Optional[list[Any]]


class CommandOption(_CommandOptionRequired, total=False):
    """A CommandOption is an option for a command.

    Values:
        - `name`: The name of the option
        - `description`: The description of the option
        - `type`: The type of the option
        - `default`: The default value of the option, optional and will be used if the option is not provided. The type of the default value must be the same as `type`.
        - `choices`: The choices of the option, optional and will be used if the option is provided. The type of the choices must be the same as `type`. If `default` is provided, it must be in `choices`.
        - `multiple`: Optional, defaults to False. If True, the option may be given more than once and its value is the list of all values given (an empty list if it is not given). Only valid for non-required, non-boolean options, and `default` must be None.
    """

    multiple: bool


class CommandGuard(NamedTuple):
    name: str
    predicate: Callable[[cpt.Program, cpt.Context], bool]


VALID_PROGRAM = CommandGuard(name="valid program", predicate=cpt.is_valid_program)
VALID_SIGNAL_MAPPING = CommandGuard(
    name="valid signal mapping", predicate=cpt.has_valid_signal_mapping
)
WELL_TYPED = CommandGuard(name="well-typed", predicate=cpt.is_well_typed_program)
DESUGARED = CommandGuard(name="desugared", predicate=cpt.is_desugared)
VALID_SCQ_SIZES = CommandGuard(
    name="valid SCQ sizes", predicate=cpt.has_valid_scq_sizes
)
COMPUTED_ATOMICS = CommandGuard(
    name="computed atomics", predicate=cpt.has_computed_atomics
)
ONLY_BINARY_OPERATORS = CommandGuard(
    name="only binary operators", predicate=cpt.is_only_binary_operators
)
NO_EXTENDED_OPERATORS = CommandGuard(
    name="no extended operators", predicate=cpt.has_no_extended_operators
)
PURE_MLTL = CommandGuard(
    name="pure MLTL", predicate=cpt.is_pure_mltl
)
ATOMIC_CONSISTENT_SIGNAL_MAPPING = CommandGuard(
    name="atomic ID consistent with signal ID, try running compute_atomics after parse_map",
    predicate=cpt.has_atomic_consistent_signal_mapping,
)
ASSEMBLED = CommandGuard(name="assembled", predicate=cpt.is_assembled)

# Dependency graph of guard conditions.
GUARD_DEPENDENCIES: dict[CommandGuard, list[CommandGuard]] = {
    VALID_PROGRAM: [],
    VALID_SIGNAL_MAPPING: [],
    WELL_TYPED: [VALID_PROGRAM],
    DESUGARED: [WELL_TYPED],
    VALID_SCQ_SIZES: [DESUGARED],
    COMPUTED_ATOMICS: [DESUGARED],
    ONLY_BINARY_OPERATORS: [DESUGARED],
    NO_EXTENDED_OPERATORS: [DESUGARED],
    PURE_MLTL: [DESUGARED],
    ATOMIC_CONSISTENT_SIGNAL_MAPPING: [VALID_SIGNAL_MAPPING, COMPUTED_ATOMICS],
    ASSEMBLED: [
        VALID_PROGRAM,
        VALID_SIGNAL_MAPPING,
        DESUGARED,
        VALID_SCQ_SIZES,
        COMPUTED_ATOMICS,
        ONLY_BINARY_OPERATORS,
        NO_EXTENDED_OPERATORS,
        ATOMIC_CONSISTENT_SIGNAL_MAPPING,
    ],
}


class Command:
    """
    A Command is a function that can be executed with a program, context, and options.
    The function can return a boolean indicating success or failure, or an object, which will be added to the interpreter locals.
    For example, a parse command might return a Program object which will be added to the interpreter locals.
    """

    def __init__(
        self,
        name: str,
        description: str,
        options: list[CommandOption] = [],
        func: Callable[
            [cpt.Program, cpt.Context, dict[str, Any]],
            Union[ReturnCode, cpt.Program, None, tuple[Command, CommandGuard]],
        ] = lambda program, context, options: ReturnCode.SUCCESS,
        guards: list[CommandGuard] = [],
    ):
        """Initialize the Command with a name, options, function, guards, and set of commands that are invalidated by this command.

        Args:
            `name`: The name of the command
            `description`: The description of the command
            `options`: List of CommandOptions
            `func`: Function with signature (program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> (ReturnCode | cpt.Program | None)
            `guards`: A list of CommandGuards that must be executed before this command can be executed.
        """
        self.name = name
        self.description = description
        self.options = options
        self.func = func
        self.guards = guards

        self.argparser = argparse.ArgumentParser(prog=name, description=description)
        processed_options = set()
        for option in options:
            if (
                option.get("default") is not None
                and type(option["default"]) is not option["type"]
            ):
                raise ValueError(
                    f"Default value for {option['name']} is not of type {option['type']}: {type(option['default'])}"
                )

            if option["name"] in processed_options:
                continue
            processed_options.add(option["name"])

            name = option["name"] if option["required"] else ("--" + option["name"])

            if option.get("multiple", False):
                if option["required"] or option["type"] is bool or option["default"] is not None:
                    raise ValueError(
                        f"Option {option['name']} allows multiple values, so it must be non-required, non-boolean, and have no default"
                    )
                # A fresh list per parse: argparse's "append" action would mutate a list default.
                self.argparser.add_argument(
                    name,
                    help=option["description"],
                    type=option["type"],
                    action="append",
                    default=None,
                    choices=option["choices"],
                )
            elif option["type"] is bool:
                # All boolean options are optional therefore we use BooleanOptionalAction
                # This allows specifying both "--<name>" and "--no-<name>"
                self.argparser.add_argument(
                    name,
                    help=option["description"],
                    action=argparse.BooleanOptionalAction,
                    default=option["default"],
                )
            elif option["choices"] is not None:
                self.argparser.add_argument(
                    name,
                    help=option["description"],
                    type=option["type"],
                    default=option["default"],
                    choices=option["choices"],
                )
            else:
                self.argparser.add_argument(
                    name,
                    help=option["description"],
                    type=option["type"],
                    default=option["default"],
                )

    def check_guards(
        self, program: cpt.Program, context: cpt.Context
    ) -> Optional[CommandGuard]:
        """Check that the guard conditions are valid for the given program and context.
        Traverse the dependency graph of guard conditions and check that all dependencies are met.
        If any guard condition is not met, return the guard condition that is not met.
        If all guard conditions are met, return None.

        Args:
            `program`: The program to check the guard conditions for
            `context`: The context to check the guard conditions for

        Returns:
            The guard condition that is not met if any guard condition is not met, None otherwise.
        """
        # Recursively check all dependencies. No need for iterative approach because the dependency
        # graph is not very deep.
        for guard in self.guards:
            if not guard.predicate(program, context):
                return guard
            for dependency in GUARD_DEPENDENCIES[guard]:
                if not dependency.predicate(program, context):
                    return dependency
        return None

    def parse_args(self, args: list[str]) -> dict[str, Any]:
        """
        Parse the command arguments and return a dictionary of options.
        Convert all hyphenated options to underscored options for consistency.
        argparse does this automatically for non-positional arguments, so we do it for positional arguments as well.
        For example, "--mission-time" becomes "mission_time".
        """
        parsed = {
            name.replace("-", "_"): value
            for name, value in vars(self.argparser.parse_args(args)).items()
        }
        for option in self.options:
            name = option["name"].replace("-", "_")
            if option.get("multiple", False) and parsed.get(name) is None:
                parsed[name] = []
        return parsed

    def execute(
        self, program: cpt.Program, context: cpt.Context, options: dict[str, Any]
    ) -> Union[ReturnCode, cpt.Program, None, tuple[Command, CommandGuard]]:
        log.debug(1, f"executing {self.name} {self.parsed_options_to_str(options)}")
        log.set_current_command_name(self.name)
        try:
            result = self.func(program, context, options)
            log.reset_current_command_name()
            return result
        except Exception as e:
            log.reset_current_command_name()
            log.internal(
                f"unexpected error executing {self.name}: {e}", traceback.format_exc()
            )
            return ReturnCode.ERROR

    def __hash__(self) -> int:
        return hash(self.name)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Command):
            return self.name == other.name
        return False

    def parsed_options_to_str(self, options: dict[str, Any]) -> str:
        s = ""
        for option in self.options:
            name = option["name"].replace("-", "_")
            if name in options:
                s += f"{name}={options[name]} "
            else:
                s += f"{name}={option['default']} "
        return s

    def __str__(self) -> str:
        return self.name

    def __repr__(self) -> str:
        return f"Command(name={self.name}, description={self.description}, options={self.options}, func={self.func})"


class CompositeCommand(Command):
    """
    A CompositeCommand is a list of Commands that can be executed in order.
    All options are passed to every sub-command.
    """

    def __init__(
        self,
        name: str,
        description: str,
        commands: list[Command],
        guards: list[CommandGuard],
    ):
        options = [option for command in commands for option in command.options]
        super().__init__(
            name=name,
            description=description,
            options=options,
            func=self.execute,
            guards=guards,
        )
        self.commands = commands

    def execute(
        self, program: cpt.Program, context: cpt.Context, options: dict[str, Any]
    ) -> Union[ReturnCode, cpt.Program, None, tuple[Command, CommandGuard]]:
        """
        Execute the sub-commands in order with short-circuiting.
        `options` are passed to every sub-command.
        If a sub-command returns None or a ReturnCode other than ReturnCode.SUCCESS, the execution is short-circuited and the result is returned.
        Returns a ReturnCode.SUCCESS if all sub-commands were executed successfully.
        """
        for command in self.commands:
            failed_guard = command.check_guards(program, context)
            if failed_guard is not None:
                return (command, failed_guard)
            result = command.execute(program, context, options)
            if result is None or result != ReturnCode.SUCCESS:
                return result
        return ReturnCode.SUCCESS

    def check_guards(
        self, program: cpt.Program, context: cpt.Context
    ) -> Optional[CommandGuard]:
        """Check that the guard conditions are valid for the first sub-command."""
        return self.commands[0].check_guards(program, context)

    def __str__(self) -> str:
        return "\n".join([str(command) for command in self.commands])

    def __repr__(self) -> str:
        return "\n".join([repr(command) for command in self.commands])


class CommandRegistry:
    """
    A CommandRegistry is a registry of valid C2PO commands.
    Commands are added to the registry by adding them to the set of valid commands.
    """

    commands: list[Command] = []

    @staticmethod
    def register(command: Command) -> bool:
        """Register a command with the CommandRegistry.

        Args:
            `command`: The command to register

        Returns:
            False if the command already exists, True otherwise.
        """
        if command.name in [command.name for command in CommandRegistry.commands]:
            return False
        CommandRegistry.commands.append(command)
        CommandRegistry.commands.sort(key=lambda x: x.name)
        return True

    @staticmethod
    def get(name: str) -> Optional[Command]:
        """Return the registered command named `name`, or None if there is none."""
        for command in CommandRegistry.commands:
            if command.name == name:
                return command
        return None


def help() -> ReturnCode:
    """Command to print the help message."""
    print("Available commands:")
    for cmd in CommandRegistry.commands:
        print(f"  - {cmd.name}: {cmd.description}")
    print(
        "Use '<command> -h' or '<command> --help' for more information about a specific command."
    )
    return ReturnCode.SUCCESS


help_command = Command(
    name="help",
    description="Print the help message",
    options=[],
    func=lambda program, context, options: help(),
    guards=[],
)
CommandRegistry.register(help_command)


def set_log_level(options: dict[str, Any]) -> ReturnCode:
    """Command to set the log level.

    `options` is the global options dictionary.
    """
    log.set_log_level(int(options["log_level"]))
    return ReturnCode.SUCCESS


set_log_level_command = Command(
    name="set_log_level",
    description="Set the log level",
    options=[
        {
            "name": "log_level",
            "description": "The log level",
            "required": True,
            "type": int,
            "default": 0,
            "choices": None,
        }
    ],
    func=lambda program, context, options: set_log_level(options),
    guards=[],
)
CommandRegistry.register(set_log_level_command)


def set_debug() -> ReturnCode:
    log.set_log_level(5)
    return ReturnCode.SUCCESS


set_debug_command = Command(
    name="set_debug",
    description="Set debug (set log level to maximum value)",
    options=[],
    func=lambda program, context, options: set_debug(),
    guards=[],
)
CommandRegistry.register(set_debug_command)


def suppress_warnings() -> ReturnCode:
    """Command to suppress warnings."""
    log.set_suppress_warnings()
    return ReturnCode.SUCCESS

suppress_warnings_command = Command(
    name="suppress_warnings",
    description="Suppress warnings",
    options=[],
    func=lambda program, context, options: suppress_warnings(),
    guards=[],
)
CommandRegistry.register(suppress_warnings_command)


def set_egglog_path(context: cpt.Context, options: dict[str, Any]) -> ReturnCode:
    """Command to set the egglog path.

    `options` is a dictionary containing the following key:
        - `egglog-path`: The egglog path
    """
    egglog_path = options["egglog_path"]
    context.egglog_path = egglog_path
    return ReturnCode.SUCCESS

set_egglog_path_command = Command(
    name="set_egglog_path",
    description="Set the path to the egglog executable",
    options=[
        {
            "name": "egglog-path",
            "description": "Path to egglog executable",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        }
    ],
    func=lambda program, context, options: set_egglog_path(context, options),
    guards=[],
)
CommandRegistry.register(set_egglog_path_command)


def set_smt_solver_path(context: cpt.Context, options: dict[str, Any]) -> ReturnCode:
    """Command to set the SMT solver path.

    `options` is a dictionary containing the following key:
        - `smt-solver-path`: The SMT solver path
    """
    smt_solver_path = options["smt_solver_path"]
    context.smt_solver_path = smt_solver_path
    return ReturnCode.SUCCESS

set_smt_solver_path_command = Command(
    name="set_smt_solver_path",
    description="Set the path to the SMT solver executable",
    options=[
        {
            "name": "smt-solver-path",
            "description": "Path to SMT solver executable, or its name if it is in PATH",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        }
    ],
    func=lambda program, context, options: set_smt_solver_path(context, options),
    guards=[],
)
CommandRegistry.register(set_smt_solver_path_command)


def set_r2u2_c_path(context: cpt.Context, options: dict[str, Any]) -> ReturnCode:
    """Command to set the R2U2 C directory.

    `options` is a dictionary containing the following key:
        - `r2u2-c-path`: The R2U2 C directory
    """
    r2u2_c_path = options["r2u2_c_path"]
    context.r2u2_c_path = r2u2_c_path
    return ReturnCode.SUCCESS


set_r2u2_c_path_command = Command(
    name="set_r2u2_c_path",
    description="Set the directory containing the R2U2 C code",
    options=[
        {
            "name": "r2u2-c-path",
            "description": "Directory containing the R2U2 C code",
            "required": True,
            "type": str,
            "default": str(util.C2PO_SRC_DIR / ".." / ".." / "monitors" / "c"),
            "choices": None,
        }
    ],
    func=lambda program, context, options: set_r2u2_c_path(context, options),
    guards=[],
)
CommandRegistry.register(set_r2u2_c_path_command)


def set_r2u2_bin_path(context: cpt.Context, options: dict[str, Any]) -> ReturnCode:
    """Command to set the R2U2 binary path.

    `options` is a dictionary containing the following key:
        - `r2u2-bin-path`: The R2U2 binary path
    """
    r2u2_bin_path = options["r2u2_bin_path"]
    context.r2u2_bin_path = r2u2_bin_path
    return ReturnCode.SUCCESS


set_r2u2_bin_path_command = Command(
    name="set_r2u2_bin_path",
    description="Set the path to the R2U2 binary",
    options=[
        {
            "name": "r2u2-bin-path",
            "description": "Path to R2U2 binary",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        }
    ],
    func=lambda program, context, options: set_r2u2_bin_path(context, options),
    guards=[],
)
CommandRegistry.register(set_r2u2_bin_path_command)


def enable_booleanizer(context: cpt.Context) -> ReturnCode:
    """Command to enable the booleanizer.

    `context` is the context object.
    """
    context.enable_booleanizer = True
    return ReturnCode.SUCCESS


enable_booleanizer_command = Command(
    name="enable_booleanizer",
    description="Enable Booleanizer expressions",
    options=[],
    func=lambda program, context, options: enable_booleanizer(context),
    guards=[],
)
CommandRegistry.register(enable_booleanizer_command)


def disable_booleanizer(context: cpt.Context) -> ReturnCode:
    """Command to disable the booleanizer.

    `context` is the context object.
    """
    context.enable_booleanizer = False
    return ReturnCode.SUCCESS


disable_booleanizer_command = Command(
    name="disable_booleanizer",
    description="Disable Booleanizer expressions",
    options=[],
    func=lambda program, context, options: disable_booleanizer(context),
    guards=[],
)
CommandRegistry.register(disable_booleanizer_command)


def set_mission_time(context: cpt.Context, options: dict[str, Any]) -> ReturnCode:
    """Command to set the mission time.

    `context` is the context object.
    `options` is a dictionary containing the following key:
        - `mission-time`: The mission time
    """
    context.set_mission_time(options["mission_time"])
    return ReturnCode.SUCCESS


set_mission_time_command = Command(
    name="set_mission_time",
    description="Set the mission time",
    options=[
        {
            "name": "mission-time",
            "description": "Set the mission time (M variable)",
            "required": True,
            "type": int,
            "default": None,
            "choices": None,
        }
    ],
    func=lambda program, context, options: set_mission_time(context, options),
    guards=[],
)
CommandRegistry.register(set_mission_time_command)


def print_program_c2po(program: cpt.Program) -> ReturnCode:
    print(program)
    return ReturnCode.SUCCESS


print_program_c2po_command = Command(
    name="print_c2po",
    description="Print the C2PO representation of the program",
    options=[],
    func=lambda program, context, options: print_program_c2po(program),
    guards=[],
)
CommandRegistry.register(print_program_c2po_command)


def print_program_mltl(program: cpt.Program, context: cpt.Context) -> ReturnCode:
    content = cpt.to_mltl_std(program, context)
    if content == "":
        log.error("failed to generate MLTL standard representation")
        return ReturnCode.ERROR
    print(content[:-1])  # Remove the trailing newline
    return ReturnCode.SUCCESS


print_program_mltl_command = Command(
    name="print_mltl",
    description="Print the MLTL representation of the program",
    options=[],
    func=lambda program, context, options: print_program_mltl(program, context),
    guards=[COMPUTED_ATOMICS],
)
CommandRegistry.register(print_program_mltl_command)


def print_program_prefix(program: cpt.Program) -> ReturnCode:
    for spec in program.get_specs():
        print(cpt.to_prefix_str(spec))
    return ReturnCode.SUCCESS


print_program_prefix_command = Command(
    name="print_prefix",
    description="Print the prefix representation each specification in the program",
    options=[],
    func=lambda program, context, options: print_program_prefix(program),
    guards=[],
)
CommandRegistry.register(print_program_prefix_command)


def print_stats(program: cpt.Program, context: cpt.Context, options: dict[str, Any]) -> ReturnCode:
    """Command to print the statistics. Does not print a newline at the end.
    Also computes the DAG size and number of temporal operators in the program.

    `context` is the context object.
    `options` is a dictionary containing the following key:
        - `format`: The format string to use for the statistics
    """
    specs = program.get_specs()
    if specs:
        context.stats.first_formula_string = str(cast(cpt.Formula, specs[0]).get_expr())
    else:
        context.stats.first_formula_string = ""
    context.stats.total_dag_size = program.get_dag_size(context)
    context.stats.num_temporal_operators = program.get_num_temporal_operators(context)
    print(context.stats.format(options["format"]), end="")
    return ReturnCode.SUCCESS


print_stats_command = Command(
    name="print_stats",
    description="Print the statistics according to the given format string",
    options=[
        {
            "name": "format",
            "description": "The format string to use for the statistics. Run `print_stats_format` to see the valid placeholders and escape sequences.",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        },
    ],
    func=print_stats,
    guards=[],
)
CommandRegistry.register(print_stats_command)


def print_stats_format(context: cpt.Context) -> ReturnCode:
    print(context.stats.get_help_message())
    return ReturnCode.SUCCESS


print_stats_format_command = Command(
    name="print_stats_format",
    description="Print the possible placeholders and escape sequences in the format string for the statistics",
    options=[],
    func=lambda program, context, options: print_stats_format(context),
    guards=[],
)
CommandRegistry.register(print_stats_format_command)


def echo(options: dict[str, Any]) -> ReturnCode:
    """Command to echo the given text.

    `options` is a dictionary containing the following key:
        - `text`: The text to echo
    """
    print(options["text"])
    return ReturnCode.SUCCESS

echo_command = Command(
    name="echo",
    description="Echo the given text",
    options=[
        {
            "name": "text",
            "description": "The text to echo",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        }
    ],
    func=lambda program, context, options: echo(options),
    guards=[],
)
CommandRegistry.register(echo_command)


# Plugins loaded so far, keyed by the module's import name.
loaded_plugins: dict[str, ModuleType] = {}


def load_plugin(plugin: str) -> ReturnCode:
    """Command to load a plugin.

    A plugin is a Python module that, when imported, registers commands with
    `CommandRegistry.register` (and optionally statistics with `stats.register_stat`). `plugin` is
    either a dotted module name importable from `sys.path`, or a path to a `.py` file or a package
    directory. Loading the same plugin more than once is a no-op.
    """
    path = pathlib.Path(plugin).expanduser()
    is_path = path.suffix == ".py" or path.is_dir() or "/" in plugin

    if is_path:
        path = path.resolve()
        if not path.exists():
            log.error(f"plugin not found: {plugin}")
            return ReturnCode.FILE_NOT_FOUND
        module_name = path.stem if path.is_file() else path.name
        # Import by name with the parent directory on sys.path so that imports within a plugin
        # package work as usual.
        parent = str(path.parent)
        if parent not in sys.path:
            sys.path.insert(0, parent)
        existing = sys.modules.get(module_name)
        if existing is not None and existing not in loaded_plugins.values():
            log.error(f"cannot load plugin '{plugin}': module name '{module_name}' is already in use")
            return ReturnCode.ERROR
    else:
        module_name = plugin

    if module_name in loaded_plugins:
        return ReturnCode.SUCCESS

    try:
        module = importlib.import_module(module_name)
    except ImportError as e:
        log.error(f"could not import plugin '{plugin}': {e}")
        return ReturnCode.ERROR
    except Exception as e:
        log.internal(f"error while loading plugin '{plugin}': {e}", traceback.format_exc())
        return ReturnCode.ERROR

    loaded_plugins[module_name] = module
    log.debug(1, f"loaded plugin '{module_name}' from {getattr(module, '__file__', None)}")
    return ReturnCode.SUCCESS


load_plugin_command = Command(
    name="load_plugin",
    description="Load a plugin module that registers additional commands",
    options=[
        {
            "name": "plugin",
            "description": "Dotted module name importable from the Python path, or a path to a .py file or package directory (relative paths in scripts are resolved from the script's directory)",
            "required": True,
            "type": str,
            "default": None,
            "choices": None,
        }
    ],
    func=lambda program, context, options: load_plugin(options["plugin"]),
    guards=[],
)
CommandRegistry.register(load_plugin_command)
