# Plugins

A plugin is a Python module or package that adds commands to C2PO without changing C2PO itself.
When C2PO imports a plugin, the plugin's top-level code registers new commands, and optionally new
statistics. Those commands then work like built-in ones: you can run them in a
[script or the REPL](./repl.md), pass them options, and see them in `help`.

## Loading a Plugin

There are two ways to load a plugin:

- **On the command line**, with `--plugin`. You can give it more than once, and it works with any
  mode (`--script`, `--interactive`, or a spec file):

      python3 c2po.py --plugin path/to/my_plugin.py --script run.cmd

- **In a script or the REPL**, with the [`load_plugin`](./commands.md) command:

      c2po> load_plugin path/to/my_plugin.py

Both accept any of the following:

- a path to a `.py` file
- a path to a package directory (a directory containing `__init__.py`)
- a dotted module name that Python can already import, for example a package installed with `pip`
  or a module on `PYTHONPATH`

In a script, a relative path is resolved from the script file's directory. Loading the same plugin
more than once does nothing after the first load.

C2PO imports a plugin by file path using the file or directory name as the module name. If another
Python module with that name is already loaded (for example, a plugin called `log.py`), C2PO reports
an error instead of loading it. Rename the plugin to avoid the clash.

## Writing a Plugin

A plugin uses the following parts of C2PO:

| Name | Purpose |
|------|---------|
| `c2po.command.Command` | Defines a command: its name, description, options, function, and guards. |
| `c2po.command.CommandRegistry.register` | Adds a command. Returns `False`, and adds nothing, if a command with that name already exists. |
| `c2po.command.ReturnCode` | The status a command function returns, such as `SUCCESS` or `ERROR`. |
| `c2po.command.CommandGuard` and the guard constants | Conditions that must hold before the command runs (see [Guards](#guards)). |
| `c2po.stats.register_stat` | Adds a statistic that `print_stats` can print. |
| `context.stats.get_stat` / `set_stat` | Read and write a statistic from inside a command. |

### The command function

The function receives the current program, its context, and a dictionary of parsed options:

```python
def my_command(program: cpt.Program, context: cpt.Context, options: dict[str, Any]):
    ...
```

It should return one of:

- a `ReturnCode`: `ReturnCode.SUCCESS`, or an error code if the command failed
- a `cpt.Program`: this replaces the current program, the way the parse commands do

If the function raises an exception, C2PO reports it as an internal error and the command returns
`ReturnCode.ERROR`.

### Options

Each option is a dictionary with these keys:

| Key | Meaning |
|-----|---------|
| `name` | The option's name. A hyphenated name such as `word-size` appears in `options` as `word_size`. |
| `description` | Help text shown by `<command> --help`. |
| `required` | `True` for a positional argument, `False` for a `--name` flag. |
| `type` | The Python type the value is converted to. A `bool` option becomes `--name` / `--no-name`. |
| `default` | The value used when the option is not given. It must have type `type`, or be `None`. |
| `choices` | A list of allowed values, or `None`. |

### Guards

Guards list what must be true before the command can run. If a guard fails, C2PO does not run the
command. Instead, it prints which condition is missing and suggests a command that satisfies it.
Guards also check their own dependencies, so `DESUGARED` implies `WELL_TYPED` and `VALID_PROGRAM`.

The guard constants in `c2po.command` are `VALID_PROGRAM`, `VALID_SIGNAL_MAPPING`, `WELL_TYPED`,
`DESUGARED`, `VALID_SCQ_SIZES`, `COMPUTED_ATOMICS`, `ONLY_BINARY_OPERATORS`,
`NO_EXTENDED_OPERATORS`, `PURE_MLTL`, `ATOMIC_CONSISTENT_SIGNAL_MAPPING`, and `ASSEMBLED`.

### Statistics

`stats.register_stat(format_key, name, default)` adds a statistic called `name`, starting at
`default`, which `print_stats` prints as `%<format_key>`. It raises `ValueError` if the format key
or name is already used by another statistic. Registering the same statistic again, for example
when a plugin is loaded twice, does nothing.

## Example

The plugin below adds a `count_temporal` command that counts the temporal operators in the current
program. It stores the count in a new statistic, `%numtemporal`.

`count_temporal.py`:

```python
"""Example C2PO plugin: count the temporal operators in the current program."""
from c2po import command, cpt, stats

# Makes the count available to `print_stats` as `%numtemporal`.
stats.register_stat("numtemporal", "num_temporal_ops", 0)


def count_temporal(program, context, options):
    count = sum(1 for expr in program.postorder(context) if cpt.is_temporal_operator(expr))
    context.stats.set_stat("num_temporal_ops", count)
    if options["verbose"]:
        print(f"{count} temporal operator(s)")
    return command.ReturnCode.SUCCESS


command.CommandRegistry.register(
    command.Command(
        name="count_temporal",
        description="Count the temporal operators in the program",
        options=[
            {
                "name": "verbose",
                "description": "Print the count",
                "required": False,
                "type": bool,
                "default": False,
                "choices": None,
            }
        ],
        func=count_temporal,
        guards=[command.DESUGARED],
    )
)
```

`spec.mltl`:

```
G[0,10] (a0 -> F[0,5] a1)
(a2 U[0,3] a3) & G[0,4] a2
```

`run.cmd`:

```
load_plugin count_temporal.py
parse_mltl spec.mltl
count_temporal
type_check
desugar
count_temporal --verbose
print_stats "temporal operators: %numtemporal\n"
```

Running `python3 c2po.py --script run.cmd` prints:

```
error: guard condition not met for count_temporal: well-typed
    consider trying one of the following commands: type_check
4 temporal operator(s)
temporal operators: 4
```

The first `count_temporal` fails because the program has not been type-checked yet, so the
`DESUGARED` guard is not met. After `type_check` and `desugar`, the command runs. Because one
command failed, the script exits with a nonzero status.

To load the plugin from the command line instead, remove the `load_plugin` line from `run.cmd` and
run:

    python3 c2po.py --plugin count_temporal.py --script run.cmd

Once loaded, the new command also appears in `help`, and `count_temporal --help` shows its options.

## Further Examples

- `test/commands/plugins/example_plugin.py`: the minimal plugin used by C2PO's own tests.
- [SABRe](https://github.com/cgjohannsen/sabre): a full plugin that generates bitwise C monitors.
