from dataclasses import dataclass, field
from typing import Any

STATS_FORMAT_MAP: dict[str, str] = {
    "F": "spec_filename",
    "f0": "first_formula_string",
    "scq": "total_scq_size",
    "dagsize": "total_dag_size",
    "numtlo": "num_temporal_operators",
    "asmnum": "asm_num_instructions",
    "asmbz": "asm_num_bz_instructions",
    "asmtltemp": "asm_num_tl_temporal_instructions",
    "asmtl": "asm_num_tl_instructions",
    "asmcg": "asm_num_cg_instructions",
    "asmscq": "asm_num_scq_instructions",
    "asmaliases": "asm_num_aliases",
    "asmsignals": "asm_num_signals",
    "asmatomics": "asm_num_atomics",
    "satres": "smt_solver_result",
    "satenc": "smt_encoding_time",
    "sattime": "smt_solver_time",
    "satnc": "smt_num_calls",
    "eqsatenc": "eqsat_encoding_time",
    "eqsattime": "eqsat_solver_time",
    "eqsatstatus": "eqsat_solver_status",
    "eqsateclasses": "eqsat_num_eclasses",
    "eqsatenodes": "eqsat_num_enodes",
    "eqsatgurenc": "eqsat_gurobi_encoding_time",
    "eqsatgurtime": "eqsat_gurobi_solver_time",
    "eqsatgurstatus": "eqsat_gurobi_solver_status",
    "eqsateqres": "eqsat_equiv_result",
    "eqsateqtime": "eqsat_equiv_solver_time",
    "eqsateqenc": "eqsat_equiv_encoding_time",
    "r2u2median": "r2u2_median_runtime",
    "r2u2average": "r2u2_average_runtime",
    "r2u2min": "r2u2_min_runtime",
    "r2u2max": "r2u2_max_runtime",
    "r2u2status": "r2u2_status",
}

# Defaults for statistics registered at runtime (e.g., by plugins) via `register_stat`. These are
# stored in `Stats.extra` rather than as dataclass fields.
EXTRA_STAT_DEFAULTS: dict[str, Any] = {}


def register_stat(format_key: str, name: str, default: Any) -> None:
    """Register an additional statistic so that it can be set with `Stats.set_stat` and printed
    with `print_stats` as `%<format_key>`. Intended for plugins.

    Raises:
        ValueError: If `format_key` or `name` is already in use.
    """
    if format_key in STATS_FORMAT_MAP:
        if STATS_FORMAT_MAP[format_key] == name and name in EXTRA_STAT_DEFAULTS:
            return  # re-registering the same stat (e.g., plugin loaded twice) is a no-op
        raise ValueError(f"stat format key '%{format_key}' is already registered")
    if name in Stats.__dataclass_fields__ or name in EXTRA_STAT_DEFAULTS:
        raise ValueError(f"stat '{name}' is already registered")
    STATS_FORMAT_MAP[format_key] = name
    EXTRA_STAT_DEFAULTS[name] = default

@dataclass
class Stats:
    """
    A class to store statistics for the compiler.
    """
    spec_filename: str = ""
    first_formula_string: str = ""
    total_scq_size: int = 0
    total_dag_size: int = 0
    num_temporal_operators: int = 0

    asm_num_instructions: int = 0
    asm_num_bz_instructions: int = 0
    asm_num_tl_instructions: int = 0
    asm_num_tl_temporal_instructions: int = 0
    asm_num_cg_instructions: int = 0
    asm_num_scq_instructions: int = 0
    asm_num_aliases: int = 0
    asm_num_signals: int = 0
    asm_num_atomics: int = 0

    smt_encoding_time: float = 0.0
    smt_solver_time: float = 0.0
    smt_solver_result: str = "none"
    smt_num_calls: int = 0

    eqsat_encoding_time: float = 0.0
    eqsat_solver_time: float = 0.0
    eqsat_solver_status: str = "ok"

    eqsat_num_eclasses: int = 0
    eqsat_num_enodes: int = 0

    eqsat_gurobi_encoding_time: float = 0.0
    eqsat_gurobi_solver_time: float = 0.0
    eqsat_gurobi_solver_status: str = "ok"

    eqsat_equiv_result: str = "none"
    eqsat_equiv_encoding_time: float = 0.0
    eqsat_equiv_solver_time: float = 0.0

    r2u2_median_runtime: float = 0.0
    r2u2_average_runtime: float = 0.0
    r2u2_min_runtime: float = 0.0
    r2u2_max_runtime: float = 0.0
    r2u2_status: str = "ok"

    extra: dict[str, Any] = field(default_factory=dict)

    def set_spec_filename(self, filename: str) -> None:
        """Sets the specification filename of the statistics."""
        self.spec_filename = filename

    def reset_smt_stats(self) -> None:
        """Resets the SMT statistics."""
        self.smt_encoding_time = 0.0
        self.smt_solver_time = 0.0
        self.smt_solver_result = "none"
        self.smt_num_calls = 0

    def get_stat(self, name: str) -> Any:
        """Returns the value of the statistic `name`, including those registered with `register_stat`."""
        if name in EXTRA_STAT_DEFAULTS:
            return self.extra.get(name, EXTRA_STAT_DEFAULTS[name])
        return getattr(self, name)

    def set_stat(self, name: str, value: Any) -> None:
        """Sets the value of a statistic registered with `register_stat`."""
        if name not in EXTRA_STAT_DEFAULTS:
            raise KeyError(f"stat '{name}' is not registered")
        self.extra[name] = value

    def format(self, format_str: str) -> str:
        """Formats the statistics according to the format string."""
        # Replace longer keys first so that a key that is a prefix of another (e.g., %asmtl and
        # %asmtltemp) never clobbers it.
        for key in sorted(STATS_FORMAT_MAP, key=len, reverse=True):
            format_str = format_str.replace(f"%{key}", str(self.get_stat(STATS_FORMAT_MAP[key])))
        format_str = format_str.replace("\\n", "\n")
        format_str = format_str.replace("\\\"", "\"")
        format_str = format_str.replace("\\t", "\t")
        return format_str

    def get_help_message(self) -> str:
        """Returns the help message for the statistics."""
        return (
            "The format string can contain the following placeholders and escape sequences:\n"
            + "\n".join([f"- %{key}: {value}" for key, value in STATS_FORMAT_MAP.items()])
            + "\nEscape sequences:\n"
            + "- \\n = Newline\n"
            + "- \\\" = Double quote\n"
            + "- \\t = Tab"
        )

    def deepcopy(self) -> "Stats":
        return Stats(
            spec_filename=self.spec_filename,
            first_formula_string=self.first_formula_string,
            total_scq_size=self.total_scq_size,
            total_dag_size=self.total_dag_size,
            num_temporal_operators=self.num_temporal_operators,
            asm_num_instructions=self.asm_num_instructions,
            asm_num_bz_instructions=self.asm_num_bz_instructions,
            asm_num_tl_instructions=self.asm_num_tl_instructions,
            asm_num_cg_instructions=self.asm_num_cg_instructions,
            asm_num_scq_instructions=self.asm_num_scq_instructions,
            asm_num_aliases=self.asm_num_aliases,
            asm_num_signals=self.asm_num_signals,
            asm_num_atomics=self.asm_num_atomics,
            smt_encoding_time=self.smt_encoding_time,
            smt_solver_time=self.smt_solver_time,
            smt_solver_result=self.smt_solver_result,
            smt_num_calls=self.smt_num_calls,
            eqsat_encoding_time=self.eqsat_encoding_time,
            eqsat_solver_time=self.eqsat_solver_time,
            eqsat_equiv_result=self.eqsat_equiv_result,
            eqsat_equiv_encoding_time=self.eqsat_equiv_encoding_time,
            eqsat_equiv_solver_time=self.eqsat_equiv_solver_time,
            eqsat_num_eclasses=self.eqsat_num_eclasses,
            eqsat_num_enodes=self.eqsat_num_enodes,
            eqsat_gurobi_encoding_time=self.eqsat_gurobi_encoding_time,
            eqsat_gurobi_solver_time=self.eqsat_gurobi_solver_time,
            eqsat_gurobi_solver_status=self.eqsat_gurobi_solver_status,
            r2u2_median_runtime=self.r2u2_median_runtime,
            r2u2_average_runtime=self.r2u2_average_runtime,
            r2u2_min_runtime=self.r2u2_min_runtime,
            r2u2_max_runtime=self.r2u2_max_runtime,
            r2u2_status=self.r2u2_status,
            extra=dict(self.extra),
        )
