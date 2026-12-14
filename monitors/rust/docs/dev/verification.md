# Verification
`r2u2_core` is verified with [Verus](https://github.com/verus-lang/verus). To run verification, one must do the following:
1. Install [rustup](https://rustup.rs/) if needed, then install the matching Rust toolchain:
```bash
rustup toolchain install 1.97.1
```
2. Download [Verus release `0.2026.08.09.92f466f`](https://github.com/verus-lang/verus/releases/tag/release%2F0.2026.08.09.92f466f). Additional instructions available [here](https://github.com/verus-lang/verus/blob/main/INSTALL.md).
3. Unzip Verus and set `PATH` as follows:
```bash
export PATH="/absolute/path/to/extracted/verus-directory:$PATH"
```  
4. Locate to the `r2u2_core` directory
5. Run Verus with the following:
```bash
cargo-verus verify -- --rlimit 100 --smt-option smt.random_seed=7
```
