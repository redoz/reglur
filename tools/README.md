# Formatting Lean code and scenarios

Reglur uses Lean 4.38.0-rc2. Run Lean’s [official formatter](https://github.com/leanprover/lean4/pull/15218)
on selected files from the repository root:

```sh
lake exe fmt --check Reglur/Outcome.lean examples/banking/Banking/Scenarios.lean
lake exe fmt Reglur/Outcome.lean examples/banking/Banking/Scenarios.lean
```

`--check` reports files that need formatting and exits with status 1. Without it,
the command rewrites each file after checking that the result elaborates and a
second pass leaves it unchanged. Review the diff, especially any changes to
expressions in `expect`: failure messages quote them as written.

Importing `Reglur` registers formatting rules for `scenario`, `illustrates`
and `expect`. Lean handles the surrounding declarations and nested `together do`
blocks. The editor’s **Format Document** command and `lake exe fmt` both use
`Lean.Fmt.fileMain`. The CLI asks Lake to build imports in each file’s package.
CI checks the five examples and the courses rulebook with:

```sh
lake exe fmt --check examples/*/*/Scenarios.lean rulebook/Courses/Scenarios.lean
```

The formatter is experimental. Avoid formatting files with `rules for` blocks:
Lean sees their contents as separate top-level commands and removes the block
indentation. The CLI refuses these files.

On NixOS, to use a temporary toolchain:

```sh
(
  tmp=$(mktemp -d) || exit 1
  trap 'rm -rf -- "$tmp"' EXIT
  ELAN_HOME="$tmp" nix-shell -p elan --run 'lake exe fmt --check Reglur/Outcome.lean'
)
```
