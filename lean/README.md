# Lean layer

Status: **statement level only**. `DLR/Statements.lean` records the intended statements in Lean 4
syntax; it has not been elaborated, and `lake build` has not been run in this repository.

To try:

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
lake exe cache get
lake build
```

Expected first failures: the definitions of `cl`, `Step`'s payloads, `Derivation`, `Iso`, `Embeds`
are placeholders. Filling them is the first task; the four `sorry`s then correspond one-to-one to
§2–§5 of `paper/DLR.md`.
