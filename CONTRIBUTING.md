# Contributing

Two kinds of contribution are welcome.

**Filling the Lean layer.** Replace the placeholders in `lean/DLR/Statements.lean` and discharge the
`sorry`s in the order R1 (necessity) → R2 → R1 (sufficiency) → R3 → R4. Theorem 2 is the easiest;
Theorem 3 needs the trimming construction, which `check/trim.py` implements.

**Extending the machine check.** Raise the bounds in `check/search.py` (`Caps`), or add structures
to `check/check.py:target_nets`. Every new result should come with (i) a statement in
`paper/DLR.md`, (ii) a check in `check/check.py`, (iii) a line in `STATUS.md`.

Style: theorems are stated in the paper first, then checked, then formalised. A result that exists
only as code is not a result.
