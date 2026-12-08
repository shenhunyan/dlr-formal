# Status

| Layer | What it is | Verified? |
|---|---|---|
| `paper/DLR.md` | four theorems with proofs | human proof; not machine-checked |
| `check/` | executable reference implementation + driver | yes — `python check/check.py all 6`, 42 checks pass |
| `lean/` | statement-level skeleton | **no** — never compiled here |

## What "verified" means in `check/`

The driver enumerates every network reachable within the stated bounds (10,434 isomorphism
classes) and tests each theorem on them, plus randomised structures satisfying the hypotheses of
R1. It searches for counterexamples. It does not prove anything: the proofs are in the paper.

## Known gaps

1. `lean/` does not compile. Definitions are placeholders.
2. R3's constant is not optimised; the bound proved in the paper is
   `2|V_X| + |E_X| + Σ|ι_X| + 1`, the checker tested a weaker form.
3. Theorem 2 is stated informally in `lean/` (the `op` parameters are wrong; it should quantify
   over the five constructors of `Step`).
