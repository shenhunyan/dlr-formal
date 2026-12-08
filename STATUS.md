# Status

| Layer | What it is | Verified? |
|---|---|---|
| `paper/DLR.md` | four theorems with proofs | human proof; not machine-checked |
| `check/` | executable reference implementation + driver | yes — `python check/check.py all 6`, 42 checks pass; `python check/closed_form.py 220`, 220 embeddable networks |
| `lean/` | statement-level skeleton | **no** — never compiled here |

## What "verified" means in `check/`

The driver enumerates every network reachable within the stated bounds (10,434 isomorphism
classes) and tests each theorem on them, plus randomised structures satisfying the hypotheses of
R1. `closed_form.py` compares the general closed form with the length of the shortest derivation
found by exhaustive search, over embeddable networks including non-constructible ones. Both search
for counterexamples. Neither proves anything: the proofs are in the paper.

## Known gaps

1. `lean/` does not compile. Definitions are placeholders.
2. R3 is now a construction, not a trimming argument; the trimming variant is still checked
   (23,155 instances) but the proof does not use it.
3. Theorem 2 is stated informally in `lean/` (the `op` parameters are wrong; it should quantify
   over the five constructors of `Step`).
