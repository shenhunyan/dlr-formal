# DLR: a decidable generation system for finite structured sets

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24964382.svg)](https://doi.org/10.5281/zenodo.24964382)

Four results, proved and tested against bounded exhaustive search, about a three-operation generation
system on finite networks. The three operations are **D**istinction (differentiate), **L**inking
(link) and **R**ecursion (recurse); hence the name **DLR**.

> 本仓库把《概念与存在》附录 C 的生成系统整理成可独立检验的四条结果。
> 代码层（`check/`）可执行、可复现；陈述层（`paper/`）是完整证明；
> Lean 层（`lean/`）目前只到陈述，尚未编译（见 `STATUS.md`）。

## The system in one paragraph

A *network* is a finite structure `N = (V, E_D, E_L, end, ι)`: `V` terms; `E_D` difference edges
(each with two distinct endpoints); `E_L` link edges (endpoints may coincide, multiple edges
between the same pair allowed); `ι` assigns to each term a finite set of *subnetworks* (its
internals). Three operations generate networks from the empty one:

- **D** (differentiate, from *Distinction*): add two fresh terms with no internals, plus one difference edge between them;
- **L** (link): add one link edge between any two existing terms (possibly the same one);
- **R** (recurse, from *Recursion*): given a subnetwork `S` with at least one edge, either create a fresh term `t`
  with `ι(t) = {S}` (R⁺), or add `S` to `ι(t)` for an existing `t` with `ι(t) ≠ ∅`,
  provided `t ∉ cl(S)` (R⁰).

`cl(S)` is the transitive closure of "take a term of an internal subnetwork", computed in the
current network. The proviso `t ∉ cl(S)` is the well-foundedness condition: a recurse step may not
contain its own output.

## The four results

| # | Statement | Status |
|---|---|---|
| **R1** | A finite network is constructible **iff** (a) every term with empty `ι` is the endpoint of exactly one difference edge and every term with non-empty `ι` of none, (b) every internal subnetwork has at least one edge, (c) the relation `◁` is acyclic. Hence constructibility is decidable in linear time. | proof + exhaustive check |
| **R2** | Any two applicable operations commute up to isomorphism. The only possible conflict is a pair of recursions: applying `(S,t)` blocks `(S′,t′)` iff `t ∈ cl(S′)` and `t′ ∈ cl(S)`, a symmetric condition, so either both orders work or neither does. Hence the endpoint of a derivation depends only on which operation instances were applied. | proof + exhaustive check |
| **R3** | Every embeddable `X` has a witness of exactly minimal length: `len(π) = |X|₀ ≤ |V_X| + |E_X| + Σ_x |ι_X(x)| + 1`. Hence `|X|₀` and `|X|` are computable by a bounded search. The witness is built, not obtained by deleting steps from an arbitrary derivation. | proof + exhaustive check |
| **R4** | Closed form for every embeddable `X`: `|X|₀ = ⌈k/2⌉ + |E_L| + Σ_x |ι(x)|`, where `k` counts the terms of `X` with empty `ι`. For constructible `X`, `k = 2|E_D|`, so `|X|₀ = |E_D| + |E_L| + Σ_x |ι(x)|`. With the conventions, `|X|` is that number minus the savings from repeated D-steps on one axis and from repeated link-then-recurse blocks; in particular every successor chain costs 3 regardless of length. | proof + exhaustive check |

Two structural remarks are proved along the way:

- **The class is not the class of hereditarily finite sets.** Extensionality already fails at the
  first distinction: `D₁` produces two terms with no members at all, and they are distinct. Two terms
  may also share their `◁`-members and differ in their internals (`{0,1}` recursed along a difference
  edge vs. along a link edge). So the characterization cannot be read off from Mostowski's collapsing
  lemma, which needs extensionality.
- **The system has no universal term.** Networks are finite and "gathering infinitely many terms
  into one" is not an operation, so there is no term standing for "all terms". This is the formal
  counterpart of the fact that the claim "every proposition can be located" cannot itself be
  located as a term.

## Repository structure

```
paper/DLR.md            the four results, with proofs
paper/main.tex          the typeset preprint (8 pp.), same content
check/                  executable reference implementation (Python 3.11+, no dependencies)
  dlr.py                networks, subnetworks, cl, rank, the five operations, decision procedure
  isocanon.py           canonical form for isomorphism (colour refinement + individualisation)
  ops.py                operation instances, cost, construction A2, embedding
  search.py             breadth-first enumeration of reachable networks modulo isomorphism
  trim.py               the trimming construction behind R3
  closed_form.py        checks the general closed form (R4) against exhaustive search
  check.py              per-result verification, prints a pass/fail log
  test_iso.py           self-test of the isomorphism oracle against brute force
lean/                   statement-level skeleton (not yet compiled, see STATUS.md)
.github/workflows/ci.yml  runs the checker on every push
```

## Reproducing

```bash
python check/check.py all 6      # 42 checks, ~70 s; writes nothing
python check/test_iso.py         # 1500 isomorphic pairs + 1500 perturbations vs brute force
python check/closed_form.py 220  # general closed form vs exhaustive search, ~4 min
```

The checker enumerates all networks reachable within
`|V| ≤ 5, |E_D| ≤ 3, |E_L| ≤ 4, ≤ 3 internals of ≤ 2 terms, derivation length ≤ 6`
— 10,434 isomorphism classes — and then tests each result on them. Bounds are stated in the log;
nothing outside them is claimed.

## What this is not

- It is **not** a formalization of the book's philosophy. It is the mathematical core of one
  appendix: a generation system, four theorems about it, and a machine check.
- It is **not** a new characterization of hereditarily finite sets. R1 is a variant of the
  Mostowski–Aczel correspondence with an extra pairing constraint and subgraph-valued internals;
  see `paper/DLR.md` §6 for the relation to the literature and §7 for where the result sits
  (monotone rewriting, hyperedge replacement, general graph rewriting, the Gödel/Turing boundary).
- The Lean layer is **not** compiled. Do not cite it as verified.

## Preprint

The paper is archived on Zenodo: **DOI [10.5281/zenodo.24964382](https://doi.org/10.5281/zenodo.24964382)** (concept DOI, always
resolves to the latest version). PDF: [`paper/main.pdf`](paper/main.pdf); source: `paper/main.tex`.

## Citing

```
@misc{DLR2026,
  author       = {Chen, Tingxuan},
  title        = {{DLR}: a decidable generation system for finite structured sets},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24964382},
  url          = {https://github.com/shenhunyan/dlr-formal}
}
```

## License

Code: MIT. Text and figures: CC BY 4.0.
