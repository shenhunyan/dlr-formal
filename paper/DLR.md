# A decidable generation system for finite structured sets

Four results on the three-operation system of *Concept and Existence*, Appendix C.

The system is called **DLR** after its three operations: **D**istinction (differentiate),
**L**inking (link), **R**ecursion (recurse). In the notation of the book they are written
`D`, `L`, `R`. The names come from the author's earlier papers — *The Generators of Knowledge:
Differentiate, Link and Recurse*; *The DLR Graph-Rewriting System*; *The DLR Model: Formal Logic
of a Generative Knowledge Universe* — and are kept here for continuity.

---

## 1. The system

Fix a countably infinite set of names. A **network** is
`N = (V, E_D, E_L, end, ι)` where

- `V` is a finite set of **terms**;
- `E_D`, `E_L` are finite sets of **edges**, disjoint from each other and from `V`;
  each edge is a single element carrying its own endpoints;
- `end(e) = {u,v}` with `u ≠ v` for `e ∈ E_D`; `end(e) = {|u,v|}` for `e ∈ E_L`
  (a multiset, so a self-loop has multiplicity two); multiple edges between one pair allowed;
- `ι : V → P_fin(Sub(N))` assigns to each term a finite set of **subnetworks**, where a
  subnetwork is a pair `S = (V_S, E_S)` with `V_S ⊆ V`, `E_S ⊆ E_D ∪ E_L`, and every edge of
  `E_S` having both endpoints in `V_S`.

Derived notions. `y ◁ x` iff `y ∈ V_S` for some `S ∈ ι(x)`. `cl(A)` is the set of terms
reachable from `A` by `◁*` (reflexive–transitive), computed in the current network. `rank` is the
rank function of `◁` when it is acyclic.

The five operations are partial functions; all of them only add.

| op | precondition | effect |
|---|---|---|
| `D₁` | `V = ∅` | add fresh `a, a′` with `ι = ∅`, and a difference edge `{a, a′}` |
| `D(x)` | `x ∈ V` | add fresh `b, b′` with `ι = ∅`, and a difference edge `{b, b′}` |
| `L(a,b)` | `a, b ∈ V` | add a link edge `{|a,b|}` |
| `R⁺(S)` | `S ∈ Sub(N)`, `E_S ≠ ∅` | add a fresh `t` with `ι(t) = {S}` |
| `R⁰(S,t)` | `S ∈ Sub(N)`, `E_S ≠ ∅`, `ι(t) ≠ ∅`, `S ∉ ι(t)`, `t ∉ cl(S)` | `ι(t) := ι(t) ∪ {S}` |

The clause `S ∉ ι(t)` rules out a step that leaves the network unchanged; without it a derivation
could be padded at will and no length bound could hold.

A **derivation** is a finite sequence of operations from the empty network, each applicable at
its place; the empty sequence is a derivation, with the empty network as endpoint. `result(π)` is
its endpoint. A network is **constructible** if it is isomorphic to some `result(π)`.

Two **counting conventions** (they change the count, not the system):

- *Convention 1*: a maximal run of consecutive `D(x)` with the same input counts as one step.
- *Convention 2*: a block is a pair of adjacent steps `(L(p,c), R(S))` with `S = ({p,c},{l})`,
  `l` the edge just produced. In a run of adjacent blocks `B₁…B_m` with `p_{k+1} = out(B_k)` and
  `c_{k+1} = c₁`, the blocks `B₂…B_m` count zero.

`cost(π)` is the length of `π` after applying the conventions; `len(π)` is the raw length. For a
network `X`,

```
|X|₀ := min { len(π)  : X ↪ result(π) }      (count without conventions)
|X|  := min { cost(π) : X ↪ result(π) }      (count with conventions)
```

where `↪` is embedding: injective on terms and on edges, preserving endpoints, and sending each
internal subnetwork of `X` to an internal subnetwork of the image term — the image itself must be an
internal, not merely contained in one. This last clause matters for Theorem 4: were containment
enough, a structure with nested internals could be embedded in a host carrying only the larger one,
and the closed form would fail.

---

## 2. R1 — Characterization

**Theorem 1.** A finite network `N` is constructible iff

- **(a)** every term with `ι(x) = ∅` is the endpoint of exactly one difference edge, and every
  term with `ι(x) ≠ ∅` is the endpoint of none;
- **(b)** every `S ∈ ι(x)` has `E_S ≠ ∅`;
- **(c)** `◁` is acyclic.

*Necessity.* Induction on the length of a derivation. Initially vacuous. `D` adds two terms with
empty `ι` and one difference edge joining them, so (a) is preserved; `L` adds only a link edge;
`R⁺` adds a term with non-empty `ι` which is not a difference endpoint; `R⁰` acts on a term that
already has non-empty `ι`. A term with empty `ι` never acquires one, since `R⁰` requires
`ι(t) ≠ ∅`. For (c): `R⁺` adds a fresh term occurring in no internal, so no cycle passes through
it; `R⁰` adds the relations `y ◁ t` for `y ∈ V_S`, and a cycle using one of them must return to
`t`, i.e. `t ∈ cl(S)`, which the precondition forbids.

*Sufficiency.* Order the terms by `rank`. First apply `D₁` and then `D` once per remaining
difference edge, creating all terms with empty `ι`. Then for `r = 1, 2, …, max rank`: create every
link edge with both endpoints of rank `< r` that has not been created yet, and for each term `t` of
rank `r` recurse its internals one at a time, the first with `R⁺` and the rest with `R⁰`. Every
internal of `t` has all its terms of rank `< r`, and all its edges already exist: difference edges
from the first stage, link edges because both endpoints have rank `< r`. The precondition of
`R⁰(S,t)` holds because `cl` in the current network is contained in `cl` in `N`, and `t ∉ cl_N(S)`
by (c). Finally create the remaining link edges. The result is isomorphic to `N`. ∎

**Corollary.** Constructibility is decidable in time linear in `|V| + |E_D| + |E_L| + Σ_x Σ_{S∈ι(x)} (|V_S| + |E_S|)`:
check (a) by counting degrees, (b) by scanning internals, (c) by a topological sort of `◁`.
Acyclicity is global, so the procedure is three passes, not three local checks.

---

## 3. R2 — Commutation

**Theorem 2.** Let two operation instances both be applicable to `N`, neither being `D₁`.

1. If at most one of them is `R⁰`, then after applying either, the other is still applicable, and
   the two orders give isomorphic results.
2. If both are `R⁰`, say `(S,t)` and `(S′,t′)`, then applying `(S,t)` first makes `(S′,t′)`
   inapplicable **iff** `t ∈ cl(S′)` and `t′ ∈ cl(S)`. The condition is symmetric, so either both
   orders work and give the same result, or both fail at the second step.

*Proof.* `D` and `L` do not change `ι`, hence do not change `cl`. `R⁺` adds a fresh term which
occurs in no subnetwork, so `cl(A)` is unchanged for every `A` contained in the old terms — in
particular for the subnetwork of the other instance. Hence the preconditions of `D`, `L`, `R⁺`
(term exists; `S` is a subnetwork with an edge) are unaffected by any operation, and the
precondition of `R⁰` is unaffected by `D`, `L`, `R⁺`. This gives (1).

For (2): applying `(S,t)` adds the relations `y ◁ t` for `y ∈ V_S`. This enlarges `cl(S′)` only if
`t ∈ cl(S′)`, and then the new part is `{t} ∪ cl(S)`. Since `t′ ≠ t` — if `t′ = t` then `t ∈ cl(S′)`
already, contradicting the applicability of `(S′,t′)` — we get `t′ ∈ cl(S′)` after the step iff
`t′ ∈ cl(S)`. So `(S′,t′)` is blocked iff `t ∈ cl(S′)` and `t′ ∈ cl(S)`. Exchanging the two
instances gives the same condition. ∎

**Corollary.** With names fixed, the endpoint of a derivation depends only on the multiset of
operation instances applied; the order affects only which steps are legal.

The only obstruction is a pair of recursions that would close a cycle through each other: two terms
already present, each about to take in a subnetwork containing the other. Either order works, or
neither does.

---

## 4. R3 — A witness of minimal length

**Theorem 3.** Let `X` be embeddable and let `k` be the number of its terms with `ι_X(x) = ∅`. Then
there is a derivation `π` with `X ↪ result(π)` and

```
len(π) = ⌈k/2⌉ + |E_L(X)| + Σ_{x∈V_X} |ι_X(x)|  ≤  |V_X| + |E_X| + Σ_{x∈V_X} |ι_X(x)| + 1
```

Hence `|X|₀` is computable by a bounded search.

*Proof.* Let `d` be the number of difference edges of `X`. Embeddability forces those edges to form a
matching on the terms with empty `ι`, so `2d ≤ k`. Let `X̂` be `X` together with, for each of the
remaining `k − 2d` terms, a fresh partner and a difference edge joining the two; when `k − 2d` is odd
one partner is left unmatched. Then `X̂` satisfies (a)–(c): the difference edges are a perfect matching
on the terms without internals, every internal of `X` carries an edge by embeddability, and the fresh
partners carry no internals, so acyclicity is inherited. By Theorem 1 `X̂` is constructible, and the
construction of that proof performs exactly one `D` per difference edge of `X̂`, one `L` per link edge,
and one `R` per internal — so it has length `|E_D(X̂)| + |E_L(X̂)| + Σ|ι_X̂|`, with no counting
convention applied. Now `|E_D(X̂)| = d + ⌈(k−2d)/2⌉ = ⌈k/2⌉`, while the link edges and internals are
those of `X`. The identity on `X` embeds `X` into `X̂`, since the internals of `X` are internals of
`X̂`; so `X ↪ result(π)`. The bound follows from `⌈k/2⌉ ≤ |V_X|` and `|E_L(X)| ≤ |E_X|`. ∎

*Remark.* The argument is a construction, not a deletion, and it has to be. Trimming a given
derivation fails on a concrete case: take a successor chain and let `X` consist of its last two terms
together with the link between them. Trimming keeps the recursion that produced the penultimate term
but deletes the link that recursion folded — the link joining the antepenultimate term to the first
one — because that link is not part of `X`; the remaining sequence is then illegal. The theorem is
still true for this `X`, but only because `X` can be embedded differently, into the shallow end of the
same network. A proof by deletion would have to search over embeddings; the construction above fixes
one in advance, namely the one into the smallest host that can carry `X`. The trimming variant is
still checked by machine (§7), since it is the form a reader is likely to try first.

---

## 5. R4 — The cost has a closed form

**Theorem 4.** Let `X` be embeddable, and let `k` be the number of its terms with `ι_X(x) = ∅`. Then

```
|X|₀ = ⌈k/2⌉ + |E_L(X)| + Σ_{x∈V_X} |ι_X(x)|
```

*Proof.* Lower bound. Let `π` be a derivation with `X ↪ result(π)`, `N = result(π)`. Each `D`
creates exactly one difference edge and edges are never removed, so `π` has at least `|E_D(N)|`
differentiation steps; by (a) applied to `N`, the terms of `N` with empty `ι` are exactly the
`2|E_D(N)|` endpoints of its difference edges, and each such endpoint is the image of at most one
term of `X` with empty `ι`. Hence `2|E_D(N)| ≥ k` and the number of `D` steps is at least `⌈k/2⌉`.
Likewise at least `|E_L(X)|` link steps, and at least `Σ_x |ι_X(x)|` recursion steps, since an
embedding sends distinct internals of a term to distinct internals of its image and each `R` adds
exactly one internal. Upper bound: the construction of Theorem 3 has length
`⌈k/2⌉ + |E_L(X)| + Σ_x |ι_X(x)|`. ∎

**Corollary.** If `X` is constructible then `k = 2|E_D(X)|`, so
`|X|₀ = |E_D| + |E_L| + Σ_x |ι_X(x)|`; and with the conventions, `|X|` is that number minus the
savings: `k′ − 1` for each run of `k′` differentiation steps on one axis, and `2` for each repeated
link-then-recurse block. For a successor chain of length `n` the raw count is `2n − 1` and the
savings are `2(n − 2)`, so `|X| = 3` for every `n ≥ 2`.

*Remark (the atom).* The general form is not a cosmetic variant. Take `X` to be a single term with no
edge and no internal, so `k = 1`: the naive count `|E_D| + |E_L| + Σ|ι|` gives `0`, but the empty
network contains no term, so at least one distinction must be drawn and `|X|₀ = 1`. A structure that
violates (a) is not constructible, yet it is embeddable, and its cost is the cost of the smallest
constructible structure that carries it. The first such case is the atom: to have one thing at all,
one must have drawn a distinction.

*Remark.* So the conventions do not measure "difficulty"; they measure **repetition**. The raw count
is a compression rate under a fixed codebook, not a complexity.

### 5.1 A code-length variant

Convention 2 charges nothing for a repetition. That is defensible as a phenomenology of rules —
repeating a rule does not introduce a new rule — but it cannot be a code length: to describe
"repeat this block `m` times" one needs `⌈log₂ m⌉` bits, not zero.

**Proposition 5.** Replace Convention 2 by: a maximal run of `m` adjacent blocks with the same `c`
and chained outputs costs `2 + ⌈log₂ m⌉`, and let `cost_log` be the resulting charge, with
`|X|_log := min { cost_log(π) : X ↪ result(π) }`. Then for every derivation `π`,

```
cost_log(π) = cost(π) + Σ_{runs of π} ⌈log₂ m⌉
```

the sum being over the maximal runs of Convention 2 in `π`. In particular the construction of
Theorem 3 gives, for a successor chain of length `n`, `|X_n|_log ≤ 3 + ⌈log₂(n−1)⌉`, whereas
`|X_n| = 3` under the original convention.

*Proof.* Immediate from the two definitions: the original run costs `2`, the variant costs
`2 + ⌈log₂ m⌉`, and every other operation is charged identically. For the chain, the raw count is
`2n − 1`, the savings of Convention 2 are `2(n − 2)`, and the variant adds `⌈log₂(n−1)⌉`; the value
`3` is attained, the bound is what the construction gives. ∎

*Remark.* The identity is per derivation, and it must be: the derivation minimising `cost` need not
minimise `cost_log`, since the two charges see different runs. So `|X|_log` is a minimum of
`cost + P` over derivations, and the chain value is an upper bound until a matching lower bound is
supplied. `|X|_log` is the right *form* of a code length, not yet a code: a prefix code with lengths
`⌈log₂ m⌉` for all `m ≥ 1` does not exist (the Kraft sum diverges), so a self-delimiting encoding of
each run is needed before any Kraft-type statement can be made. We keep the variant because it
isolates what the two conventions buy: a codebook choice, not a property of the structures.

---

## 6. Relation to the literature

- **Mostowski's collapsing lemma / Aczel's accessible pointed graphs.** A well-founded extensional
  graph corresponds to a unique transitive set (Mostowski 1949, Thm 3; Hrbacek–Jech 1999), and
  dropping well-foundedness gives Aczel's anti-foundation axiom. Theorem 1 has the same shape, but
  the class here is **not** the class of hereditarily finite sets, because extensionality fails
  already at the first distinction: `D₁` produces two terms with no members at all, and they are
  distinct. Two terms may also have the same `◁`-members and different internals — e.g. `{0,1}`
  recursed along a difference edge versus along a link edge. So Theorem 1 is a variant with an extra
  pairing constraint (difference edges form a perfect matching on the terms with empty `ι`) and
  subgraph-valued internals; the collapsing lemma cannot be applied to the membership relation as it
  stands.
- **Hyperedge-replacement grammars.** Membership is decidable; the complexity depends on the
  formulation. Polynomial for a fixed grammar; in general NP-complete when attachment nodes may not
  repeat, EXPTIME-complete when they may and the grammar is part of the input (Pshenitsyn 2025).
  Here the rules are far more restricted (only-add, no replacement, no nonterminals), which is why
  the decision procedure is linear rather than exponential, and why the comparison is with monotone
  rewriting rather than with HR.
- **Monotone rewriting.** The general principle behind R1 is: if no operation decreases the number
  of elements and none leaves the network unchanged, every derivation is bounded in length by the
  size of its result, so reachability is decidable by bounded search. DLR is an instance in which
  the bound is met exactly and the decision procedure collapses to three passes. Commutation of
  independent rewrites is the classical parallelism theorem of the algebraic approach (Ehrig–Habel–
  Kreowski–Parisi-Presicce 1991); what is specific here is the shape of the obstruction, a symmetric
  closure condition on two recursions.
- **Non-well-founded variants.** Dropping the proviso `t ∉ cl(S)` makes cyclic networks
  constructible, but the characterization of Theorem 1 then fails in both directions: acyclicity is
  no longer necessary, and (a)+(b) is no longer sufficient, since a term whose only internal
  contains itself cannot be created by `R⁺`.

---

## 7. What is machine-checked

`check/` contains an executable reference implementation and a driver that tests each result. The
driver searches for counterexamples inside explicit bounds; it is not a proof.

| result | how it is checked | scope |
|---|---|---|
| R1 necessity | every reachable network is tested against (a)(b)(c) | 10,434 classes |
| R1 sufficiency | construction run on reachable networks and on 353 random networks satisfying (a)(b)(c); compared up to isomorphism | 1,853 networks, 0 failures |
| R2 | all applicable pairs at sampled states, both orders, compared by canonical form | 129,335 pairs; 20,189 of two recursions |
| R4, constructible | closed form against the length of the construction | 1,109 networks, exact |
| R3 and R4, general | the constructed witness has length equal to the closed form, and exhaustive search finds no shorter derivation, over embeddable networks, non-constructible ones included | 220 networks, exact |
| trimming variant (not used in the proof) | trimming applied to every derivation containing a target | 23,155 instances, 0 failures |
| the isomorphism oracle | canonical form against brute-force isomorphism | 3,000 cases, 0 disagreements |

The search bounds for R1 and R2 are `|V| ≤ 5`, `|E_D| ≤ 3`, `|E_L| ≤ 4`, at most three internals of
at most two terms, derivation length ≤ 6; for the general closed form the host is allowed two terms
beyond the target and the search runs up to the predicted length minus one, so a cheaper witness
would have been found.
