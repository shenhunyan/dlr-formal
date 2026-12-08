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
| `R⁰(S,t)` | `S ∈ Sub(N)`, `E_S ≠ ∅`, `ι(t) ≠ ∅`, `t ∉ cl(S)` | `ι(t) := ι(t) ∪ {S}` |

A **derivation** is a finite sequence of operations from the empty network, each applicable at
its place. `result(π)` is its endpoint. A network is **constructible** if it is isomorphic to
some `result(π)`.

Two **counting conventions** (they change the count, not the system):

- *Convention 1*: a maximal run of consecutive `D(x)` with the same input counts as one step.
- *Convention 2*: a block is a pair of adjacent steps `(L(p,c), R(S))` with `S = ({p,c},{l})`,
  `l` the edge just produced. In a run of adjacent blocks `B₁…B_m` with `p_{k+1} = out(B_k)` and
  `c_{k+1} = c₁`, the blocks `B₂…B_m` count zero.

`cost(π)` is the length of `π` after applying the conventions (without conventions,
`cost(π) = len(π)`). `|X| := min { cost(π) : X ↪ result(π) }`, where `↪` is embedding:
injective on terms and on edges, preserving endpoints and mapping each internal subnetwork of `X`
into an internal subnetwork of the image term.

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
link edge whose endpoints both have rank `< r`, and for each term `t` of rank `r` recurse its
internals one at a time, the first with `R⁺` and the rest with `R⁰`. Every internal of `t` has all
its terms of rank `< r`, and all its edges already exist: difference edges from the first stage,
link edges because both endpoints have rank `< r`. The precondition of `R⁰(S,t)` holds because
`cl` in the current network is contained in `cl` in `N`, and `t ∉ cl_N(S)` by (c). Finally create
the remaining link edges. The result is isomorphic to `N`. ∎

**Corollary.** Constructibility is decidable in time linear in `|V| + |E_D| + |E_L| + Σ_x Σ_{S∈ι(x)} (|V_S| + |E_S|)`:
check (a) by counting degrees, (b) by scanning internals, (c) by a topological sort.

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
`t ∈ cl(S′)`; and then `t′ ∈ cl(S′)` iff `t′ ∈ cl(S)` (as `t′ ∉ cl(S′)` before, by applicability).
So `(S′,t′)` is blocked iff `t ∈ cl(S′)` and `t′ ∈ cl(S)`. Exchanging the two instances gives the
same condition. ∎

**Corollary.** With names fixed, the endpoint of a derivation depends only on the multiset of
operation instances applied; the order affects only which steps are legal.

---

## 4. R3 — Trimming

**Theorem 3.** If `X ↪ result(π)`, there is a derivation `π′` with `X ↪ result(π′)`,
`cost(π′) ≤ cost(π)`, and
`len(π′) ≤ 2|V_X| + |E_X| + Σ_{x∈V_X} |ι_X(x)| + 1`.

*Proof.* Let `h` be the embedding, `N = result(π)`. Keep the terms `T = h[cl_X(V_X)]` and the
edges `E` = images of `E_X` together with the edges of the internals `h(S)`, `S ∈ ι_X(x)`,
`x ∈ V_X`. Delete every operation that produces no element of `T ∪ E` and adds no such internal;
keep `D₁` (nothing starts without it), and retarget a `D` whose input was deleted to any surviving
term — legitimate, since the record of which term a D-step came from is not part of the network.
The surviving sequence is legal: `D` and `L` need only existing terms; `R⁺` needs its subnetwork
present, and all of its elements are kept; `R⁰` needs `t ∉ cl(S)`, and `cl` in the trimmed network
is contained in `cl` in `N`. It still contains `X`, since `h` restricted to `X` is an embedding
into the trimmed network. Cost does not increase: deleting steps cannot create a new charge, and
blocks that survive stay adjacent.

For the length: each surviving `D` produces a term of `T`, each surviving `L` an edge of `E`, each
surviving `R` a term of `T` or one of the at most `Σ|ι_X|` kept internals; and
`|T| ≤ |V_X|`, `|E| ≤ |E_X|`. ∎

**Corollary.** `|X|` is computable: enumerate derivations by increasing cost, bounded in length by
the function above; the search terminates.

*Remark.* The constant is not optimised; the machine check verified the weaker bound
the weaker bound `|V_X| + |E_X| + 2·cost(π)` on 23,155 instances.

---

## 5. R4 — The cost has a closed form

**Theorem 4.** Without the conventions, `|X| = |E_D| + |E_L| + Σ_{x∈V_X} |ι_X(x)|`.

*Proof.* Lower bound: each `D` creates exactly one difference edge and edges are never removed, so
at least `|E_D|` D-steps; likewise `|E_L|` links; and each `R` adds exactly one internal, while a
term's first internal requires `R⁺`, so at least `Σ|ι|` recurses. Upper bound: the construction of
Theorem 1 has exactly this length. ∎

**Corollary.** With the conventions, `|X|` is that number minus the savings: `k−1` for each run of
`k` D-steps on one axis, and `2` for each repeated link-then-recurse block. For a successor chain of
length `n`, the closed form is `2n−1` and the savings are `2(n−2)`, so `|X| = 3` for every `n ≥ 2`.

*Remark.* So the conventions do not measure "difficulty"; they measure **repetition**. The step
count is a compression rate, not a complexity.

---

## 6. Relation to the literature

- **Mostowski's collapsing lemma / Aczel's accessible pointed graphs.** A well-founded extensional
  graph corresponds to a unique (hereditarily finite) set. Theorem 1 has the same shape, but the
  class here is **not** the class of hereditarily finite sets, because extensionality fails: two
  distinct terms may have exactly the same `◁`-members and different internals — e.g. `{0,1}`
  recursed along a difference edge versus along a link edge. So Theorem 1 is a variant with an extra
  pairing constraint (difference edges form a perfect matching on the terms with empty `ι`) and
  subgraph-valued internals; it cannot be derived from the collapsing lemma.
- **Hyperedge-replacement grammars.** Membership is decidable for HR languages, in general
  NP-complete. Here the rules are far more restricted (only-add, no replacement), which is why the
  decision procedure is linear rather than exponential.
- **Monotone rewriting.** The general principle behind R1 is: if no operation decreases the number
  of elements, every derivation is bounded in length by the size of its result, so reachability is
  decidable by bounded search. DLR is an instance in which the bound is met exactly and the
  decision procedure collapses to three local checks.
- **Non-well-founded variants.** Dropping the proviso `t ∉ cl(S)` makes cyclic networks
  constructible, but the characterization of Theorem 1 then fails in both directions: acyclicity is
  no longer necessary, and (a)+(b) is no longer sufficient, since a term whose only internal
  contains itself cannot be created by `R⁺`.

---

## 7. What is machine-checked

`check/` contains an executable reference implementation and a driver that tests each result.

| result | how it is checked | scope |
|---|---|---|
| R1 necessity | every reachable network is tested against (a)(b)(c) | 10,434 isomorphism classes |
| R1 sufficiency | the construction is run on reachable networks and on 353 randomly generated networks satisfying (a)(b)(c); the result is compared up to isomorphism | 1,853 networks, 0 failures |
| R2 | all applicable pairs at sampled states, both orders, results compared by canonical form | 129,335 pairs, incl. 20,189 pairs of two recurse steps |
| R3 | the trimming construction is applied to every derivation containing a target structure | 23,155 instances, 0 failures |
| R4 | the closed form is compared with the length of the construction | 1,109 networks, exact match |
| the isomorphism oracle | canonical form versus brute-force isomorphism | 1,500 pairs + 1,500 perturbations, 0 disagreements |

The search bounds are `|V| ≤ 5`, `|E_D| ≤ 3`, `|E_L| ≤ 4`, at most three internals of at most two
terms, derivation length ≤ 6. This is a search for counterexamples, not a proof; the proofs are in
§2–§5.
