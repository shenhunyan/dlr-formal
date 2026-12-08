# Constructibility and minimum derivation length in DLR networks

Chen Tingxuan · December 8, 2026 · Reader's edition. The typeset paper (`main.pdf`, source `main.tex`) contains the full proofs and references.

## 1. Networks and rules

A finite network has terms, difference edges between distinct terms, and link edges (loops and parallel edges are allowed). Each edge has an identity. A subnetwork consists of selected terms and edges with both endpoints present. Each term `x` carries a finite set `ι(x)` of internal subnetworks. An internal entry is a pair `(x,S)` with `S ∈ ι(x)`. Starting at `A`, reach members of internal subnetworks repeatedly to obtain `cl(A)`, including `A` itself. For a subnetwork `S`, start at its terms.

There are three kinds of operation and five rules:

- `D₁` creates the first pair and its difference edge in the empty network.
- `D(x)` requires an existing input term and creates another fresh pair with its own difference edge. All distinction outputs have empty internal sets.
- `L(a,b)` adds a fresh link edge between existing endpoints.
- `R⁺(S)` creates a term whose sole internal is the existing edge-bearing subnetwork `S`.
- `R⁰(S,t)` adds the existing edge-bearing `S` to an existing nonempty `ι(t)` if `S ∉ ι(t)` and `t ∉ cl(S)`.

A constructible network is, up to isomorphism, the endpoint of a legal derivation from the empty network. An embedding is injective on terms and edges, preserves edge kinds and endpoints, and sends each internal subnetwork to an internal of the corresponding image term. The image itself must be an internal; the host may have additional entries. An embeddable network embeds in at least one constructible host. Its minimum raw length `|X|₀` is minimized over derivations of such hosts, not only derivations ending at `X`.

## 2. R1: exact generation

The difference edges must form a perfect matching on the terms without internals, with no other endpoints; every internal must contain an edge; and membership must be acyclic. The rules preserve these conditions. Conversely, the empty derivation handles the empty target. Otherwise create the matched pairs first. In order of increasing positive rank, create missing link edges on lower ranks and then create terms of the current rank with their internals (first `R⁺`, then `R⁰`). Add the remaining links last. The closure guard holds because all current membership paths occur in the acyclic target. Degree counts, an incidence scan, and a topological sort give a linear-time recognition algorithm on explicit inputs.

## 3. R2: commutation

Two distinct instances applicable at the same state, excluding `D₁` and with disjoint fresh outputs, commute up to isomorphism except when two attachments `(S,t)` and `(S′,t′)` satisfy both `t ∈ cl(S′)` and `t′ ∈ cl(S)`. Either first step then blocks the other. At the same target, distinct attachments add different entries; neither source reaches that target, so both orders work. At different targets, a new path to `t′` must reach `t` along old arcs, use a new arc into `S`, then reach `t′` along old arcs. This is precisely the symmetric condition. Distinction, linking and fresh recursion cannot change reachability between old terms. With all names fixed, the endpoint of a legal sequence is the union of its additions.

## 4. R3: constructing a witness

Let `k` count the terms of `X` with no internals, `d` its difference edges, and `I` its internal entries. Embeddability implies that the difference edges form a matching among those `k` terms. Pair the `k−2d` unmatched terms among themselves; add one fresh partner only if the number is odd. Add one difference edge per new pair. No internal changes. By R1 the result is constructible, and inclusion embeds `X`. The construction uses exactly `⌈k/2⌉` distinctions, one linking step per link edge, and one recursion per internal entry. This is a new host construction, not deletion of steps from a fixed derivation.

## 5. R4: minimum raw length and repetition

For every embeddable target, `|X|₀ = ⌈k/2⌉ + |E_L(X)| + I`. To prove the lower bound, fix any embedding. Suppose `q` of the `k` empty-internal source terms have images with nonempty internals. The other images cost at least `⌈(k−q)/2⌉` distinctions. The `q` images each require a separate fresh recursion, additional to the `I` recursion steps forced at the images of terms with source entries. Each link edge needs its own linking step. Now `⌈(k−q)/2⌉ + q ≥ ⌈k/2⌉`; R3 attains the bound. For a constructible target `k=2d`. A single isolated term is embeddable but not constructible, and its minimum raw length is one.

The two optional counting conventions change prices, not derivations. A maximal sequence of `D(x)` with fixed input costs one. A block is a link followed by recursion on its endpoints and that edge alone. A maximal run of adjacent blocks with fixed second endpoint and each preceding output used as the next first endpoint costs two altogether. Starting with a distinction and using `n−1` such blocks with fresh recursion outputs gives a successor chain (`n≥2`): raw length `2n−1`, minimum discounted charge three. Every host needs a distinction and both linking and recursion; even a discounted block run costs two for its first block.

If a run of `m` blocks costs `2+⌈log₂ m⌉` instead, each derivation's charge increases by the sum of the logarithmic surcharges. The same chain construction then gives **an upper bound** `3+⌈log₂(n−1)⌉` on the minimum. No matching lower bound is claimed. These surcharges are not prefix-code lengths for unrestricted run counts (the Kraft sum diverges).

## 6. Literature and scope

DLR membership need not be extensional: the first pair has two distinct members of the network, each with no members of its own. Mostowski's collapse therefore does not apply directly. Hyperedge-replacement grammars involve different rules and different fixed-grammar and uniform membership problems. R2 identifies the obstruction specific to these attachment rules, rather than a general parallelism theorem.

Every DLR rule increases the total number of terms, edges and internal entries by at least one. This size bounds derivation length for exact generation. With finite branching up to names, bounded search decides exact generation. Deletion can invalidate this argument without implying undecidability. Dropping the closure guard permits cycles but preserves the size bound; a term whose sole internal contains itself still cannot be born by fresh recursion. These results concern finite construction, not deductive completeness.

## 7. Bounded computational tests

The reported tests include 10,434 reachable isomorphism classes, 1,853 reconstruction cases, 129,335 applicable instance pairs, and 220 embeddable targets for the general formula. The search caps include host size and allowed subnetworks. These comparisons supplement the proofs; they are not proof-assistant verification. See the typeset paper for individual test scopes and the bibliography.
