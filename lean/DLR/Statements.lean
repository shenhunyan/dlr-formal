/-
  DLR — statement-level skeleton.

  STATUS: NOT COMPILED. This file records the intended formal statements in Lean 4 syntax so that
  the paper's theorems have a machine-readable target. It has not been elaborated against Mathlib
  in this repository (no `lake build` has been run). Do not cite it as verified.

  Plan: replace each `sorry` by the proof of the corresponding section of `paper/DLR.md`.
  Theorem 1 (necessity) and Theorem 2 are straightforward inductions; Theorem 1 (sufficiency) and
  Theorem 3 need the constructions, which are already implemented in `check/`.
-/

import Mathlib

namespace DLR

variable {Name : Type} [DecidableEq Name]

/-- A subnetwork: a set of terms together with a set of edges. -/
structure Sub (Name : Type) where
  terms : Finset Name
  edges : Finset Name
deriving DecidableEq

/-- A network. `endD e` is the two-element endpoint set of a difference edge;
`endL e` is the two-element endpoint multiset of a link edge (so `a + a` is a self-loop). -/
structure Net (Name : Type) [DecidableEq Name] where
  V : Finset Name
  ED : Finset Name
  EL : Finset Name
  endD : Name → Finset Name
  endL : Name → Multiset Name
  iota : Name → Finset (Sub Name)

/-- Well-formedness: edges are separate elements, disjoint from terms; endpoints live in `V`;
difference edges have two distinct endpoints, link edges exactly two occurrences. -/
def WF (N : Net Name) : Prop :=
  Disjoint N.V N.ED ∧ Disjoint N.V N.EL ∧ Disjoint N.ED N.EL ∧
  (∀ e ∈ N.ED, (N.endD e).card = 2 ∧ N.endD e ⊆ N.V) ∧
  (∀ e ∈ N.EL, (N.endL e).card = 2 ∧ ∀ x ∈ N.endL e, x ∈ N.V) ∧
  (∀ x, ∀ S ∈ N.iota x, S.terms ⊆ N.V ∧ S.edges ⊆ N.ED ∪ N.EL)

/-- `y ◁ x`: `y` is a term of some internal subnetwork of `x`. -/
def mem (N : Net Name) (y x : Name) : Prop := ∃ S ∈ N.iota x, y ∈ S.terms

/-- Transitive closure of `◁` from a set of terms, computed in `N`. -/
def cl (N : Net Name) (A : Finset Name) : Finset Name := sorry

/-- (a) matching condition. -/
def Matching (N : Net Name) : Prop :=
  ∀ x ∈ N.V, (N.iota x).Nonempty ↔ ∀ e ∈ N.ED, x ∉ N.endD e

/-- (b) every internal has an edge. -/
def InternalsHaveEdges (N : Net Name) : Prop := ∀ x, ∀ S ∈ N.iota x, S.edges.Nonempty

/-- (c) `◁` is acyclic. -/
def Acyclic (N : Net Name) : Prop := ∀ x, x ∉ cl N {x}

/-- One step of the system. -/
inductive Step (N : Net Name) : Net Name → Prop where
  | differentiate₁ (h : N.V = ∅) (a a' d : Name) :
      a ∉ N.V → a' ∉ N.V → a ≠ a' → d ∉ N.ED → d ∉ N.EL →
      Step N { N with V := insert a (insert a' N.V), ED := insert d N.ED,
                     endD := Function.update (Function.update N.endD d {a, a'}) a (N.endD a),
                     iota := sorry }
  | differentiate (x : Name) (hx : x ∈ N.V) (b b' d : Name) : sorry
  | link (a b l : Name) (ha : a ∈ N.V) (hb : b ∈ N.V) : sorry
  | recurseNew (S : Sub Name) (hS : S.edges.Nonempty) (t : Name) : sorry
  | recurseReuse (S : Sub Name) (t : Name) (hS : S.edges.Nonempty)
      (ht : (N.iota t).Nonempty) (hwf : t ∉ cl N S.terms) : sorry

/-- A derivation is a legal sequence of steps from the empty network. -/
def Derivation (N : Net Name) : Prop := sorry

/-- Isomorphism of networks (bijection on terms and on both kinds of edges, preserving endpoints
and internals). -/
def Iso (N M : Net Name) : Prop := sorry

/-- Embedding of a structure into a network. -/
def Embeds (X N : Net Name) : Prop := sorry

/-- Constructibility. -/
def Constructible (N : Net Name) : Prop := ∃ M, Derivation M ∧ Iso M N

/-- **R1**, Theorem 1. -/
theorem characterization (N : Net Name) (h : WF N) :
    Constructible N ↔ Matching N ∧ InternalsHaveEdges N ∧ Acyclic N := by
  sorry

/-- **R1**, corollary: linear-time decision procedure. -/
theorem decidable_constructible (N : Net Name) (h : WF N) : Decidable (Constructible N) := by
  sorry

/-- **R2**, Theorem 2: commutation, including the symmetric blocking condition for two recurse steps. -/
theorem commutation (N N₁ N₂ : Net Name) (op₁ op₂ : Net Name → Net Name)
    (h₁ : Step N N₁) (h₂ : Step N N₂) :
    (∃ M, Step N₁ M ∧ Step N₂ M) ∨ (∃ M, Step N₁ M ∧ Step N₂ M ∧ Iso M M) := by
  sorry

/-- **R2**, corollary: the endpoint depends only on the multiset of instances. -/
theorem endpoint_depends_on_instances (π π' : List (Net Name)) : sorry

/-- **R3**, Theorem 3: trimming. -/
theorem trimming (X : Net Name) (π : List (Net Name)) :
    Embeds X (last π) →
      ∃ π', Embeds X (last π') ∧ cost π' ≤ cost π ∧
        π'.length ≤ 2 * X.V.card + X.ED.card + X.EL.card + (X.iota · |> Finset.sum) + 1 := by
  sorry

/-- **R4**, Theorem 4: closed form without the counting conventions. -/
theorem cost_closed_form (X : Net Name) :
    stepCount X = X.ED.card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  sorry

/-- **R4**, corollary: every successor chain costs 3 under the conventions. -/
theorem chain_cost (n : ℕ) (hn : 2 ≤ n) : costWithConventions (chain n) = 3 := by
  sorry

/-- Structural remark: the class is not extensional, hence not the class of hereditarily finite
sets. -/
theorem not_extensional :
    ∃ (N : Net Name) (x y : Name), x ∈ N.V ∧ y ∈ N.V ∧ x ≠ y ∧
      (∀ z, mem N z x ↔ mem N z y) := by
  sorry

end DLR
