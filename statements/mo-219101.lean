import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Ordinal.Family

/-!
# A necessary and sufficient ground-model test for HOD preservation

Source: https://mathoverflow.net/questions/219101 (Mohammad Golshani)
Credit: @Cameron-Lyons

Use the complete Boolean algebra of the forcing. At rank a use
names for the elements of the extension's V_(a+1), with their
Boolean membership and equality. ord a i names ordinal i for
i ≤ a and names zero otherwise. Enumerate the finite questions
by the ordinals in a fixed absolute way (order first by largest
ordinal, then formula number, length and lexicographic order).
The theorem works with every surjection and arbitrary Boolean
rank structures.

Use the standard HOD coding by OD sets of ordinals. All such
sets being old is equivalent to HOD being included in the ground
model. Indeed, the membership relation on the transitive closure
of a HOD set with its root can be coded by an OD set of ordinals,
using the canonical ordering of OD definitions. Collapse in the
ground model. Conversely every OD set of ordinals belongs to HOD.

A description is a first-order formula over a rank segment with
ordinal parameters and a varying ordinal input, or the uniform
catalogue of answers to the finite questions. The latter is OD
by set satisfaction. Reflection gives the former representation
for any OD subset of any ordinal. The join in defined permits the
description to depend on the generic. Ground is the Boolean value
of equality with some ground subset. Thus preserved computes
exactly the Boolean value of the requested inclusion.

The criterion uses just the ground Boolean algebra, its operations
and the ground interpretation of finite syntax. We find one ordinal
bound on the catalogue sufficient to detect even partial failure.
The answer holds also for forcings outside HOD.
-/

namespace OMA.S_mo_219101

abbrev Ord := Ordinal.{0}

inductive Formula where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (p : Formula)
  | both (p q : Formula)
  | some (i : ℕ) (p : Formula)

structure Question where
  rank : Ord
  formula : Formula
  args : List Ord

structure Ranks (B : Type) where
  names : Ord → Type
  mem : ∀ a, names a → names a → B
  eq : ∀ a, names a → names a → B
  ord : ∀ a, Ord → names a
  enumerate : Ord → Question
  full : Function.Surjective enumerate

variable {B : Type} [CompleteBooleanAlgebra B]

def sat (M : Ranks B) (a : Ord) : Formula → (ℕ → M.names a) → B
  | .mem i j, e => M.mem a (e i) (e j)
  | .eq i j, e => M.eq a (e i) (e j)
  | .neg p, e => (sat M a p e)ᶜ
  | .both p q, e => sat M a p e ⊓ sat M a q e
  | .some i p, e => ⨆ x : M.names a, sat M a p (Function.update e i x)

def answer (M : Ranks B) (q : Question) : B :=
  sat M q.rank q.formula (fun i => M.ord q.rank (q.args[i]?.getD 0))

def book (M : Ranks B) (i : Ord) := answer M (M.enumerate i)

def partOfBook (M : Ranks B) (a : Ord) (i : Set.Iio a) := book M i.val

inductive Description where
  | catalogue
  | row (q : Question)

def bit (M : Ranks B) : Description → Ord → B
  | .catalogue, i => book M i
  | .row q, i => answer M {q with args := i :: q.args}

def agree (p q : B) := (p ⊓ q) ⊔ (pᶜ ⊓ qᶜ)

def signed (p : B) (s : Bool) := if s then p else pᶜ

def ground {I : Type 1} (x : I → B) : B :=
  ⨆ f : I → Bool, ⨅ i, signed (x i) (f i)

def defined (M : Ranks B) {a : Ord} (x : Set.Iio a → B) : B :=
  ⨆ d : Description, ⨅ i, agree (x i) (bit M d i.val)

def preserved (M : Ranks B) : B :=
  ⨅ a : Ord, ⨅ x : Set.Iio a → B, (defined M x)ᶜ ⊔ ground x

def Decides (M : Ranks B) (p : B) : Prop :=
  ∀ q, p ≤ answer M q ∨ p ≤ (answer M q)ᶜ

def Dense (M : Ranks B) : Prop :=
  ∀ p : B, p ≠ ⊥ → ∃ q : B, q ≠ ⊥ ∧ q ≤ p ∧ Decides M q

def Closed (M : Ranks B) (S : Set B) : Prop :=
  (∀ q, answer M q ∈ S) ∧ (∀ b ∈ S, bᶜ ∈ S) ∧ (∀ T ⊆ S, sSup T ∈ S)

def algebra (M : Ranks B) : Set B := {b | ∀ S, Closed M S → b ∈ S}

def Point (M : Ranks B) (p : B) : Prop :=
  p ∈ algebra M ∧ p ≠ ⊥ ∧ ∀ q ∈ algebra M, q ≤ p → q ≠ ⊥ → q = p

def Atomic (M : Ranks B) : Prop :=
  ∀ p ∈ algebra M, p ≠ ⊥ → ∃ q, Point M q ∧ q ≤ p

theorem main : ∀ (B : Type) [CompleteBooleanAlgebra B] (M : Ranks B),
    ∃ a : Ord,
      (∀ q, ∃ i : Set.Iio a, answer M q = partOfBook M a i) ∧
      (∀ b ≥ a, ground (partOfBook M b) = preserved M) ∧
      preserved M = sSup {p | Point M p} ∧
      (preserved M = ⊤ ↔ Dense M) ∧
      (preserved M = ⊤ ↔ Atomic M) := by
  sorry

end OMA.S_mo_219101
