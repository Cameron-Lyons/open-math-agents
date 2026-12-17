import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose

/-!
# A parameter-free proper class model of PA with undefinable theory

Source: https://mathoverflow.net/questions/365877 (Guy Crouchback)
Credit: @Cameron-Lyons

Yes. Build ordinal-sized models of PA, each extending all earlier
atomic diagrams, with extra agreements guided by finite levels of
elementarity between the corresponding ranks of the universe.
Read each bit of set-theoretic truth in a fixed arithmetic sentence.

This is the rank-transfer theorem behind the construction. The two
languages have equality and numbered relations. In the application
use membership on the source side, and graph relations for the
arithmetic symbols on the target side. A whole finite existential
block counts as a single step. Renaming is finitely supported.
Axioms on the target side are the graph version of PA.

Use stages indexed by the ordinals. Small sets of target labels
are bounded sets of ordinals. The source stages are the cumulative
ranks, cofinally correct at each fixed finite depth by reflection.
The diagram solver is ordinary compactness with named constants
and one fresh element. A fixed wellorder of the language and the
Henkin construction make the solver uniform.

At each depth m a diagonal sentence says that the first proof of
a verdict about it from a true depth-m premise has negative verdict.
Tests record the proof search. The proof that this makes both
outcomes possible uses least numbers only on the outside. The
accompanying proof gives these inputs by first-order logic, partial
truth and the diagonal lemma, implements the recursion by definitions
in ZFC, and explains the Tarski conclusion. The class universe
itself is not a Lean object. The theorem is uniform in the structures,
sizes and depth levels and proves the finite compatibility, recursion,
union, properness and sentence-by-sentence decoding.
-/

namespace OMA.S_mo_365877

structure Model (A : Type) where
  dom : Set A
  rel : ℕ → List A → Prop

structure Change (A : Type) where
  run : A → A
  fin : {x | run x ≠ x}.Finite

abbrev Block (A : Type) := {s : Set A // s.Finite}

inductive Fm (A : Type) where
  | eq (x y : A)
  | atom (r : ℕ) (xs : List A)
  | neg (p : Fm A)
  | both (p q : Fm A)
  | ex (u : Block A) (p : Fm A)
  | sub (f : Change A) (p : Fm A)

variable {A B I : Type}

def depth : Fm A → ℕ
  | .eq .. | .atom .. => 0
  | .neg p | .sub _ p => depth p
  | .both p q => max (depth p) (depth q)
  | .ex _ p => depth p + 1

def vars : Fm A → Set A
  | .eq x y => {x,y}
  | .atom _ xs => {x | x ∈ xs}
  | .neg p => vars p
  | .both p q => vars p ∪ vars q
  | .ex u p => vars p \ u.val
  | .sub f p => f.run '' vars p

def valid (M : Model A) (s : Set A) (v : A → A) := ∀ a ∈ s, v a ∈ M.dom

def sat (M : Model A) : Fm A → (A → A) → Prop
  | .eq x y, v => v x = v y
  | .atom r xs, v => M.rel r (xs.map v)
  | .neg p, v => ¬ sat M p v
  | .both p q, v => sat M p v ∧ sat M q v
  | .ex u p, v => ∃ w, (∀ x, x ∉ u.val → w x = v x) ∧ valid M u.val w ∧ sat M p w
  | .sub f p, v => sat M p (v ∘ f.run)

def holds (M : Model A) (p : Fm A) := sat M p id
def closed (p : Fm A) := vars p = ∅
def models (M : Model A) (T : Set (Fm A)) := ∀ p ∈ T, holds M p

def agrees (n : ℕ) (M N : Model A) :=
  ∀ p : Fm A, depth p ≤ n → ∀ v, valid M (vars p) v → (sat M p v ↔ sat N p v)

def sameTheory (n : ℕ) (M N : Model A) :=
  ∀ p, closed p → depth p ≤ n → (holds M p ↔ holds N p)

def ok (T : Set (Fm A)) (small : Set A → Prop) (M : Model A) :=
  small M.dom ∧ models M T

def possible (T : Set (Fm A)) (small : Set A → Prop) (Γ : Set (Fm A)) :=
  ∀ L : Finset (Fm A), (↑L : Set (Fm A)) ⊆ Γ → ∃ M : Model A, ok T small M ∧
    ∃ v, ∀ p ∈ L, valid M (vars p) v ∧ sat M p v

structure Library (I A : Type) [LinearOrder I] where
  T : Set (Fm A)
  sentences : ∀ p ∈ T, closed p
  small : Set A → Prop
  empty : small ∅
  bounded : ∀ i : I, ∀ d : I → Set A, (∀ j, j < i → small (d j)) →
    small {x | ∃ j, j < i ∧ x ∈ d j}
  big : ∀ s, small s → ∀ f : I → A, (∀ i, f i ∈ s) → ¬ Function.Injective f
  base : Model A
  base_ok : ok T small base
  build : Set A → Set (Fm A) → Model A
  compact : ∀ U Γ, small U → (∀ p ∈ Γ, vars p ⊆ U) →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Fm.neg (.eq x y) ∈ Γ) →
    possible T small Γ →
    ok T small (build U Γ) ∧ U ⊆ (build U Γ).dom ∧
    (∃ x ∈ (build U Γ).dom, x ∉ U) ∧ models (build U Γ) Γ

variable [LinearOrder I]

/-- Truth at test k means the proof code is valid and its premise
holds. The vote is the sign of its conclusion. -/
structure Search (L : Library I A) where
  test : ℕ → Fm A
  seen : ℕ → ℕ → Model A → Prop
  vote : ℕ → ℕ → Prop
  closedTest : ∀ n, closed (test n)
  sound : ∀ n k M, ok L.T L.small M → seen n k M → (holds M (test n) ↔ vote n k)
  complete : ∀ n φ b, closed φ → depth φ ≤ n →
    (∀ M, ok L.T L.small M → holds M φ → (holds M (test n) ↔ b)) →
    ∀ M, ok L.T L.small M → holds M φ → ∃ k, seen n k M
  diagonal : ∀ n k M, ok L.T L.small M → seen n k M → (∀ j < k, ¬ seen n j M) →
    (holds M (test n) ↔ ¬ vote n k)

structure Source (I B : Type) [LinearOrder I] where
  rank : I → Model B
  all : Model B
  mono : ∀ i j, i ≤ j → (rank i).dom ⊆ (rank j).dom
  incl : ∀ i, (rank i).dom ⊆ all.dom
  absolute : ∀ i j, i ≤ j → agrees 0 (rank i) (rank j)
  reflect : ∀ n, ∀ i : I, ∃ j, i ≤ j ∧ agrees n (rank j) all
  bit : ℕ → Fm B
  sentence : ∀ k, closed (bit k)
  cost : ∀ k, depth (bit k) ≤ k+1

def joinModel (m : I → Model A) : Model A where
  dom := {x | ∃ i, x ∈ (m i).dom}
  rel := fun r l => ∃ i, (∀ x ∈ l, x ∈ (m i).dom) ∧ (m i).rel r l

section
variable {L : Library I A} (D : Search L)

def budget : ℕ → ℕ
  | 0 => 1
  | k+1 => max (budget k + 1) (depth (D.test (budget k)))

def message (k : ℕ) : Fm A := D.test (budget D k)

end

theorem main :
    ∀ {I A : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (L : Library I A) (D : Search L) (B : Type),
    (∀ n, closed (message D n)) ∧
    ∃ run : Source I B → I → Model A,
      (∀ S S' i, S.bit = S'.bit → (∀ j ≤ i, S.rank j = S'.rank j) → run S i = run S' i) ∧
      ∀ S, let m := run S
           (∀ i, ok L.T L.small (m i)) ∧
           (∀ i j, i < j → (m i).dom ⊆ (m j).dom ∧ (m i).dom ≠ (m j).dom) ∧
           (∀ i j, i < j → ∀ n, agrees n (S.rank i) (S.rank j) → agrees n (m i) (m j)) ∧
           ¬ L.small (joinModel m).dom ∧ models (joinModel m) L.T ∧
           ∀ n, holds (joinModel m) (message D n) ↔ holds S.all (S.bit n) := by
  sorry

end OMA.S_mo_365877
