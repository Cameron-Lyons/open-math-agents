import Mathlib.Computability.TuringDegree
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Data.List.OfFn

/-!
# The least size of a bad Turing-independent family is independent of ZFC

Source: https://mathoverflow.net/questions/348927 (Richard)
Credit: @Cameron-Lyons

We calculate the least size in two models, CH and a Cohen model
with continuum aleph two. In each it is exactly the continuum.
Only the following common hypotheses are needed. Genericity says
that fewer than continuum many dense sets of finite words over a
countable alphabet can be met by one sequence. Covers says that
the countably infinite subsets of any set of reals smaller than
continuum have a cofinal cover by fewer than continuum countable
sets. Use one set for countable families and countable initial
segments for families of size aleph one.

Use the binary-valued members of Baire space as Cantor space.
Coding by the characteristic function of the graph is proved to
preserve degree in both directions. Reads uses Mathlib's
relative partial recursion with a set of oracles. A derivation can
use only finitely many oracles, equivalently the finite join of
those oracles.

The lower bound gives an injective choice of upper bounds. The
upper bound prohibits even a choice with repetitions.
-/

namespace OMA.S_mo_348927

open Cardinal

abbrev Tape := ℕ → ℕ

def liftTape (x : Tape) : ℕ →. ℕ := fun n => Part.some (x n)

def Reads (A : Set Tape) (x : Tape) : Prop :=
  Nat.RecursiveIn (liftTape '' A) (liftTape x)

def Independent (X : Set Tape) : Prop := ∀ x ∈ X, ¬ Reads (X \ {x}) x

def subsets (X : Set Tape) := {A : Set Tape // A ⊆ X ∧ A.Countable ∧ A.Infinite}

def Upper (X : Set Tape) (y : subsets X → Tape) : Prop :=
  (∀ A, ∀ x ∈ A.val, Reads {y A} x) ∧ Independent (Set.range y)

def Good (X : Set Tape) : Prop := Independent X ∧ ∃ y, Upper X y

def seg {A : Type} (s : ℕ → A) (n : ℕ) : List A := List.ofFn fun i : Fin n => s i.val

def Genericity : Prop :=
  ∀ (A I : Type) [Countable A] [Nonempty A], #I < #Tape →
    ∀ D : I → List A → Prop, (∀ i p, ∃ q, p <+: q ∧ D i q) →
      ∃ s : ℕ → A, ∀ i, ∃ n, D i (seg s n)

def Covers : Prop :=
  ∀ X : Set Tape, #X < #Tape → ∃ (I : Type) (_ : #I < #Tape) (F : I → Set Tape),
    (∀ i, (F i).Countable) ∧ ∀ A : subsets X, ∃ i, A.val ⊆ F i

def Binary (X : Set Tape) := ∀ x ∈ X, ∀ n, x n = 0 ∨ x n = 1

def BinaryGood (X : Set Tape) : Prop :=
  Independent X ∧ ∃ y, Upper X y ∧ Binary (Set.range y)

def Outcome (κ : Cardinal.{0}) : Prop :=
    (∀ X : Set Tape, #X < κ → ∃ y, Function.Injective y ∧ Upper X y ∧ Binary (Set.range y)) ∧
    (∃ X : Set Tape, #X = κ ∧ Binary X ∧ Independent X ∧ ¬ Good X) ∧
    IsLeast {μ : Cardinal.{0} | ∃ X : Set Tape, #X = μ ∧ Binary X ∧ Independent X ∧ ¬ BinaryGood X} κ

theorem main :
    (Genericity → Covers → Outcome (#Tape)) ∧
    (#Tape = ℵ_ 1 → Outcome (ℵ_ 1)) ∧
    (#Tape = ℵ_ 2 → Genericity → Outcome (ℵ_ 2)) := by
  sorry

end OMA.S_mo_348927
