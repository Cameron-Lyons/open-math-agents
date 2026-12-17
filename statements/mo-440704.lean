import Mathlib.Data.Set.Basic
import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Weak Power Hypothesis and the Boolean Prime Ideal Theorem

Source: https://mathoverflow.net/questions/440704 (Dominic van der Zypen)
Credit: @Cameron-Lyons

Yes. In fact the Weak Power Hypothesis implies full choice.
We also derive the variant with injections. The theorem uses excluded
middle and collecting unique values, ordinary principles of ZF. All
quantification over sets is in a single universe closed under powersets.
Below, WPH is stated with bijections. The prime ideal conclusion includes
extension of a given proper ideal, hence also the existence of a prime
ideal in any nontrivial Boolean algebra.
-/

namespace OMA.S_mo_440704

def EM := ∀ p : Prop, p ∨ ¬p

/-- Taking the graph of a uniquely specified value. -/
def UniqueValues := ∀ (I A : Type) (R : I → A → Prop),
  (∀ i, ∃! a, R i a) → ∃ f : I → A, ∀ i, R i (f i)

/-- The axiom of choice. The sets in the family need not be disjoint. -/
def Choice := ∀ (I A : Type) (R : I → A → Prop),
  (∀ i, ∃ a, R i a) → ∃ f : I → A, ∀ i, R i (f i)

def Embeds (X Y : Type) := ∃ f : X → Y, Function.Injective f

def Same (X Y : Type) := ∃ f : X → Y, Function.Bijective f
def WPH := ∀ X Y : Type, Same (Set X) (Set Y) → Same X Y
def HCF := ∀ X Y : Type, Embeds (Set X) (Set Y) → Embeds X Y

structure Proper {B : Type} [BooleanAlgebra B] (I : Set B) : Prop where
  bot : ⊥ ∈ I
  lower : ∀ x y, x ≤ y → y ∈ I → x ∈ I
  join : ∀ x y, x ∈ I → y ∈ I → x ⊔ y ∈ I
  ne : ⊤ ∉ I

def Prime {B : Type} [BooleanAlgebra B] (I : Set B) :=
  Proper I ∧ ∀ x y, x ⊓ y ∈ I → x ∈ I ∨ y ∈ I

def BPI :=
  (∀ (B : Type) [BooleanAlgebra B] [Nontrivial B], ∃ I : Set B, Prime I) ∧
  (∀ (B : Type) [BooleanAlgebra B] (I : Set B), Proper I → ∃ J, I ⊆ J ∧ Prime J)

theorem main :
    EM → UniqueValues → WPH → Choice ∧ HCF ∧ BPI := by
  sorry

end OMA.S_mo_440704
