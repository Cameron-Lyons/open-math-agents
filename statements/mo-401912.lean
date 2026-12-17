import Mathlib.Data.Set.Basic
import Mathlib.Order.WellFounded

/-!
# Strict reflection of powerset sizes

Source: https://mathoverflow.net/questions/401912 (Guozhen Shen)
Credit: @Cameron-Lyons

Yes. Over ZF, strict reflection for the single base 2 is equivalent to
the axiom of choice. Quantify over arbitrary sets in one universe closed
under powersets. Strict inequality uses injections in one direction and
no injection in the other. In particular, incomparability is not strict
inequality. The two logical inputs are ordinary principles of ZF.
-/

namespace OMA.S_mo_401912

def EM := ∀ p : Prop, p ∨ ¬p

/-- Taking the graph of a uniquely specified value. -/
def UniqueValues := ∀ (I A : Type) (R : I → A → Prop),
  (∀ i, ∃! a, R i a) → ∃ f : I → A, ∀ i, R i (f i)

/-- The axiom of choice. The sets in the family need not be disjoint. -/
def Choice := ∀ (I A : Type) (R : I → A → Prop),
  (∀ i, ∃ a, R i a) → ∃ f : I → A, ∀ i, R i (f i)

def Embeds (X Y : Type) := ∃ f : X → Y, Function.Injective f

def Smaller (X Y : Type) := Embeds X Y ∧ ¬Embeds Y X
def StrictReflection := ∀ X Y : Type, Smaller (Set X) (Set Y) → Smaller X Y

theorem main :
    EM → UniqueValues → (StrictReflection ↔ Choice) := by
  sorry

end OMA.S_mo_401912
