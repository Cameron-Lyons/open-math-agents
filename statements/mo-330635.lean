import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Lex
import Mathlib.Tactic.Choose

/-!
# Ccc forcings and measurable cardinals

Source: https://mathoverflow.net/questions/330635
Credit: @Cameron-Lyons

Negative answer, conditional on the given measurable as in the question.
For every such input there is a counterexample. This formulation avoids
asserting existence of a measurable cardinal. In fact predensity holds
on *every* uncountable set of indices.

Use smaller conditions for stronger information and take the indices
to be the ordinals below the cardinal. Normality is included as in
the question, though the proof only needs that measure-one sets
are uncountable.
-/

namespace OMA.S_mo_330635

universe u

open Cardinal Set

def MeasureHyp (κ : Cardinal.{u}) (U : Ultrafilter κ.ord.ToType) :=
  ℵ₀ < κ ∧
  (∀ i : κ.ord.ToType, ({i} : Set _) ∉ U) ∧
  (∀ C : Set (Set κ.ord.ToType), #C < κ → (∀ s ∈ C, s ∈ U) → ⋂₀ C ∈ U) ∧
  (∀ f : κ.ord.ToType → κ.ord.ToType,
    {i | f i < i} ∈ U → ∃ c, {i | f i = c} ∈ U)

variable {P : Type u} [PartialOrder P]

def Compatible (p q : P) := ∃ r : P, r ≤ p ∧ r ≤ q

def Ccc (P : Type u) [PartialOrder P] :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compatible p q) → A.Countable

def Predense (B : Set P) := ∀ q : P, ∃ p ∈ B, Compatible q p

theorem main :
    ∀ (κ : Cardinal.{u}) (U : Ultrafilter κ.ord.ToType), MeasureHyp κ U →
    ∃ (P : Type u) (_ : PartialOrder P) (p : κ.ord.ToType → P),
      Ccc P ∧
      (∀ X, X ∈ U → Predense (p '' X)) ∧
      (∀ X : Set κ.ord.ToType, ¬ X.Countable → Predense (p '' X)) ∧
      ∀ X : Set κ.ord.ToType, X.Infinite →
        ∃ Y ⊆ X, Y.Infinite ∧ ¬ Predense (p '' Y) := by
  sorry

end OMA.S_mo_330635
