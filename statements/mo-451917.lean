import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Weak isolation of Dedekind-finite cardinalities

Source: https://mathoverflow.net/questions/451917 (Noah Schweber)
Credit: @Cameron-Lyons

A negative answer even for weak isolation. In ZF an infinite set has
points outside every finite list, and Dedekind finiteness is equivalent
to the absence of an injection from the natural numbers.

The variable S allows any countable family of predicates on domains.
For the question take S n Y to mean that the sentence with code n has
a model of cardinality that of Y. Renaming the finitely many symbols of
a sentence by natural numbers leaves this spectrum unchanged. Unused
symbols can be interpreted trivially on nonempty domains.

Every strong isolator is a weak one. The theorem produces an infinite
Dedekind-finite cardinality with neither kind of isolator, under no
comparability assumption. The argument uses ordinary ZF classical
logic via the explicit decision parameter. It assumes no selectors.
-/

namespace OMA.S_mo_451917

def IsInfinite (X : Type) : Prop :=
  ∀ l : List X, ∃ x, x ∉ l

def DF (X : Type) : Prop :=
  ∀ f : ℕ → X, ¬ Function.Injective f

def Embeds (X Y : Type) : Prop :=
  ∃ f : X → Y, Function.Injective f

def Weak (S : ℕ → Type → Prop) (X : Type) : Prop :=
  ∃ n, S n X ∧ ∀ Y : Type, DF Y → Embeds Y X → ¬ Embeds X Y → ¬ S n Y

def Strong (S : ℕ → Type → Prop) (X : Type) : Prop :=
  ∃ n, ∀ Y : Type, DF Y → (S n Y ↔ Embeds X Y)

theorem main :
    (∀ P : Prop, Decidable P) → ∀ X : Type, IsInfinite X → DF X → ∀ S : ℕ → Type → Prop,
    ∃ Y : Type, IsInfinite Y ∧ DF Y ∧ ¬ Weak S Y ∧ ¬ Strong S Y := by
  sorry

end OMA.S_mo_451917
