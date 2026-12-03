import Mathlib

/-!
# A lower bound for the transversal shadow

Source: https://mathoverflow.net/questions/492637 (Tri). Credit: @Cameron-Lyons.

Colors represent the nonempty classes of the partition. A transversal meets every
color. For k greater than the number of colors, double counting gives a lower bound
depending only on the ground-set size, the rank, and the family size. Equality
holds for the full transversal layer when all but one color class are singletons.
A second bound, obtained by counting repeated faces, is independent of the ground-set size.
-/

namespace OMA.S_mo_492637

open Finset
open scoped Classical

def Meets {V C : Type} (color : V → C) (s : Finset V) : Prop := ∀ c, ∃ x ∈ s, color x = c

noncomputable def restrictedShadow {V C : Type} [DecidableEq V] (color : V → C) (F : Finset (Finset V)) :
    Finset (Finset V) := F.shadow.filter (Meets color)

theorem main : ∀ (V C : Type) [Fintype V] [Fintype C] (color : V → C),
    Function.Surjective color → ∀ (k : ℕ) (F : Finset (Finset V)),
    k ≤ Fintype.card V → (∀ s ∈ F, s.card = k ∧ Meets color s) →
    (k = Fintype.card C → (restrictedShadow color F).card = 0) ∧
    (Fintype.card C < k →
      F.card * (k - Fintype.card C + 1) ≤
        (restrictedShadow color F).card * (Fintype.card V - k + 1) ∧
      F.card * (k - Fintype.card C + 1) ≤ (restrictedShadow color F).card + F.card.choose 2 ∧
      ((∀ s, s.card = k → Meets color s → s ∈ F) →
        (∃ c₀, ∀ x y, color x = color y → color x ≠ c₀ → x = y) →
        F.card * (k - Fintype.card C + 1) =
          (restrictedShadow color F).card * (Fintype.card V - k + 1))) := by
  sorry

end OMA.S_mo_492637
