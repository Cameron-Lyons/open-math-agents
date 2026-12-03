import Mathlib

/-!
# Erdős–Turán inequality for complex numbers

Source: https://mathoverflow.net/questions/414387 (Farzad Aryan). Credit: @Cameron-Lyons.

For finite configurations with the origin and distinct pairs `±γ + ic`, the proposed
equidistribution is stated using the cosine Weyl criterion. Sine moments vanish by
symmetry. The constants bounding the weighted moments and the ratio of M to the
number of pairs are uniform as the number of pairs tends to infinity.
-/

namespace OMA.S_mo_414387

open Real

/-- The origin contributes 1; the two points of each conjugate-angle pair give a cosine. -/
noncomputable def moment {ι : Type} [Fintype ι] (c γ : ι → ℝ) (m : ℕ) : ℝ :=
  1 + 2 * ∑ i, exp (-c i * m) * cos (γ i * m)

theorem main : ∀ (D C ε : ℝ), 0 < D → 0 < C → 0 < ε → ∀ ℓ : ℕ, 0 < ℓ →
    ∃ L : ℕ, ∀ (ι : Type) [Fintype ι] (M : ℕ),
      L ≤ Fintype.card ι → (Fintype.card ι : ℝ) ≤ D * M → (M : ℝ) ≤ D * Fintype.card ι →
      ∀ c γ : ι → ℝ, (∀ i, 0 < c i ∧ 0 < γ i) → Function.Injective (fun i => (c i, γ i)) →
      (∀ m : ℕ, 1 ≤ m → m < M → |moment c γ m| ≤ C * exp (-(m : ℝ))) →
      |moment (fun _ => 0) γ ℓ| ≤ ε * (2 * Fintype.card ι + 1) := by
  sorry

end OMA.S_mo_414387
