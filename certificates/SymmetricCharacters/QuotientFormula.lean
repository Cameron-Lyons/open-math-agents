import EqualCycleEnvelope

namespace CharacterSupport.QuotientBound
open Finset Real

/-- Normalize the ordinary rim-hook quotient expression M∏fᵢ by the square
root of the order k^m m! of the centralizer. The resulting factors are a
multinomial probability to the one-half power and individual normalized degrees. -/
theorem normalized_quotient {k m : ℕ} (hk : 0 < k) (x : Fin k → ℕ)
    (hx : ∑ i, x i = m) (f : Fin k → ℝ) :
    (Nat.multinomial univ x : ℝ) * (∏ i, f i) /
        sqrt ((k:ℝ)^m * (m.factorial : ℝ)) =
      sqrt ((Nat.multinomial univ x : ℝ) / (k:ℝ)^m) *
        ∏ i, f i / sqrt ((x i).factorial : ℝ) := by
  let M : ℝ := Nat.multinomial univ x
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast Nat.multinomial_pos univ x
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hfact : (m.factorial : ℝ) = (∏ i, ((x i).factorial : ℝ)) * M := by
    dsimp [M]
    exact_mod_cast (show m.factorial = (∏ i, (x i).factorial) * Nat.multinomial univ x by
      rw [Nat.multinomial_spec,hx])
  have hr : sqrt (m.factorial : ℝ) = (∏ i, sqrt ((x i).factorial : ℝ)) * sqrt M := by
    rw [hfact,Real.sqrt_mul (by positivity),Real.sqrt_prod]
    intro i _
    positivity
  change M * _ / _ = sqrt (M / _) * _
  rw [Real.sqrt_mul (pow_pos hk' m).le,hr, Real.sqrt_div hM.le,Finset.prod_div_distrib]
  have h1 := sqrt_pos.mpr (pow_pos hk' m)
  have h2 := sqrt_pos.mpr hM
  have h3 : 0 < ∏ i, sqrt ((x i).factorial : ℝ) := Finset.prod_pos fun i _ => by positivity
  field_simp
  rw [Real.sq_sqrt hM.le, mul_comm]

#print axioms normalized_quotient
end CharacterSupport.QuotientBound
