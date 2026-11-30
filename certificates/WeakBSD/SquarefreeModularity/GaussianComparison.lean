import GaussianRank
import OmittedEuler
import Mathlib.NumberTheory.LSeries.Convolution

/-! Central order for the Gaussian base change reduces to a comparison with
the square of a single rational L-series away from finitely many primes. -/
namespace GaussianRank
open BSDTwistPointTrace BSDTwistBaseCoefficients OmittedEuler IsDedekindDomain NumberField

/-- The quadratic character of ℚ(i) fixes the entire rational coefficient
sequence, including even indices. -/
theorem chi_four_fixes (n : ℕ) :
    ZMod.χ₄ n * (curve (1:ℚ)).LFunction n = (curve (1:ℚ)).LFunction n := by
  change ZMod.χ₄ n * base n = base n
  by_cases h : n%4=1
  · rw [ZMod.χ₄_nat_one_mod_four h,one_mul]
  · have hz : base n=0 :=
      (BSDTwistCuspFamily.base_coeff n).symm.trans (TunnellInert.eta_zero_of_mod_four h)
    simp [hz]

/-- Any incomplete square identity on the convergence half-plane suffices
for order zero, and hence equality in the weak BSD rank bound on this curve. -/
theorem order_eq_of_incomplete_square
    (U : Finset (HeightOneSpectrum (𝓞 K))) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hsq : ∀ z : ℂ, 3/2 < z.re →
      finiteDenominator E U z * E.LSeries z =
        (finiteDenominator (curve (1:ℚ)) S z * (curve (1:ℚ)).LSeries z)^2) :
    meromorphicOrderAt L 1 = 0 ∧
      (Module.finrank ℤ E.Point : WithTop ℤ) = meromorphicOrderAt L 1 := by
  obtain ⟨G,hG⟩ := CongruentDyadic.squarefree_continuation 1 squarefree_one
  have h := order_add_of_incomplete_identity E (curve (1:ℚ)) (curve (1:ℚ)) U S S
    hL hG.hasMeromorphicContinuation hG.hasMeromorphicContinuation
    (fun z hz => by simpa only [pow_two] using hsq z hz)
  rw [NumberFieldChecks.base_order hG.hasMeromorphicContinuation,zero_add] at h
  exact ⟨h,by rw [gaussian_rank,h]; rfl⟩

/-- A Dirichlet convolution identity on the integer-valued registered
coefficients alone suffices. Absolute convergence is already known. -/
theorem order_eq_of_coefficient_square {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hcoeff : E.LFunction = (curve (1:ℚ)).LFunction * (curve (1:ℚ)).LFunction) :
    meromorphicOrderAt L 1=0 ∧ (Module.finrank ℤ E.Point : WithTop ℤ) = meromorphicOrderAt L 1 := by
  apply order_eq_of_incomplete_square ∅ ∅ hL
  intro z hz
  let a : ArithmeticFunction ℂ := (curve (1:ℚ)).LFunction
  have hc : (E.LFunction:ArithmeticFunction ℂ) = a*a := by
    rw [hcoeff]
    ext n
    simp [a,ArithmeticFunction.mul_apply]
  have hs : LSeriesSummable (fun n => a n) z :=
    BSDResearch.LSeriesSummable_of_three_halves_lt_re (curve (1:ℚ)) hz
  simp only [finiteDenominator,Finset.prod_empty,one_mul,pow_two]
  change LSeries (E.LFunction:ArithmeticFunction ℂ) z = LSeries a z * LSeries a z
  rw [hc,ArithmeticFunction.LSeries_mul' hs hs]

#print axioms order_eq_of_coefficient_square
#print axioms chi_four_fixes
#print axioms order_eq_of_incomplete_square
end GaussianRank
