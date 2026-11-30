import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Evaluating the finite Dirichlet series attached to an Euler denominator. -/
namespace EulerPolynomialEvaluation
open ArithmeticFunction Polynomial

theorem hasSum (q : ℕ) (hq : 1<q) (P : ℤ[X]) (s : ℂ) :
    LSeriesHasSum (fun n => (ofPowerSeries q (P:PowerSeries ℤ) n:ℂ)) s
      ((P.map (Int.castRingHom ℂ)).eval ((q:ℂ)^(-s))) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.map_add,Polynomial.eval_add,Polynomial.coe_add,map_add]
    convert hP.add hQ using 1
    ext n
    simp [Pi.add_apply]
  | monomial j a =>
    let f (n : ℕ) : ℂ := ofPowerSeries q ((Polynomial.monomial j a:ℤ[X]):PowerSeries ℤ) n
    have hj : f (q^j) = a := by
      simp [f,ofPowerSeries_apply_pow hq]
    have hzero (n : ℕ) (hn : n≠q^j) : f n=0 := by
      by_cases h : ∃ k, q^k=n
      · obtain ⟨k,rfl⟩ := h
        have hkj : j≠k := fun e => hn (e ▸ rfl)
        simp [f,ofPowerSeries_apply_pow hq,PowerSeries.coeff_monomial,Ne.symm hkj]
      · simp [f,ofPowerSeries_apply hq,Function.extend_apply' _ _ _ h]
    have hs : HasSum (LSeries.term f s) (LSeries.term f s (q^j)) := by
      apply hasSum_single
      intro n hn
      by_cases hn0 : n=0
      · simp [hn0]
      · rw [LSeries.term_of_ne_zero hn0,hzero n hn,zero_div]
    change HasSum (LSeries.term f s) _
    convert hs using 1
    rw [Polynomial.map_monomial,Polynomial.eval_monomial,LSeries.term_of_ne_zero (pow_ne_zero _ (by omega)),hj,
      Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul,Complex.cpow_neg,inv_pow,div_eq_mul_inv]
    rfl

#print axioms hasSum
end EulerPolynomialEvaluation
