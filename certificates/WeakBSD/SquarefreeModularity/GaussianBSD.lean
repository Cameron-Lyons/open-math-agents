import GaussianProduct
import EulerPolynomialEvaluation

/-! The full central-order comparison for y²=x³−x over ℚ(i). -/
namespace GaussianRank
open NumberField WeierstrassCurve IsDedekindDomain OmittedEuler BSDTwistPointTrace
open scoped Topology

private noncomputable abbrev S : Finset (HeightOneSpectrum (𝓞 K)) := {dyadicPlace}

private theorem denominator_sum (s : ℂ) :
    LSeriesHasSum (fun n => (dyadicDen n:ℂ)) s (finiteDenominator E S s) := by
  have h := EulerPolynomialEvaluation.hasSum 2 (by decide) dyadicPolynomial s
  simpa only [finiteDenominator,S,Finset.prod_singleton,denominator,dyadic_residue_card,Nat.cast_ofNat,
    dyadicPolynomial,dyadicDen] using h

/-- Identity between the actual Gaussian and rational L-series on their
common half-plane of absolute convergence. -/
theorem gaussian_square (s : ℂ) (hs : 3/2<s.re) :
    finiteDenominator E {dyadicPlace} s * E.LSeries s = (curve (1:ℚ)).LSeries s ^ 2 := by
  let F : ArithmeticFunction ℂ := E.LFunction
  let B : ArithmeticFunction ℂ := (curve (1:ℚ)).LFunction
  let D : ArithmeticFunction ℂ := dyadicDen
  have hf : LSeriesSummable F s := BSDResearch.LSeriesSummable_of_three_halves_lt_re E hs
  have hb : LSeriesSummable B s := BSDResearch.LSeriesSummable_of_three_halves_lt_re (curve (1:ℚ)) hs
  have hd : LSeriesHasSum D s (finiteDenominator E S s) := denominator_sum s
  have he : D*F=B*B := by
    have h := incomplete_coefficients
    rw [pow_two] at h
    ext n
    have hx := congrArg (fun f : ArithmeticFunction ℤ => (f n:ℂ)) h
    simpa [D,F,B,ArithmeticFunction.mul_apply] using hx
  change finiteDenominator E S s * LSeries F s = (LSeries B s)^2
  rw [← hd.LSeries_eq,pow_two,← ArithmeticFunction.LSeries_mul' hd.LSeriesSummable hf,
    he,ArithmeticFunction.LSeries_mul' hb hb]

theorem gaussian_order {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1=0 ∧ (Module.finrank ℤ E.Point : WithTop ℤ)=meromorphicOrderAt L 1 := by
  apply order_eq_of_incomplete_square S ∅ hL
  intro z hz
  simpa only [finiteDenominator,Finset.prod_empty,one_mul] using gaussian_square z hz

/-- Existence is part of the Gaussian test: the order assertion has a
meromorphic continuation to which it applies. -/
theorem gaussian_continuation : ∃ L, HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1=0 := by
  classical
  obtain ⟨B,hB⟩ := CongruentDyadic.squarefree_continuation 1 squarefree_one
  simp only [Nat.cast_one] at hB
  let d := finiteDenominator E S
  let g (z : ℂ) := (B z)^2 / d z
  let L (z : ℂ) := if 3/2<z.re then E.LSeries z else g z
  have hd : Meromorphic d := fun z => ((finite_entire E S).analyticAt z).meromorphicAt
  have hn : meromorphicOrderAt d 1≠⊤ := by
    have hd1 : AnalyticAt ℂ d 1 := (finite_unit E S).1
    rw [hd1.meromorphicOrderAt_eq,hd1.analyticOrderAt_eq_zero.mpr (finite_unit E S).2]
    decide
  have hM : HasseWeil.HasMeromorphicContinuation E L := by
    refine ⟨fun z => ?_,fun z hz => if_pos hz⟩
    have hnz := hd.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨1,hn⟩ z
    have he : L =ᶠ[𝓝[≠] z] g := by
      filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hd z)).mp hnz] with w hw
      dsimp [L]
      split_ifs with h
      · apply (eq_div_iff hw).2
        rw [hB.2 w h,mul_comm]
        exact gaussian_square w h
      · rfl
    exact (MeromorphicAt.meromorphicAt_congr he).mpr
      (((hB.1 z).meromorphicAt.pow 2).div (hd z))
  exact ⟨L,hM,(gaussian_order hM).1⟩

#print axioms gaussian_square
#print axioms gaussian_order
#print axioms gaussian_continuation
end GaussianRank
