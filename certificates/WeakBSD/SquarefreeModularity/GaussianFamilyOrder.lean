import GaussianFamilyProduct
import GaussianRankFamily

/-! For all positive natural congruent-number parameters, incomplete Gaussian
base change is the square of the rational L-function. This proves a central
order comparison for every registered continuation. Squarefree rational
modularity also supplies an actual Gaussian meromorphic continuation. -/
namespace GaussianFamily
open NumberField IsDedekindDomain WeierstrassCurve ArithmeticFunction Filter
open FiniteEulerRemoval OmittedEuler BSDTwistPointTrace
open scoped Topology Classical

private theorem removed_sum {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k)
    (S : Finset (Places k)) (z : ℂ) (hz : 3/2<z.re) :
    LSeriesHasSum (fun n => (((denSet W S*W.LFunction) n):ℂ)) z
      (finiteDenominator W S z * W.LSeries z) := by
  let d : ArithmeticFunction ℂ := denSet W S
  let f : ArithmeticFunction ℂ := W.LFunction
  have h := ArithmeticFunction.LSeriesHasSum_mul (f:=d) (g:=f) (hasSum_denSet W S z)
    (BSDResearch.LSeriesSummable_of_three_halves_lt_re W hz).LSeriesHasSum
  change LSeriesHasSum (fun n => (((denSet W S*W.LFunction : A):ArithmeticFunction ℂ) n)) z _
  rwa [ArithmeticFunction.intCoe_mul]

theorem incomplete_square (n : ℕ) (hn : n≠0) (z : ℂ) (hz : 3/2<z.re) :
    finiteDenominator (curve (n:K)) ((bad n).biUnion block) z * (curve (n:K)).LSeries z =
      (finiteDenominator (curve (n:ℚ)) (bad n) z * (curve (n:ℚ)).LSeries z)^2 := by
  let a : A := denSet (curve (n:ℚ)) (bad n)*(curve (n:ℚ)).LFunction
  let b : ArithmeticFunction ℂ := a
  have hr := removed_sum (curve (n:ℚ)) (bad n) z hz
  have h := ArithmeticFunction.LSeriesHasSum_mul (f:=b) (g:=b) hr hr
  have hg := removed_sum (curve (n:K)) ((bad n).biUnion block) z hz
  rw [incomplete_coefficients n hn,pow_two] at hg
  change LSeriesHasSum (fun m => (((a*a : A):ArithmeticFunction ℂ) m)) z _ at hg
  rw [ArithmeticFunction.intCoe_mul] at hg
  rw [pow_two,←hg.LSeries_eq,←h.LSeries_eq]

theorem double_order (n : ℕ) (hn : n≠0) {B L : ℂ → ℂ}
    (hB : HasseWeil.HasMeromorphicContinuation (curve (n:ℚ)) B)
    (hL : HasseWeil.HasMeromorphicContinuation (curve (n:K)) L) :
    meromorphicOrderAt L 1 = meromorphicOrderAt B 1 + meromorphicOrderAt B 1 := by
  apply order_add_of_incomplete_identity (curve (n:K)) (curve (n:ℚ)) (curve (n:ℚ))
    ((bad n).biUnion block) (bad n) (bad n) hL hB hB
  intro z hz
  simpa only [pow_two] using incomplete_square n hn z hz

theorem squarefree_continuation (n : ℕ) (hn : Squarefree n) :
    ∃ L, HasseWeil.HasMeromorphicContinuation (curve (n:K)) L := by
  classical
  obtain ⟨B,hB⟩ := CongruentDyadic.squarefree_continuation n hn
  let d := finiteDenominator (curve (n:K)) ((bad n).biUnion block)
  let e := finiteDenominator (curve (n:ℚ)) (bad n)
  let g (z : ℂ) := (e z * B z)^2 / d z
  let L (z : ℂ) := if 3/2<z.re then (curve (n:K)).LSeries z else g z
  have hd : Meromorphic d := fun z => ((finite_entire _ _).analyticAt z).meromorphicAt
  have he : Meromorphic e := fun z => ((finite_entire _ _).analyticAt z).meromorphicAt
  have hnz1 : meromorphicOrderAt d 1≠⊤ := by
    have hd1 : AnalyticAt ℂ d 1 := (finite_unit _ _).1
    rw [hd1.meromorphicOrderAt_eq,hd1.analyticOrderAt_eq_zero.mpr (finite_unit _ _).2]
    decide
  refine ⟨L,fun z => ?_,fun z hz => if_pos hz⟩
  have hnz := hd.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨1,hnz1⟩ z
  have hpunct : L =ᶠ[𝓝[≠] z] g := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hd z)).mp hnz] with w hw
    dsimp [L]
    split_ifs with h
    · apply (eq_div_iff hw).2
      rw [hB.2 w h,mul_comm]
      exact incomplete_square n hn.ne_zero w h
    · rfl
  exact (MeromorphicAt.meromorphicAt_congr hpunct).mpr
    ((((he z).mul (hB.1 z).meromorphicAt).pow 2).div (hd z))

theorem upper_iff (n : ℕ) (hn : n≠0) {B L : ℂ → ℂ}
    (hB : HasseWeil.HasMeromorphicContinuation (curve (n:ℚ)) B)
    (hL : HasseWeil.HasMeromorphicContinuation (curve (n:K)) L) :
    (meromorphicOrderAt L 1 ≤ (Module.finrank ℤ (curve (n:K)).toAffine.Point : WithTop ℤ)) ↔
      meromorphicOrderAt B 1 ≤ (Module.finrank ℤ (curve (n:ℚ)).toAffine.Point : WithTop ℤ) := by
  have h := GaussianRankFamily.rank_double (n:ℚ) (Nat.cast_ne_zero.mpr hn)
  have he : (BSDQuadratic.congruentCurve (n:ℚ)).baseChange K=(curve (n:K)).toAffine := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange,WeierstrassCurve.baseChange,BSDQuadratic.congruentCurve,curve]
  rw [he,two_mul] at h
  rw [double_order n hn hB hL,h]
  push_cast
  cases hh : meromorphicOrderAt B 1 with
  | top => simp
  | coe m =>
    let r : ℤ := Module.finrank ℤ (curve (n:ℚ)).toAffine.Point
    change ((m : WithTop ℤ)+(m : WithTop ℤ) ≤ (r : WithTop ℤ)+(r : WithTop ℤ)) ↔
      ((m : WithTop ℤ) ≤ (r : WithTop ℤ))
    simp only [←WithTop.coe_add,WithTop.coe_le_coe]
    omega

/-- Only the independently known rational order remains as input for the
formal order-four example over the Gaussian number field. -/
theorem area34_order_four {B : ℂ → ℂ}
    (hB : HasseWeil.HasMeromorphicContinuation (curve (34:ℚ)) B)
    (h2 : meromorphicOrderAt B 1=2) :
    ∃ L, HasseWeil.HasMeromorphicContinuation (curve (34:K)) L ∧ meromorphicOrderAt L 1=4 := by
  obtain ⟨L,hL⟩ := squarefree_continuation 34 (by decide +kernel)
  have h := double_order 34 (by decide) hB hL
  rw [h2] at h
  exact ⟨L,hL,h.trans (by norm_num)⟩

#print axioms area34_order_four
#print axioms incomplete_square
#print axioms double_order
#print axioms squarefree_continuation
#print axioms upper_iff
end GaussianFamily
