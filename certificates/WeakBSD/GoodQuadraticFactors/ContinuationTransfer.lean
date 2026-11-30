import OrderTransfer
import Mathlib.NumberTheory.LSeries.Injectivity

/-! Continuation transfers on a quadratic Euler-factor identity away from a
finite set. Both directions construct the missing continuation. The reverse
direction permits isolated zeros of the known downstairs L-function. -/
namespace ContinuationTransfer
open WeierstrassCurve NumberFieldEuler OmittedEuler FiniteEulerRemoval Filter
open scoped Topology Classical
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

private theorem first_coeff (E : WeierstrassCurve K) : E.LFunction 1 = 1 := by
  apply ArithmeticFunction.IsMultiplicative.map_one
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
  let _ : Finite k := Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K:=K)).toEquiv
  let _ : Fintype k := Fintype.ofFinite k
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · change IsPrimePow (Nat.card k)
    simpa only [Nat.card_eq_fintype_card] using FiniteField.isPrimePow_card k
  · simp [localPowerSeries]

theorem continuation_nontrivial (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hl : HasseWeil.HasMeromorphicContinuation E L) (z : ℂ) : meromorphicOrderAt L z ≠ ⊤ := by
  let f := fun n : ℕ => (E.LFunction n : ℂ)
  have su : LSeriesSummable f 3 := BSDResearch.LSeriesSummable_of_three_halves_lt_re E (by norm_num)
  have ab := su.abscissaOfAbsConv_le
  have lim : Tendsto (fun x : ℝ => E.LSeries (x:ℂ)) atTop (𝓝 1) := by
    have lt : LSeries.abscissaOfAbsConv f < ⊤ := ab.trans_lt (by simp)
    simpa [f,WeierstrassCurve.LSeries,Function.comp_def,first_coeff] using LSeries.tendsto_atTop lt
  obtain ⟨x,hx,nonzero⟩ := ((eventually_gt_atTop (3:ℝ)).and (lim.eventually_ne one_ne_zero)).exists
  have a : AnalyticAt ℂ E.LSeries (x:ℂ) := LSeries_analyticOnNhd f _ (ab.trans_lt (by
    simp only [Complex.ofReal_re,Complex.re_ofNat]; exact_mod_cast hx))
  have hp : (3:ℝ)/2 < (x:ℂ).re := by simp; linarith
  have al : AnalyticAt ℂ L (x:ℂ) := a.congr (Filter.eventually_of_mem ((Complex.isOpen_re_gt _).mem_nhds hp)
    (fun w hw => (hl.2 w hw).symm))
  apply hl.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp _ z
  refine ⟨(x:ℂ),?_⟩
  rw [al.meromorphicOrderAt_eq,al.analyticOrderAt_eq_zero.mpr (by rwa [hl.2 _ hp])]
  decide

private theorem patch (E : WeierstrassCurve K) (num den : ℂ → ℂ)
    (hn : Meromorphic num) (hd : Meromorphic den) (nz : ∀ z, meromorphicOrderAt den z ≠ ⊤)
    (identity : ∀ z : ℂ, 3/2 < z.re → E.LSeries z * den z = num z) :
    ∃ L, HasseWeil.HasMeromorphicContinuation E L := by
  let g (z : ℂ) := num z / den z
  let L (z : ℂ) := if 3/2 < z.re then E.LSeries z else g z
  refine ⟨L,fun z => ?_,fun z hz => if_pos hz⟩
  have h : L =ᶠ[𝓝[≠] z] g := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hd z)).mp (nz z)] with w hw
    dsimp [L]; split_ifs with hw'
    · exact (eq_div_iff hw).mpr (identity w hw')
    · rfl
  exact (MeromorphicAt.meromorphicAt_congr h).mpr ((hn z).div (hd z))

private theorem denM (E : WeierstrassCurve K) (S : Finset (Place K)) : Meromorphic (finiteDenominator E S) :=
  fun z => ((finite_entire E S).analyticAt z).meromorphicAt

private theorem denOrder (E : WeierstrassCurve K) (S : Finset (Place K)) (z : ℂ) :
    meromorphicOrderAt (finiteDenominator E S) z ≠ ⊤ := by
  apply (denM E S).exists_meromorphicOrderAt_ne_top_iff_forall.mp _ z
  refine ⟨1,?_⟩
  obtain ⟨a,nz⟩ := finite_unit E S
  rw [a.meromorphicOrderAt_eq,a.analyticOrderAt_eq_zero.mpr nz]
  decide

private theorem evaluated (E : WeierstrassCurve K) (S : Finset (Place K)) (z : ℂ) (hz : 3/2 < z.re) :
    LSeriesHasSum (lc (denSet E S * E.LFunction)) z (finiteDenominator E S z * E.LSeries z) := by
  rw [lc_mul]
  exact (hasSum_denSet E S z).convolution (BSDResearch.LSeriesSummable_of_three_halves_lt_re E hz).LSeriesHasSum

theorem equivalence (E T : WeierstrassCurve K) (U : WeierstrassCurve F) (bad : Finset (Place K))
    (good : ∀ v ∉ bad, (∏ w : lies (L:=F) v, NumberFieldEuler.fac U w.1) =
      NumberFieldEuler.fac E v * NumberFieldEuler.fac T v)
    {LE : ℂ → ℂ} (he : HasseWeil.HasMeromorphicContinuation E LE) :
    (∃ LU, HasseWeil.HasMeromorphicContinuation U LU) ↔ (∃ LT, HasseWeil.HasMeromorphicContinuation T LT) := by
  let above := OrderTransfer.primesAbove (L:=F) bad
  let du := finiteDenominator U above
  let de := finiteDenominator E bad
  let dt := finiteDenominator T bad
  have id (z : ℂ) (hz : 3/2 < z.re) :
      du z*U.LSeries z = (de z*E.LSeries z)*(dt z*T.LSeries z) := by
    have a := evaluated U above z hz
    have b := (evaluated E bad z hz).convolution (evaluated T bad z hz)
    rw [OrderTransfer.incomplete E T U bad good,lc_mul] at a
    exact a.unique b
  constructor
  · rintro ⟨LU,hu⟩
    apply patch T (du * LU) ((de * LE) * dt) ((denM U above).mul hu.1)
      (((denM E bad).mul he.1).mul (denM T bad))
    · intro z
      rw [meromorphicOrderAt_mul (((denM E bad z).mul (he.1 z))) (denM T bad z),
        meromorphicOrderAt_mul (denM E bad z) (he.1 z)]
      simp [denOrder,continuation_nontrivial E he]
    · intro z hz
      simp only [Pi.mul_apply,he.2 z hz,hu.2 z hz]
      rw [id z hz]; ring
  · rintro ⟨LT,ht⟩
    apply patch U ((de * LE) * (dt * LT)) du (((denM E bad).mul he.1).mul ((denM T bad).mul ht.1))
      (denM U above) (denOrder U above)
    intro z hz
    simp only [Pi.mul_apply,he.2 z hz,ht.2 z hz]
    rw [mul_comm]; exact id z hz

#print axioms continuation_nontrivial
#print axioms equivalence
end
end ContinuationTransfer
