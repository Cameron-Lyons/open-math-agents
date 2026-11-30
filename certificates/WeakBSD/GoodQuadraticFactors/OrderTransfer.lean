import NumberFieldEuler
import FiniteEulerRemoval

/-! Transfer the central order directly from equalities of local arithmetic
functions away from a finite set. FiniteEulerRemoval (a10ea14660) and
OmittedEuler supply polynomial evaluation and the nonvanishing of the omitted
Euler denominators at the central point. -/
namespace OrderTransfer
open NumberFieldEuler Filter ArithmeticFunction NumberField IsDedekindDomain
open scoped Classical
noncomputable section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private def fiberEquiv : (Σ i : Place K, lies (L:=L) i) ≃ Place L :=
  Equiv.sigmaFiberEquiv (below (K:=K) (L:=L))

def primesAbove (bad : Finset (Place K)) : Finset (Place L) :=
  (EulerGlue.above (lies (L:=L)) bad).map (fiberEquiv (K:=K) (L:=L)).toEmbedding

private theorem upper_prod (U : WeierstrassCurve L) (bad : Finset (Place K)) :
    (∏ w ∈ primesAbove (L:=L) bad, fac U w) = upstairs U bad := by
  unfold primesAbove
  rw [Finset.prod_map]
  unfold EulerGlue.above upstairs
  rw [Finset.prod_sigma]
  rfl

private theorem cancelAll {k : Type} [Field k] [NumberField k]
    (E : WeierstrassCurve k) (s : Finset (Place k)) :
    FiniteEulerRemoval.denSet E s * (∏ v ∈ s, fac E v) = 1 := by
  change FiniteEulerRemoval.denSet E s * (∏ v ∈ s, FiniteEulerRemoval.fac E v) = 1
  simpa only [Finset.sdiff_self,Finset.prod_empty] using
    FiniteEulerRemoval.cancel_set E (s:=s) (t:=s) (Finset.Subset.refl _)

theorem incomplete (E T : WeierstrassCurve K) (U : WeierstrassCurve L) (bad : Finset (Place K))
    (good : ∀ v ∉ bad, (∏ w : lies (L:=L) v, fac U w.1) = fac E v * fac T v) :
    FiniteEulerRemoval.denSet U (primesAbove bad) * U.LFunction =
      (FiniteEulerRemoval.denSet E bad * E.LFunction) * (FiniteEulerRemoval.denSet T bad * T.LFunction) := by
  let du := FiniteEulerRemoval.denSet U (primesAbove bad)
  let de := FiniteEulerRemoval.denSet E bad
  let dt := FiniteEulerRemoval.denSet T bad
  have hu : du * upstairs U bad = 1 := by rw [←upper_prod]; exact cancelAll U _
  have hd : (de*dt) * downstairs E T bad = 1 := by
    rw [downstairs,Finset.prod_mul_distrib]
    calc
      _ = (de*(∏ v ∈ bad,fac E v))*(dt*(∏ v ∈ bad, fac T v)) := by ac_rfl
      _ = 1 := by rw [show de*(∏ v ∈ bad,fac E v)=1 from cancelAll E _,
                       show dt*(∏ v ∈ bad,fac T v)=1 from cancelAll T _, one_mul]
  change du*U.LFunction = (de*E.LFunction)*(dt*T.LFunction)
  calc
    _ = (du*(de*dt))*(U.LFunction*downstairs E T bad) := by
      rw [show du*(de*dt)*(U.LFunction*downstairs E T bad) =
        (du*U.LFunction)*((de*dt)*downstairs E T bad) by ac_rfl,hd,mul_one]
    _ = _ := by
      rw [coefficients E T U bad good]
      rw [show du*(de*dt)*(E.LFunction*T.LFunction*upstairs U bad) =
        (de*E.LFunction)*(dt*T.LFunction)*(du*upstairs U bad) by ac_rfl,hu,mul_one]

private theorem eval_removed {k : Type} [Field k] [NumberField k] (E : WeierstrassCurve k)
    (S : Finset (Place k)) (z : ℂ) (hz : 3/2 < z.re) :
    LSeriesHasSum (lc (FiniteEulerRemoval.denSet E S * E.LFunction)) z
      (OmittedEuler.finiteDenominator E S z * E.LSeries z) := by
  rw [lc_mul]
  exact (FiniteEulerRemoval.hasSum_denSet E S z).convolution
    (BSDResearch.LSeriesSummable_of_three_halves_lt_re E hz).LSeriesHasSum

theorem central_order (E T : WeierstrassCurve K) (U : WeierstrassCurve L) (bad : Finset (Place K))
    {LE LT LU : ℂ → ℂ} (he : HasseWeil.HasMeromorphicContinuation E LE)
    (ht : HasseWeil.HasMeromorphicContinuation T LT) (hu : HasseWeil.HasMeromorphicContinuation U LU)
    (good : ∀ v ∉ bad, (∏ w : lies (L:=L) v, fac U w.1) = fac E v * fac T v) :
    meromorphicOrderAt LU 1 = meromorphicOrderAt LE 1 + meromorphicOrderAt LT 1 := by
  apply OmittedEuler.order_add_of_incomplete_identity U E T (primesAbove bad) bad bad hu he ht
  intro z hz
  have a := eval_removed U (primesAbove bad) z hz
  have b := (eval_removed E bad z hz).convolution (eval_removed T bad z hz)
  rw [incomplete E T U bad good,lc_mul] at a
  exact a.unique b

theorem rank_bound (E T : WeierstrassCurve K) (U : WeierstrassCurve L) (bad : Finset (Place K))
    [DecidableEq K] [DecidableEq L]
    {LE LT LU : ℂ → ℂ} (he : HasseWeil.HasMeromorphicContinuation E LE)
    (ht : HasseWeil.HasMeromorphicContinuation T LT) (hu : HasseWeil.HasMeromorphicContinuation U LU)
    (good : ∀ v ∉ bad, (∏ w : lies (L:=L) v, fac U w.1) = fac E v * fac T v)
    (r : Module.finrank ℤ E.toAffine.Point + Module.finrank ℤ T.toAffine.Point ≤ Module.finrank ℤ U.toAffine.Point)
    (be : meromorphicOrderAt LE 1 ≤ (Module.finrank ℤ E.toAffine.Point : WithTop ℤ))
    (bt : meromorphicOrderAt LT 1 ≤ (Module.finrank ℤ T.toAffine.Point : WithTop ℤ)) :
    meromorphicOrderAt LU 1 ≤ (Module.finrank ℤ U.toAffine.Point : WithTop ℤ) := by
  rw [central_order E T U bad he ht hu good]
  exact (add_le_add be bt).trans (by exact_mod_cast r)

#print axioms central_order
#print axioms rank_bound
end
end OrderTransfer
