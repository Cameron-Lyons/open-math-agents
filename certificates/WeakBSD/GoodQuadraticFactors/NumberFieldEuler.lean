import Glue
import InertEuler
import Mathlib.NumberTheory.LSeries.Convolution

/-! A cleared quadratic comparison for the registered number-field L-functions.
Primes are grouped by contraction on rings of integers. The previously audited
BSDResearch residue-norm and absolute-convergence theorems are used. -/
namespace NumberFieldEuler
open NumberField IsDedekindDomain ArithmeticFunction Filter WeierstrassCurve
open scoped NumberField
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
abbrev Place (k : Type*) [Field k] [NumberField k] := HeightOneSpectrum (𝓞 k)

def below (w : Place L) : Place K := w.under (𝓞 K)
def lies (v : Place K) := {w : Place L // below w = v}

instance (v : Place K) : Finite (lies (L := L) v) := by
  let dest (w : lies (L := L) v) : v.asIdeal.primesOver (𝓞 L) :=
    ⟨w.1.asIdeal, w.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩⟩
  exact Finite.of_injective dest (fun _ _ h =>
    Subtype.ext (HeightOneSpectrum.ext (congrArg (fun z : v.asIdeal.primesOver (𝓞 L) => z.1) h)))

noncomputable instance (v : Place K) : Fintype (lies (L := L) v) := Fintype.ofFinite _

def q (v : Place K) : ℕ := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
def ps (W : WeierstrassCurve K) (v : Place K) : PowerSeries ℤ :=
  (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
def fac (W : WeierstrassCurve K) (v : Place K) : ArithmeticFunction ℤ :=
  (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)

private theorem constant_one (W : WeierstrassCurve K) (v : Place K) :
    (ps W v).constantCoeff = 1 := by
  simp [ps,WeierstrassCurve.localPowerSeries,PowerSeries.constantCoeff_invOfUnit]

def downstairs (E T : WeierstrassCurve K) (bad : Finset (Place K)) :=
  ∏ v ∈ bad, fac E v * fac T v
def upstairs (U : WeierstrassCurve L) (bad : Finset (Place K)) :=
  ∏ v ∈ bad, ∏ w : lies (L := L) v, fac U w.1

theorem coefficients (E T : WeierstrassCurve K) (U : WeierstrassCurve L)
    (bad : Finset (Place K))
    (local_eq : ∀ v ∉ bad, (∏ w : lies (L := L) v, fac U w.1) = fac E v * fac T v) :
    U.LFunction * downstairs E T bad = (E.LFunction*T.LFunction) * upstairs U bad := by
  let _ : Northcott (q (K:=K)) := BSDResearch.local_card_northcott
  let _ : Northcott (q (K:=L)) := BSDResearch.local_card_northcott
  let _ (i : Place K) : Fintype {w : Place L // below w = i} := inferInstanceAs (Fintype (lies (L:=L) i))
  exact EulerGlue.places (below (K:=K) (L:=L)) q q (ps E) (ps T) (ps U)
    (constant_one E) (constant_one T) (constant_one U) bad local_eq

def lc (a : ArithmeticFunction ℤ) := fun n : ℕ => (a n : ℂ)

theorem lc_mul (a b : ArithmeticFunction ℤ) :
    lc (a*b) = LSeries.convolution (lc a) (lc b) := by
  funext n
  simp [lc,ArithmeticFunction.mul_apply,LSeries.convolution_def]

/-- A single registered completion factor converges absolutely already at
Re(s)>1/2. The n-th coefficient of the inverse local polynomial is bounded
by (n+1)q^(n/2), and only powers of q occur. -/
theorem summable_factor (W : WeierstrassCurve K) (v : Place K)
    {s : ℂ} (hs : 1/2 < s.re) : LSeriesSummable (lc (fac W v)) s := by
  classical
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  let _ : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  have hq : 1 < q v := by rw [q,Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let r := Real.sqrt (q v) / (q v:ℝ)^s.re
  have qr : (1:ℝ)<q v := by exact_mod_cast hq
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [r]; positivity)]
    apply (div_lt_one (by positivity)).2
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt qr (by linarith)
  have geom : Summable (fun m : ℕ => ((m:ℝ)+1)*r^m) := by
    simpa only [pow_one,Pi.add_apply,add_mul,one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add (summable_geometric_of_norm_lt_one hr)
  let w := fun n : ℕ => ‖LSeries.term (lc (fac W v)) s n‖
  have fac_eq : fac W v = ofPowerSeries (q v) (ps W v) := rfl
  have hc (m : ℕ) : w ((q v)^m) ≤ ((m:ℝ)+1)*r^m := by
    have hn : (q v)^m ≠ 0 := pow_ne_zero _ (by omega)
    have h := BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers K)
      (W.baseChange (v.adicCompletion K)) m
    change |(((ps W v).coeff m:ℤ):ℝ)| ≤ ((m:ℝ)+1)*Real.sqrt (q v)^m at h
    dsimp only [w]
    rw [LSeries.norm_term_eq]
    simp only [hn,if_false,lc,fac_eq,
      ofPowerSeries_apply_pow hq, Complex.norm_intCast,Real.norm_eq_abs,Nat.cast_pow,r,div_pow]
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (m:ℝ) s.re, Real.rpow_mul_natCast (by positivity)]
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hoff (n : ℕ) (hn : n ∉ Set.range ((q v)^·)) : w n=0 := by
    simp [w,LSeries.norm_term_eq,lc,fac_eq,
      ofPowerSeries_apply hq,Function.extend_apply' _ _ _ hn]
  change Summable (LSeries.term _ s)
  exact summable_norm_iff.mp ((Nat.pow_right_injective hq).summable_iff hoff |>.mp
    (geom.of_nonneg_of_le (fun _ => norm_nonneg _) hc))

private theorem summable_prod {I : Type*} (t : Finset I) (f : I → ArithmeticFunction ℤ)
    {s : ℂ} (h : ∀ i ∈ t, LSeriesSummable (lc (f i)) s) :
    LSeriesSummable (lc (∏ i ∈ t,f i)) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    change Summable (LSeries.term (lc 1) s)
    exact summable_of_ne_finset_zero (s:={1}) (fun n hn => by
      have hn' : n≠1 := by simpa using hn
      simp [LSeries.term,lc,ArithmeticFunction.one_apply_ne hn'])
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,lc_mul]
    exact (h i (Finset.mem_insert_self ..)).convolution (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem analytic (E T : WeierstrassCurve K) (U : WeierstrassCurve L)
    (bad : Finset (Place K)) (s : ℂ) (hs : 3/2 < s.re)
    (local_eq : ∀ v ∉ bad, (∏ w : lies (L := L) v, fac U w.1) = fac E v * fac T v) :
    U.LSeries s * LSeries (lc (downstairs E T bad)) s =
      (E.LSeries s * T.LSeries s) * LSeries (lc (upstairs U bad)) s := by
  have sh : 1/2 < s.re := by linarith
  have hd : LSeriesSummable (lc (downstairs E T bad)) s := summable_prod bad _ fun v _ => by
    rw [lc_mul]
    exact (summable_factor E v sh).convolution (summable_factor T v sh)
  have hu : LSeriesSummable (lc (upstairs U bad)) s := summable_prod bad _ fun v _ =>
    summable_prod Finset.univ _ (fun w _ => summable_factor U w.1 sh)
  have e := congrArg (fun a => LSeries (lc a) s) (coefficients E T U bad local_eq)
  have es : LSeriesSummable (lc E.LFunction) s := BSDResearch.LSeriesSummable_of_three_halves_lt_re E hs
  have ts : LSeriesSummable (lc T.LFunction) s := BSDResearch.LSeriesSummable_of_three_halves_lt_re T hs
  have us : LSeriesSummable (lc U.LFunction) s := BSDResearch.LSeriesSummable_of_three_halves_lt_re U hs
  rw [lc_mul, lc_mul, lc_mul, LSeries_convolution' us hd, LSeries_convolution' (es.convolution ts) hu,
    LSeries_convolution' es ts] at e
  exact e

#print axioms coefficients
#print axioms analytic
end
end NumberFieldEuler
