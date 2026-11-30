import OmittedEuler
import EulerPolynomialEvaluation

/-! Finite removal of registered Euler factors, for both the arithmetic
function of Dirichlet coefficients and its complex Dirichlet series. -/
namespace FiniteEulerRemoval
open NumberField IsDedekindDomain IsLocalRing WeierstrassCurve ArithmeticFunction Filter
open scoped Classical BigOperators
noncomputable section
variable {k : Type} [Field k] [NumberField k]
abbrev Places (k : Type) [Field k] [NumberField k] := HeightOneSpectrum (𝓞 k)
abbrev A := ArithmeticFunction ℤ
abbrev fac (W : WeierstrassCurve k) (v : Places k) : A :=
  (W.baseChange (v.adicCompletion k)).localEulerFactor (v.adicCompletionIntegers k)
abbrev polynomial (W : WeierstrassCurve k) (v : Places k) :=
  (W.baseChange (v.adicCompletion k)).localPolynomial (v.adicCompletionIntegers k)
abbrev q (v : Places k) := Nat.card (ResidueField (v.adicCompletionIntegers k))
def den (W : WeierstrassCurve k) (v : Places k) : A := ofPowerSeries (q v) (polynomial W v)
def denSet (W : WeierstrassCurve k) (s : Finset (Places k)) : A := ∏ v ∈ s, den W v

theorem cancel (W : WeierstrassCurve k) (v : Places k) : den W v * fac W v=1 := by
  change ofPowerSeries (q v) _ * ofPowerSeries (q v) (PowerSeries.invOfUnit ((polynomial W v):PowerSeries ℤ) 1)=1
  rw [←map_mul,PowerSeries.mul_invOfUnit _ 1,map_one]
  unfold polynomial localPolynomial
  split_ifs <;> simp

theorem cancel_set (W : WeierstrassCurve k) {s t : Finset (Places k)} (h : s⊆t) :
    denSet W s*(∏ v∈t, fac W v)=∏ v∈t\s,fac W v := by
  have hs : denSet W s*(∏ v∈s,fac W v)=1 := by
    unfold denSet
    rw [←Finset.prod_mul_distrib]
    simp [cancel]
  rw [← Finset.prod_sdiff (f:=fac W) h,mul_left_comm,hs,mul_one]

theorem stable_mul {ι : Type*} {L : Filter ι} (f g : ι → A) (a b : A)
    (hf : ∀ n, ∀ᶠ i in L, f i n=a n) (hg : ∀ n, ∀ᶠ i in L, g i n=b n) (n : ℕ) :
    ∀ᶠ i in L, (f i*g i) n=(a*b) n := by
  have h := (eventually_all_finset n.divisorsAntidiagonal).mpr
    (fun d _ => (hf d.1).and (hg d.2))
  filter_upwards [h] with i hi
  simp only [ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun d hd => congrArg₂ (· * ·) (hi d hd).1 (hi d hd).2

theorem stable_fac (W : WeierstrassCurve k) (n : ℕ) :
    ∀ᶠ t : Finset (Places k) in atTop, (∏ v∈t,fac W v) n = W.LFunction n := by
  let G (v : Places k) := (W.baseChange (v.adicCompletion k)).localPowerSeries (v.adicCompletionIntegers k)
  have : Northcott (q (k:=k)) := BSDResearch.local_card_northcott (K:=k)
  exact tendsTo_eulerProduct_ofPowerSeries q G (fun v => PowerSeries.constantCoeff_invOfUnit _ 1) n

theorem stable_removed (W : WeierstrassCurve k) (s : Finset (Places k)) (n : ℕ) :
    ∀ᶠ t : Finset (Places k) in atTop, (∏ v∈t\s,fac W v) n=(denSet W s*W.LFunction) n := by
  have h := stable_mul (fun _ : Finset (Places k) => denSet W s) (fun t => ∏ v∈t,fac W v)
    _ _ (fun _ => .of_forall fun _ => rfl) (stable_fac W) n
  filter_upwards [eventually_ge_atTop s,h] with t ht H
  rwa [cancel_set W ht] at H

theorem hasSum_den (W : WeierstrassCurve k) (v : Places k) (z : ℂ) :
    LSeriesHasSum (fun n => (den W v n:ℂ)) z
      (OmittedEuler.denominator (v.adicCompletionIntegers k) (W.baseChange (v.adicCompletion k)) z) := by
  let : Finite (ResidueField (v.adicCompletionIntegers k)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K:=k)).toEquiv
  exact EulerPolynomialEvaluation.hasSum (q v) Finite.one_lt_card (polynomial W v) z

theorem hasSum_denSet (W : WeierstrassCurve k) (s : Finset (Places k)) (z : ℂ) :
    LSeriesHasSum (fun n => (denSet W s n:ℂ)) z (OmittedEuler.finiteDenominator W s z) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [denSet,OmittedEuler.finiteDenominator] using
      EulerPolynomialEvaluation.hasSum 2 (by decide) (1:Polynomial ℤ) z
  | insert v s hv ih =>
    simp only [denSet,Finset.prod_insert hv,OmittedEuler.finiteDenominator]
    let a : ArithmeticFunction ℂ := den W v
    let b : ArithmeticFunction ℂ := denSet W s
    have h : LSeriesHasSum (fun n => (a*b) n) z _ :=
      ArithmeticFunction.LSeriesHasSum_mul (f:=a) (g:=b) (hasSum_den W v z) ih
    convert h using 1
    · ext n
      simp [a,b,denSet,ArithmeticFunction.mul_apply]
    · rfl

#print axioms cancel_set
#print axioms stable_removed
#print axioms hasSum_denSet
end
end FiniteEulerRemoval
