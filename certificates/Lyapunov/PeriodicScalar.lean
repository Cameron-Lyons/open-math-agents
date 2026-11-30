import ScalarAsymptotic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A complete Lyapunov criterion for scalar linear ODEs with a continuous periodic coefficient

The net logarithmic growth over one period classifies local asymptotic
stability of zero for the actual forward solutions of x'=a(t)x. A periodic
quadratic Lyapunov function realizes the criterion whenever the mean is negative.
-/
namespace ScalarNormalForm.PeriodicScalar
open Real Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def mean (a : ℝ → ℝ) (T : ℝ) : ℝ := (∫ v in 0..T, a v)/T
def correction (a : ℝ → ℝ) (T t : ℝ) : ℝ := (∫ v in 0..t, a v) - mean a T * t

set_option backward.isDefEq.respectTransparency false in
theorem derivative {a : ℝ → ℝ} (ha : Continuous a) (T t : ℝ) :
    HasDerivAt (correction a T) (a t - mean a T) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.aestronglyMeasurable.stronglyMeasurableAtFilter (ha.continuousAt (x := t))
  unfold correction
  apply (h.sub ((hasDerivAt_id t).const_mul (mean a T))).congr_deriv
  simp

theorem correction_periodic {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a)
    (hp : Function.Periodic a T) (hT : 0 < T) : Function.Periodic (correction a T) T := by
  intro t
  unfold correction
  rw [hp.intervalIntegral_add_eq_add 0 t (fun s u => ha.intervalIntegrable s u),zero_add]
  unfold mean
  field_simp [hT.ne']
  ring

theorem correction_bounded {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a)
    (hp : Function.Periodic a T) (hT : 0 < T) : ∃ M : ℝ, ∀ t, |correction a T t| ≤ M := by
  have hc : Continuous (correction a T) := continuous_iff_continuousAt.mpr
    (fun t => (derivative ha T t).continuousAt)
  obtain ⟨M,hM⟩ := ((correction_periodic ha hp hT).isBounded_of_continuous hT.ne' hc).exists_norm_le
  exact ⟨M,fun t => hM _ ⟨t,rfl⟩⟩

def Solves (a : ℝ → ℝ) (s : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici s, HasDerivWithinAt u (a t * u t) (Set.Ici s) t

def ODEStable (a : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ s u, Solves a s u → |u s| < δ →
    ∀ t ≥ s, |u t| < ε

def ODEAttracting (a : ℝ → ℝ) : Prop :=
  ∃ r > (0:ℝ), ∀ s u, Solves a s u → |u s| < r → Tendsto u atTop (𝓝 0)

private theorem solves_orbit {a : ℝ → ℝ} (ha : Continuous a) (T s x : ℝ) :
    Solves a s (orbit (correction a T) (mean a T) s x) := by
  intro t _
  simpa only [show mean a T + (a t - mean a T) = a t by ring] using
    (orbit_solves (derivative ha T t) (mean a T) s x).hasDerivWithinAt (s := Set.Ici s)

private theorem eq_orbit {a u : ℝ → ℝ} {s : ℝ} (ha : Continuous a) (T : ℝ)
    (hu : Solves a s u) {t : ℝ} (ht : s ≤ t) :
    u t = orbit (correction a T) (mean a T) s (u s) t := by
  apply unique_forward (derivative ha T) _ ht
  intro z hz
  simpa only [show mean a T + (a z - mean a T) = a z by ring] using hu z hz

private theorem stability_equiv {a : ℝ → ℝ} (ha : Continuous a) (T : ℝ) :
    ODEStable a ↔ UniformStable (correction a T) (mean a T) := by
  constructor
  · intro hs ε hε
    obtain ⟨δ,hδ,h⟩ := hs ε hε
    refine ⟨δ,hδ,fun s t ht x hx => h s _ (solves_orbit ha T s x) ?_ t ht⟩
    simpa only [initial] using hx
  · intro hs ε hε
    obtain ⟨δ,hδ,h⟩ := hs ε hε
    refine ⟨δ,hδ,fun s u hu hx t ht => ?_⟩
    rw [eq_orbit ha T hu ht]
    exact h s t ht (u s) hx

private theorem attraction_equiv {a : ℝ → ℝ} (ha : Continuous a) (T : ℝ) :
    ODEAttracting a ↔ LocallyAttracting (correction a T) (mean a T) := by
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,fun s x hx => h s _ (solves_orbit ha T s x) ?_⟩
    simpa only [initial] using hx
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,fun s u hu hx => (h s (u s) hx).congr' ?_⟩
    exact (eventually_ge_atTop s).mono (fun t ht => (eq_orbit ha T hu ht).symm)

theorem asymptotic_iff_integral_neg {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a)
    (hp : Function.Periodic a T) (hT : 0 < T) :
    (ODEStable a ∧ ODEAttracting a) ↔ (∫ v in 0..T, a v) < 0 := by
  obtain ⟨M,hm⟩ := correction_bounded ha hp hT
  rw [stability_equiv ha T,attraction_equiv ha T,stability_classification hm]
  unfold mean
  simpa only [zero_mul] using (div_lt_iff₀ hT (b := ∫ v in 0..T, a v) (a := 0))

theorem stable_iff_integral_nonpos {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a)
    (hp : Function.Periodic a T) (hT : 0 < T) :
    ODEStable a ↔ (∫ v in 0..T, a v) ≤ 0 := by
  obtain ⟨M,hm⟩ := correction_bounded ha hp hT
  rw [stability_equiv ha T,uniformStable_iff hm]
  unfold mean
  simpa only [zero_mul] using (div_le_iff₀ hT (b := ∫ v in 0..T, a v) (a := 0))

theorem periodic_energy {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a)
    (hp : Function.Periodic a T) (hT : 0 < T) (x : ℝ) :
    Function.Periodic (fun t => energy (correction a T) t x) T := by
  intro t
  simp only [energy,correction_periodic ha hp hT t]

theorem energy_on_solution {a u : ℝ → ℝ} (ha : Continuous a) (T t : ℝ)
    (hu : HasDerivAt u (a t * u t) t) :
    HasDerivAt (fun v => energy (correction a T) v (u v))
      (2 * mean a T * energy (correction a T) t (u t)) t := by
  apply energy_derivative (derivative ha T t)
  simpa only [show mean a T + (a t - mean a T) = a t by ring] using hu

#print axioms correction_periodic
#print axioms asymptotic_iff_integral_neg
#print axioms stable_iff_integral_nonpos
#print axioms periodic_energy
#print axioms energy_on_solution
end
end ScalarNormalForm.PeriodicScalar
