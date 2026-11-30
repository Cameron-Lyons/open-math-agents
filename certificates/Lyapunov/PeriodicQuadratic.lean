import PeriodicScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Necessity and sufficiency of a classical periodic quadratic Lyapunov function -/
namespace ScalarNormalForm.PeriodicScalar
open Real MeasureTheory
open scoped Interval
noncomputable section

/-- V(t,x)=p(t)x² has orbital derivative (p'(t)+2a(t)p(t))x². -/
def StrictQuadratic (a : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ p dp : ℝ → ℝ, (∀ t, 0 < p t) ∧ Function.Periodic p T ∧ Continuous dp ∧
    (∀ t, HasDerivAt p (dp t) t) ∧ ∀ t, dp t + 2*a t*p t < 0

theorem criterion {a : ℝ → ℝ} {T : ℝ} (ha : Continuous a) (hp : Function.Periodic a T)
    (hT : 0 < T) : (ODEStable a ∧ ODEAttracting a) ↔ StrictQuadratic a T := by
  rw [asymptotic_iff_integral_neg ha hp hT]
  constructor
  · intro hneg
    let p (t : ℝ) := exp (-2*correction a T t)
    let dp (t : ℝ) := p t * (-2*(a t - mean a T))
    have hd (t : ℝ) : HasDerivAt p (dp t) t :=
      ((derivative ha T t).const_mul (-2)).exp
    have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    refine ⟨p,dp,fun t => exp_pos _,?_,?_,hd,?_⟩
    · intro t
      simp only [p,correction_periodic ha hp hT t]
    · exact hc.mul (continuous_const.mul (ha.sub continuous_const))
    · intro t
      have hm : mean a T < 0 := div_neg_of_neg_of_pos hneg hT
      have hpt : 0 < p t := exp_pos _
      calc dp t + 2*a t*p t = 2*mean a T*p t := by dsimp [dp]; ring
           _ < 0 := mul_neg_of_neg_of_pos (by linarith) hpt
  · rintro ⟨p,dp,hpos,hper,_,hd,hneg⟩
    let A (t : ℝ) := ∫ v in 0..t, a v
    let v (t : ℝ) := p t * exp (2*A t)
    have hA (t : ℝ) : HasDerivAt A (a t) t :=
      intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
        ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    have hder (t : ℝ) : HasDerivAt v ((dp t + 2*a t*p t) * exp (2*A t)) t := by
      apply ((hd t).mul (((hA t).const_mul 2).exp)).congr_deriv
      ring
    have hv : StrictAnti v := strictAnti_of_hasDerivAt_neg hder
      (fun t => mul_neg_of_neg_of_pos (hneg t) (exp_pos _))
    have he : p 0 * exp (2*A T) < p 0 * 1 := by
      have hpT : p T = p 0 := by simpa using hper 0
      simpa [v,hpT,A] using hv hT
    have he' := exp_lt_one_iff.mp ((mul_lt_mul_iff_right₀ (hpos 0)).mp he)
    change 2 * (∫ v in 0..T, a v) < 0 at he'
    linarith

theorem quadratic_derivative {p u a : ℝ → ℝ} {t d : ℝ}
    (hp : HasDerivAt p d t) (hu : HasDerivAt u (a t * u t) t) :
    HasDerivAt (fun z => p z * (u z)^2) ((d + 2*a t*p t)*(u t)^2) t := by
  apply (hp.mul (hu.pow 2)).congr_deriv
  simp only [Pi.pow_apply]
  ring

#print axioms criterion
#print axioms quadratic_derivative
end
end ScalarNormalForm.PeriodicScalar
