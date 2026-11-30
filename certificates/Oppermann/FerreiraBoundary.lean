import FerreiraMellin
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The remainder after subtracting the cutoff functions 1/t and c.
A differentiable correction on the positive real axis would give this
remainder a holomorphic Mellin transform on Re(z)>-1. -/
namespace FerreiraBoundary
open FerreiraMellin Complex Filter Topology Asymptotics MeasureTheory Set
noncomputable section

theorem continuous_tau : ContinuousOn tau (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  have h : ContinuousOn tau (Ioi (x/2)) := by
    apply continuousOn_tsum (u:=fun p => ‖term p (x/2)‖)
    · intro p; unfold term; fun_prop
    · exact (sum_at _ (by linarith)).norm
    · intro p t ht
      change x/2 < t at ht
      rw [norm_term, norm_term]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [freq_pos p])) (norm_nonneg _)
  exact (h.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

theorem decay : tau =O[atTop] (fun t : ℝ => Real.exp (-(1/2:ℝ)*t)) := by
  apply isBigO_iff.mpr
  refine ⟨∑' p, ‖term p (1/2)‖, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsum := (sum_at (1/2) (by norm_num)).norm
  refine (norm_tsum_le_tsum_norm (sum_at t (by linarith)).norm).trans ?_
  rw [← tsum_mul_right]
  apply Summable.tsum_le_tsum _ (sum_at t (by linarith)).norm (hsum.mul_right _)
  intro p
  rw [norm_term,norm_term,mul_assoc,←Real.exp_add]
  have one : 1 ≤ freq p := by
    have h : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_le
    nlinarith [freq_sq p, freq_pos p]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr ht)]

def principal (t : ℝ) : ℂ := (Ioc (0:ℝ) 1).indicator (fun x => (x:ℂ)⁻¹) t
def constant (c : ℂ) (t : ℝ) : ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => c) t
def rem (c : ℂ) := tau - principal - constant c

theorem local_rem (c : ℂ) : LocallyIntegrableOn (rem c) (Ioi 0) := by
  have hi : ContinuousOn (fun t : ℝ => (t:ℂ)⁻¹) (Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.inv₀ (fun t ht => Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  have cut {g : ℝ → ℂ} (hg : LocallyIntegrableOn g (Ioi 0)) :
      LocallyIntegrableOn ((Ioc (0:ℝ) 1).indicator g) (Ioi 0) := by
    intro x hx
    obtain ⟨u,hu,hg'⟩ := hg x hx
    exact ⟨u,hu,hg'.indicator measurableSet_Ioc⟩
  exact ((continuous_tau.locallyIntegrableOn isOpen_Ioi.measurableSet).sub
    (cut (hi.locallyIntegrableOn isOpen_Ioi.measurableSet))).sub
    (cut (continuousOn_const.locallyIntegrableOn isOpen_Ioi.measurableSet))

theorem decay_rem (c : ℂ) : rem c =O[atTop] (fun t : ℝ => Real.exp (-(1/2:ℝ)*t)) := by
  refine decay.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have h : t ∉ Ioc (0:ℝ) 1 := fun h => (not_le.mpr ht) h.2
  simp [rem, constant, principal, h]

theorem near_rem {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0)
    (h : (fun t : ℝ => tau t - (t:ℂ)⁻¹) =ᶠ[𝓝[>] 0] f) :
    rem (f 0) =O[𝓝[>] 0] (fun t : ℝ => t^(1:ℝ)) := by
  have base := hf.isBigO_sub.mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply base.congr' _ _
  · filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t he hp hl
    have ht : t ∈ Ioc (0:ℝ) 1 := ⟨hp,le_of_lt hl⟩
    simp only [rem,Pi.sub_apply,principal,constant,indicator_of_mem ht] 
    rw [he]
  · simp

theorem regular {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0)
    (h : (fun t : ℝ => tau t - (t:ℂ)⁻¹) =ᶠ[𝓝[>] 0] f) {z : ℂ} (hz : -1 < z.re) :
    AnalyticAt ℂ (mellin (rem (f 0))) z := by
  apply DifferentiableOn.analyticAt (s:={w : ℂ | -1 < w.re}) _ ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  intro w hw
  exact (mellin_differentiableAt_of_isBigO_rpow_exp (b:= -1) (by norm_num : 0<(1/2:ℝ))
    (local_rem _) (decay_rem _) (by simpa only [neg_neg] using near_rem hf h) hw).differentiableWithinAt

#print axioms continuous_tau
#print axioms decay
#print axioms regular
end
end FerreiraBoundary
