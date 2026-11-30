import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# A bounded time-dependent change of coordinates for scalar linear ODEs

For x' = (c + g'(t))x with bounded differentiable g, y = exp(-g(t))x
gives y' = c y. The original equation is uniformly exponentially stable
exactly when c < 0. A differentiable quadratic Lyapunov function in the
original coordinates is V(t,x) = exp(-2g(t))x².
-/
namespace ScalarNormalForm
open Real Filter
noncomputable section

def orbit (g : ℝ → ℝ) (c s x t : ℝ) : ℝ :=
  exp (c*(t-s) + g t - g s) * x

def coordinate (g : ℝ → ℝ) (t x : ℝ) : ℝ := exp (-g t) * x

def energy (g : ℝ → ℝ) (t x : ℝ) : ℝ := exp (-2*g t) * x^2

theorem initial (g : ℝ → ℝ) (c s x : ℝ) : orbit g c s x s = x := by simp [orbit]

theorem orbit_solves {g : ℝ → ℝ} {t d : ℝ} (hg : HasDerivAt g d t) (c s x : ℝ) :
    HasDerivAt (orbit g c s x) ((c+d)*orbit g c s x t) t := by
  have hh := (((((hasDerivAt_id t).sub_const s).const_mul c).add hg).sub_const (g s)).exp
  apply (hh.mul_const x).congr_deriv
  dsimp [orbit]
  ring

/-- Uniqueness also holds for solutions with a one-sided derivative at the initial time. -/
theorem unique_forward {g u dg : ℝ → ℝ} {c s : ℝ}
    (hg : ∀ t, HasDerivAt g (dg t) t)
    (hu : ∀ t ∈ Set.Ici s, HasDerivWithinAt u ((c+dg t)*u t) (Set.Ici s) t)
    {t : ℝ} (ht : s ≤ t) : u t = orbit g c s (u s) t := by
  let v (z : ℝ) := exp (-(c*(z-s)+g z-g s)) * u z
  have hv : ∀ z ∈ Set.Ici s, HasDerivWithinAt v 0 (Set.Ici s) z := by
    intro z hz
    have h := (((((hasDerivAt_id z).sub_const s).const_mul c).add (hg z)).sub_const (g s)).neg.exp
    apply (h.hasDerivWithinAt.mul (hu z hz)).congr_deriv
    dsimp
    ring
  have he := (convex_Ici s).norm_image_sub_le_of_norm_hasDerivWithin_le hv
    (fun z _ => by simp : ∀ z ∈ Set.Ici s, ‖(0:ℝ)‖ ≤ (0:ℝ)) (Set.self_mem_Ici) (Set.mem_Ici.mpr ht)
  have hvst : v t = v s := sub_eq_zero.mp (by simpa using he)
  have hvs : v s = u s := by simp [v]
  rw [← hvs,← hvst]
  unfold orbit v
  rw [← mul_assoc, ← exp_add]
  simp

theorem coordinate_orbit (g : ℝ → ℝ) (c s x t : ℝ) :
    coordinate g t (orbit g c s x t) = exp (c*(t-s)) * coordinate g s x := by
  unfold coordinate orbit
  simp only [← mul_assoc, ← exp_add]
  congr 2
  ring

theorem coordinate_derivative {g u : ℝ → ℝ} {c t d : ℝ} (hg : HasDerivAt g d t)
    (hu : HasDerivAt u ((c+d)*u t) t) :
    HasDerivAt (fun v => coordinate g v (u v)) (c*coordinate g t (u t)) t := by
  apply ((hg.neg.exp).mul hu).congr_deriv
  dsimp [coordinate]
  ring

theorem energy_derivative {g u : ℝ → ℝ} {c t d : ℝ} (hg : HasDerivAt g d t)
    (hu : HasDerivAt u ((c+d)*u t) t) :
    HasDerivAt (fun v => energy g v (u v)) (2*c*energy g t (u t)) t := by
  apply (((hg.const_mul (-2)).exp).mul (hu.pow 2)).congr_deriv
  dsimp [energy]
  ring

theorem energy_positive (g : ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    0 < energy g t x := mul_pos (exp_pos _) (sq_pos_of_ne_zero hx)

theorem energy_bounds {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) (t x : ℝ) :
    exp (-2*M) * x^2 ≤ energy g t x ∧ energy g t x ≤ exp (2*M) * x^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hg t)
  exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (sq_nonneg x),
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (sq_nonneg x)⟩

def ExpStable (g : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ α > (0:ℝ), ∀ s t, s ≤ t → ∀ x,
    |orbit g c s x t| ≤ K * exp (-α*(t-s)) * |x|

theorem expStable_iff {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) (c : ℝ) :
    ExpStable g c ↔ c < 0 := by
  constructor
  · rintro ⟨K,hK,α,hα,h⟩
    by_contra! hc
    let t := max 0 ((log K + 2*M + 1)/α)
    have ht : 0 ≤ t := le_max_left _ _
    have hlarge : log K + 2*M + 1 ≤ t*α :=
      (div_le_iff₀ hα).mp (le_max_right _ _)
    have hh := h 0 t ht 1
    simp only [orbit,sub_zero,mul_one,abs_one,abs_of_pos (exp_pos _)] at hh
    nth_rw 1 [← exp_log hK] at hh
    rw [← exp_add,exp_le_exp] at hh
    obtain ⟨hlt,_⟩ := abs_le.mp (hg t)
    obtain ⟨_,hu0⟩ := abs_le.mp (hg 0)
    nlinarith [mul_nonneg hc ht]
  · intro hc
    refine ⟨exp (2*M),exp_pos _, -c,neg_pos.mpr hc,?_⟩
    intro s t _ x
    simp only [orbit, abs_mul, abs_of_pos (exp_pos _), neg_neg, ← exp_add]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
    apply exp_le_exp.mpr
    obtain ⟨_,hu⟩ := abs_le.mp (hg t)
    obtain ⟨hl,_⟩ := abs_le.mp (hg s)
    linarith

#print axioms unique_forward
#print axioms orbit_solves
#print axioms coordinate_derivative
#print axioms energy_derivative
#print axioms energy_bounds
#print axioms expStable_iff
end
end ScalarNormalForm
