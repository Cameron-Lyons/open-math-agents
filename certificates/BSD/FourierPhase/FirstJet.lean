import CenteredGerm
import Hermitian

/-! For a Hermitian transform, the real logarithmic slope of its nonzero
factor vanishes. Consequently the first derivative of the centered factor
vanishes identically as an obligation. -/
namespace BSDPhase
open scoped ComplexConjugate RealInnerProductSpace
theorem slope_re_zero (G : ℝ → ℂ) (r : ℕ) (F : ℂ → ℂ) (u : F 0 ≠ 0)
    (sm : DifferentiableAt ℂ F 0) (model : ∀ y : ℝ, G y = (y:ℂ)^r * F y)
    (herm : ∀ y, G (-y) = conj (G y)) : (deriv F 0 / F 0).re = 0 := by
  have evenN (y : ℝ) : ‖F (-(y:ℂ))‖ = ‖F (y:ℂ)‖ := by
    by_cases z : y = 0
    · simp [z]
    have h := congrArg (fun x : ℂ => ‖x‖) (herm y)
    rw [model,model,Complex.ofReal_neg,Complex.norm_conj,norm_mul,norm_mul,norm_pow,norm_pow,norm_neg] at h
    exact mul_left_cancel₀ (pow_ne_zero r (norm_ne_zero_iff.mpr (by exact_mod_cast z))) h
  let s := fun t : ℝ => ‖F (t:ℂ)‖^2
  let d := 2 * inner ℝ (F 0) (deriv F 0)
  have hC : HasDerivAt F (deriv F 0) ((0:ℝ):ℂ) := by simpa using sm.hasDerivAt
  have ds : HasDerivAt s d 0 := by simpa [s,d] using hC.comp_ofReal.norm_sq
  have dm : HasDerivAt s d (-(0:ℝ)) := by simpa using ds
  have negs : (s ∘ Neg.neg) = s := funext (fun t => by simp [s,evenN])
  have dn := dm.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  rw [negs] at dn
  have z := ds.unique dn
  dsimp [d] at z
  change 2*(deriv F 0 * conj (F 0)).re = _ at z
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im, mul_neg,sub_neg_eq_add] at z
  rw [Complex.div_re,←add_div]
  apply div_eq_zero_iff.mpr
  left
  linarith

theorem centered_first (F : ℂ → ℂ) (u : F 0 ≠ 0) (sm : DifferentiableAt ℂ F 0)
    (pure : (deriv F 0 / F 0).re = 0) : iteratedDeriv 1 (centered F) 0 = 0 := by
  let w : ℂ := (imagSlope F : ℂ)*Complex.I
  have hw : w = deriv F 0 / F 0 := by
    have h := Complex.re_add_im (deriv F 0 / F 0)
    simpa [w,imagSlope,pure] using h
  have de := (((hasDerivAt_id (0:ℂ)).const_mul (-w)).cexp).mul sm.hasDerivAt
  have e : deriv (centered F) 0 = -w * F 0 + deriv F 0 := by
    change deriv ((fun z : ℂ => Complex.exp (-w*z))*F) 0 = _
    simpa using de.deriv
  rw [iteratedDeriv_one,e,hw]; field_simp [u] <;> ring

#print axioms slope_re_zero
#print axioms centered_first
end BSDPhase
