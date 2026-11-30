import Normalized

/-! The central vanishing order fixes the sign, and the logarithmic derivative
of the regular factor fixes the phase and hence the original positive scale. -/
namespace BSDPhase
open Filter BSDFourierScale9
open scoped Real Topology

noncomputable def frequency (a : ℝ) : ℂ := (2 * Real.pi * a : ℝ) * Complex.I

theorem phase_eq (a y : ℝ) : phase a y = Complex.exp (frequency a * (y:ℂ)) := by
  unfold phase frequency
  push_cast
  ring_nf

theorem phase_deriv (a : ℝ) : HasDerivAt (phase a) (frequency a) 0 := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (frequency a * z)) (frequency a) 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul (frequency a)).cexp)
  convert h.comp_ofReal using 1
  · ext y; exact phase_eq a y

noncomputable def center (F : ℝ → ℂ) := -(deriv F 0 / F 0).im / Real.pi

theorem parameters (G F : ℝ → ℂ) (r : ℕ) (a : ℝ) (ε : ℂ)
    (model : ∀ y, G y = (y:ℂ)^r * F y) (smooth : DifferentiableAt ℝ F 0) (unit : F 0 ≠ 0)
    (reflected : ∀ y, G (-y) = ε * phase a y * G y) :
    ε = (-1:ℂ)^r ∧ a = center F := by
  have away (y : ℝ) (hy : y ≠ 0) :
      (-1:ℂ)^r * F (-y) = ε * phase a y * F y := by
    apply mul_left_cancel₀ (pow_ne_zero r (by exact_mod_cast hy : (y:ℂ) ≠ 0))
    have h := reflected y
    rw [model,model,Complex.ofReal_neg,←neg_one_mul (y:ℂ),mul_pow] at h
    linear_combination h
  have fneg : HasDerivAt (fun y : ℝ => F (-y)) (-deriv F 0) 0 := by
    have h : HasDerivAt F (deriv F 0) (-(0:ℝ)) := by simpa using smooth.hasDerivAt
    simpa [Function.comp_def] using (h.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ)))
  have left := fneg.const_mul ((-1:ℂ)^r)
  have right := ((phase_deriv a).const_mul ε).mul smooth.hasDerivAt
  have eq : (fun y : ℝ => (-1:ℂ)^r * F (-y)) =ᶠ[𝓝 0] (fun y => ε * phase a y * F y) :=
    (left.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE right.continuousAt).mp
      (by filter_upwards [self_mem_nhdsWithin] with y hy; exact away y hy)
  have p0 : phase a 0 = 1 := by simp [phase_eq]
  have sign : ε = (-1:ℂ)^r := by
    have v := eq.eq_of_nhds
    simp only [neg_zero,p0,mul_one] at v
    exact (mul_right_cancel₀ unit v).symm
  refine ⟨sign,?_⟩
  have slope := left.unique (right.congr_of_eventuallyEq eq)
  rw [p0,sign] at slope
  have nz : (-1:ℂ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
  have ident : frequency a * F 0 = -2 * deriv F 0 := by
    apply mul_left_cancel₀ nz
    linear_combination -slope
  have logd : deriv F 0 / F 0 = -(frequency a)/2 := by
    field_simp [unit]
    linear_combination ident
  unfold center
  rw [logd]
  simp [frequency,Complex.div_ofNat_im]
  field_simp [Real.pi_ne_zero]

#print axioms parameters
end BSDPhase
