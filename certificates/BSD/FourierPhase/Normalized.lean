-- @theopavlove, desk notes #637321 and #637343.
import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
import Mathlib.Tactic

/-! Normalize the positive Fourier scale to a phase of the unit-scale profile. -/

namespace BSDFourierScale9
open MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace

noncomputable def profile (u : ℝ → ℂ) (c t : ℝ) : ℂ :=
  (Real.exp t : ℂ) * u (c * Real.exp t)

noncomputable def phase (a y : ℝ) : ℂ := Complex.exp ((↑(2 * π * a * y) : ℂ) * Complex.I)

lemma profile_shift (u : ℝ → ℂ) {c : ℝ} (hc : 0 < c) :
    profile u c = (c : ℂ)⁻¹ • (profile u 1 ∘ (fun t : ℝ => t + Real.log c)) := by
  ext t
  simp only [profile, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Real.exp_add, Real.exp_log hc,
    one_mul, Complex.ofReal_mul]
  rw [mul_comm (Real.exp t) c]
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne']

lemma fourier_shift (f : ℝ → ℂ) (a y : ℝ) :
    𝓕 (f ∘ (fun t : ℝ => t + a)) y = phase a y * 𝓕 f y := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) f a) y
  have hv (v : ℝ) : (innerₗ ℝ) v y = v * y := Real.inner_apply v y
  simpa only [phase, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hv, Real.inner_apply,
    mul_assoc, Real.fourier_eq, VectorFourier.fourierIntegral] using h

lemma fourier_scaled (u : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    𝓕 (profile u c) y = (c : ℂ)⁻¹ * (phase (Real.log c) y * 𝓕 (profile u 1) y) := by
  rw [profile_shift u hc]
  have h : 𝓕 ((c : ℂ)⁻¹ • (profile u 1 ∘ (fun t : ℝ => t + Real.log c))) =
      (c : ℂ)⁻¹ • 𝓕 (profile u 1 ∘ (fun t : ℝ => t + Real.log c)) :=
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  rw [h, Pi.smul_apply, smul_eq_mul, fourier_shift]

lemma phase_mul (a y : ℝ) : phase a (-y) * phase (2 * a) y = phase a y := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma reflect_phase (u : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (ε : ℂ) :
    (∀ y : ℝ, 𝓕 (profile u c) (-y) = ε * 𝓕 (profile u c) y) ↔
    (∀ y : ℝ, 𝓕 (profile u 1) (-y) = ε * phase (2 * Real.log c) y * 𝓕 (profile u 1) y) := by
  constructor
  · intro h y
    have hh := h y
    rw [fourier_scaled u hc, fourier_scaled u hc] at hh
    apply mul_left_cancel₀ (a := (c : ℂ)⁻¹ * phase (Real.log c) (-y))
      (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')) (Complex.exp_ne_zero _))
    calc
      _ = ε * ((c : ℂ)⁻¹ * (phase (Real.log c) y * 𝓕 (profile u 1) y)) := by
        simpa only [mul_assoc] using hh
      _ = _ := by rw [← phase_mul (Real.log c) y]; ring
  · intro h y
    rw [fourier_scaled u hc, fourier_scaled u hc, h y, ← phase_mul (Real.log c) y]
    ring

lemma transform_zero {f : ℝ → ℂ} (hf : ¬ Integrable f) (y : ℝ) : 𝓕 f y = 0 := by
  rw [Real.fourier_eq]
  exact integral_undef (fun h => hf ((Real.fourierIntegral_convergent_iff y).mp h))

lemma exists_phase_iff (u : ℝ → ℂ) :
    (∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ y : ℝ, 𝓕 (profile u c) (-y) = ε * 𝓕 (profile u c) y) ↔
    (Integrable (profile u 1) →
      ∃ (a : ℝ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ ∀ y : ℝ,
        𝓕 (profile u 1) (-y) = ε * phase a y * 𝓕 (profile u 1) y) := by
  constructor
  · rintro ⟨c, hc, ε, hε, h⟩ _
    exact ⟨_, ε, hε, (reflect_phase u hc ε).mp h⟩
  · intro h
    by_cases hi : Integrable (profile u 1)
    · obtain ⟨a, ε, hε, h⟩ := h hi
      refine ⟨Real.exp (a / 2), Real.exp_pos _, ε, hε, (reflect_phase u (Real.exp_pos _) ε).mpr ?_⟩
      simpa [Real.log_exp, show 2 * (a / 2) = a by ring] using h
    · exact ⟨1, zero_lt_one, 1, Or.inl rfl, fun y => by simp [transform_zero hi]⟩

def Normalized : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    let G := 𝓕 (profile U 1)
    Integrable (profile U 1) →
      ∃ (a : ℝ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ ∀ y : ℝ, G (-y) = ε * phase a y * G y

theorem iff_normalized : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H2 ↔ Normalized := by
  simp only [Normalized, OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H2,
    ← exists_phase_iff]
  have hp (u : ℝ → ℂ) (c : ℝ) : profile u c = (fun t => (Real.exp t : ℂ) * u (c * Real.exp t)) := rfl
  constructor <;> intro h K _ _ _ E _ <;> obtain ⟨c, hc, ε, hε, h⟩ := h K E <;>
    refine ⟨c, hc, ε, hε, ?_⟩ <;> simpa only [hp, mul_assoc, mul_left_comm, mul_comm] using h

end BSDFourierScale9
#print axioms BSDFourierScale9.iff_normalized
