import Normalized

/-! The arithmetic profile has real values, giving Hermitian symmetry of its
Fourier transform even with the totalized integral and series. -/
namespace BSDPhase
open Filter MeasureTheory BSDFourierScale9
open scoped ComplexConjugate FourierTransform RealInnerProductSpace

theorem hermitian {f : ℝ → ℂ} (realval : ∀ t, conj (f t) = f t) (y : ℝ) :
    𝓕 f (-y) = conj (𝓕 f y) := by
  rw [Real.fourier_eq',Real.fourier_eq',←integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul,inner_neg_right,map_mul,realval,←Complex.exp_conj,
    Complex.conj_I,Complex.conj_ofReal]
  congr 2
  push_cast
  ring

theorem real_theta (a : ℕ → ℤ) (W : ℝ → ℝ) (x : ℝ) :
    conj (∑' n : ℕ, (a n : ℂ) * (W (n*x) : ℂ)) =
    ∑' n : ℕ, (a n : ℂ) * (W (n*x) : ℂ) := by
  rw [Complex.conj_tsum]; simp

theorem hermitian_profile (a : ℕ → ℤ) (W : ℝ → ℝ) (y : ℝ) :
    let U := fun x : ℝ => ∑' n : ℕ, (a n : ℂ) * (W (n*x) : ℂ)
    𝓕 (profile U 1) (-y) = conj (𝓕 (profile U 1) y) := by
  intro U
  apply hermitian
  intro t
  simp only [profile,map_mul,Complex.conj_ofReal,U,real_theta]

#print axioms hermitian_profile
end BSDPhase
