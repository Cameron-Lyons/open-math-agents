import OddJets
import ForcedScale

/-! The nonzero central factor determines a canonical linear phase. Its odd
central Taylor coefficients test the remaining global symmetry. -/
namespace BSDPhase
open BSDFourierScale9
open scoped Real

noncomputable def imagSlope (F : ℂ → ℂ) : ℝ := (deriv F 0 / F 0).im
noncomputable def centered (F : ℂ → ℂ) (z : ℂ) :=
  Complex.exp (-((imagSlope F : ℂ)*Complex.I) * z) * F z

theorem centered_reflection (G : ℝ → ℂ) (r : ℕ) (F : ℂ → ℂ)
    (entire : ∀ z, AnalyticAt ℂ F z) (model : ∀ y : ℝ, G y = (y:ℂ)^r * F y)
    (jets : ∀ k : ℕ, Odd k → iteratedDeriv k (centered F) 0 = 0) :
    ∀ y, G (-y) = (-1:ℂ)^r * phase (-(imagSlope F)/Real.pi) y * G y := by
  let w : ℂ := (imagSlope F : ℂ)*Complex.I
  have entireJ (z : ℂ) : AnalyticAt ℂ (centered F) z := by
    unfold centered; exact AnalyticAt.mul (by fun_prop) (entire z)
  have evenJ := even_of_odd_jets entireJ jets
  have recover (z : ℂ) : F z = Complex.exp (w*z) * centered F z := by
    unfold centered
    change F z = Complex.exp (w*z)*(Complex.exp (-w*z)*F z)
    rw [←mul_assoc,←Complex.exp_add]; simp
  have scale : frequency (-(imagSlope F)/Real.pi) = -2*w := by
    unfold frequency w; push_cast; field_simp [Real.pi_ne_zero]
  intro y
  have factor_y : F (-(y:ℂ)) = phase (-(imagSlope F)/Real.pi) y * F y := by
    rw [recover (-(y:ℂ)),evenJ,phase_eq,scale]
    conv_rhs => rw [recover (y:ℂ)]
    rw [←mul_assoc,←Complex.exp_add]
    congr 2
    ring
  rw [model,model,Complex.ofReal_neg,factor_y,←neg_one_mul (y:ℂ),mul_pow]
  ring

#print axioms centered_reflection
end BSDPhase
