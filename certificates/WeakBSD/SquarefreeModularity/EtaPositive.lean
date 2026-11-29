import BSDOddSquarefreeGammaZero

/-! Central nonvanishing for the level-32 eta form of y²=x³−x. -/

namespace EtaCentral
open UpperHalfPlane hiding I
open Complex TunnellEtaValue
open scoped Real

private theorem real_product (r : ℝ) (d : ℕ) :
    ((∏' k : ℕ, (1-(r^d)^(k+1)) : ℝ) : ℂ) =
      ∏' k : ℕ, (1-((r:ℂ)^d)^(k+1)) := by
  simpa only [Complex.ofRealHom_eq_coe,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
    using (Complex.isometry_ofReal.isClosedEmbedding.map_tprod
      (g:=Complex.ofRealHom) (fun k : ℕ => 1-(r^d)^(k+1)))

/-- On the positive imaginary axis the base eta cusp form takes strictly
positive real values. Its nonvanishing upgrades the squared real products
to a strict inequality without estimates for their infinite products. -/
theorem positive_axis {t : ℝ} (ht : 0<t) :
    ∃ x : ℝ, 0 < x ∧ etaValue (ofComplex (I*t)) = (x:ℂ) := by
  let z := ofComplex (I*t)
  let r := Real.exp (-2*Real.pi*t)
  have hz : (z:ℂ) = I*t := by
    exact congrArg (fun w : ℍ => (w:ℂ)) (ofComplex_apply_of_im_pos (z:=I*(t:ℂ)) (by simpa using ht))
  have hq : Function.Periodic.qParam 1 z = (r:ℂ) := by
    rw [Function.Periodic.qParam,hz,Complex.ofReal_one,div_one]
    dsimp [r]
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination 2*(Real.pi:ℂ)*t*Complex.I_sq
  let a := ∏' k : ℕ, (1-(r^4)^(k+1))
  let b := ∏' k : ℕ, (1-(r^8)^(k+1))
  have he : etaValue z = ((r*a^2*b^2:ℝ):ℂ) := by
    rw [etaValue_eq,hq]
    simp only [diskValue,Complex.ofReal_mul,Complex.ofReal_pow,a,b,real_product]
  have hn : r*a^2*b^2 ≠ 0 := by
    intro h
    apply etaValue_ne z
    rw [he,h,Complex.ofReal_zero]
  refine ⟨_,lt_of_le_of_ne ?_ hn.symm,he⟩
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg a)) (sq_nonneg b)

#print axioms positive_axis
end EtaCentral
