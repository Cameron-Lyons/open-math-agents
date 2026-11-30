import BlockMoments
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Normalization and exact cone angle for the A361190 embedded increment. -/
namespace A361190Block
noncomputable section

def whiten (x y : ℝ) : ℂ := ⟨(x+y)/2, x/Real.sqrt 2⟩

theorem invert (z : ℂ) : whiten (Real.sqrt 2 * z.im) (2*z.re - Real.sqrt 2 * z.im) = z := by
  apply Complex.ext
  · change (_+_)/2=z.re; ring
  · change _/Real.sqrt 2=z.im
    field_simp

private theorem variance (a b : ℝ) :
    HasSum (fun q : ℕ × ℕ => mass q * (a*((q.1:ℝ)-1)+b*(2-(q.2:ℝ)))^2)
      (2*a^2-4*a*b+6*b^2) := by
  obtain ⟨_,_,xx,yy,xy⟩ := covariance
  convert! (((xx.mul_left (a^2)).add (xy.mul_left (2*a*b))).add (yy.mul_left (b^2))) using 1
  · funext q; ring
  · ring

def transformed (q : ℕ × ℕ) := whiten ((q.1:ℝ)-1) (2-(q.2:ℝ))

theorem centered (a b : ℝ) : HasSum
    (fun q => mass q * (a*(transformed q).re+b*(transformed q).im)) 0 := by
  obtain ⟨x,y,_⟩ := covariance
  convert! (x.mul_left (a/2+b/Real.sqrt 2)).add (y.mul_left (a/2)) using 1
  · funext q; dsimp [transformed,whiten]; ring
  · ring

/-- The variance in any real direction is exactly its squared Euclidean length. -/
theorem isotropic (a b : ℝ) : HasSum
    (fun q => mass q * (a*(transformed q).re+b*(transformed q).im)^2) (a^2+b^2) := by
  convert! variance (a/2+b/Real.sqrt 2) (a/2) using 1
  · funext q; dsimp [transformed,whiten]; ring
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    nlinarith [show (Real.sqrt 2)^2 * b^2 = 2*b^2 by rw [h],
      show (Real.sqrt 2)^2 * a^2 = 2*a^2 by rw [h]]

/-- The whitened open quadrant is the open wedge of angle atan(sqrt(2)). -/
theorem cone (x y : ℝ) : (0<x ∧ 0<y) ↔
    0<(whiten x y).re ∧ 0<(whiten x y).arg ∧
      (whiten x y).arg < Real.arctan (Real.sqrt 2) := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  let z := whiten x y
  change _ ↔ 0<z.re ∧ 0<z.arg ∧ z.arg<_
  by_cases pos : 0<z.re
  · have e := Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl pos))
        (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl pos))
    rw [Complex.tan_arg] at e
    rw [←e, Real.arctan_pos, Real.arctan_lt_arctan_iff, lt_div_iff₀ pos, div_lt_iff₀ pos]
    simp only [zero_mul, pos, true_and]
    change _ ↔ 0 < x/Real.sqrt 2 ∧ x/Real.sqrt 2 < Real.sqrt 2*((x+y)/2)
    rw [lt_div_iff₀ hr, div_lt_iff₀ hr, zero_mul]
    have v : Real.sqrt 2*((x+y)/2)*Real.sqrt 2 = x+y := by
      linear_combination ((x+y)/2)*hr2
    rw [v]; constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by linarith⟩
  · have neq : ¬ (0<x ∧ 0<y) := by
      rintro ⟨hx,hy⟩; apply pos; change 0<(x+y)/2; positivity
    simp [pos,neq]

#print axioms isotropic
#print axioms cone
end
end A361190Block
