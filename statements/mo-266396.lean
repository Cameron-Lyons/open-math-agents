import Mathlib

/-!
# A bounded counterexample to the proposed subgaussian min-max comparison

Source: https://mathoverflow.net/questions/266396

In Gordon's Theorem A (“On Milman's inequality and random subspaces which
escape through a mesh in ℝⁿ,” Lecture Notes in Mathematics 1317, 1988), the
increment hypotheses compare variances within each row and between rows.
Here all linear forms in a bounded random pair and a standard Gaussian pair
have identical first and second moments. In particular the two arrays built
from them have identical covariance and increment variances.

Take independent U uniform on {-1,1} and V taking each of 2 and -2 with
probability 1/8 and zero otherwise. On two rows and two columns use entries
±rU ±V, with the sign of U chosen by the column. For r=1, the subgaussian
expected min-max is 1/2 and its Gaussian comparator is zero. As r decreases
to 1 from above the same example has positive Gaussian expected min-max
tending to zero, while the subgaussian parameters remain uniformly bounded.
-/

namespace OMA.S_mo_266396

open MeasureTheory ProbabilityTheory

abbrev Sample := Fin 2 × Fin 8

noncomputable def discreteLaw : Measure Sample := (PMF.uniformOfFintype Sample).toMeasure

noncomputable def normal : Measure ℝ := gaussianReal 0 1

noncomputable def gaussianLaw : Measure (ℝ × ℝ) := normal.prod normal

def coordinates (w : Sample) : ℝ × ℝ :=
  (if w.1 = 0 then 1 else -1, if w.2 = 0 then 2 else if w.2 = 1 then -2 else 0)

def linear (a b : ℝ) (z : ℝ × ℝ) : ℝ := a * z.1 + b * z.2

def entry (r : ℝ) (i j : Bool) (z : ℝ × ℝ) : ℝ :=
  (if j then -(r * z.1) else r * z.1) + (if i then -z.2 else z.2)

def minmax (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  min (max (entry r false false z) (entry r false true z))
    (max (entry r true false z) (entry r true true z))

theorem main :
    (∀ a b : ℝ,
      (∫ w, linear a b (coordinates w) ∂discreteLaw) = 0 ∧
      (∫ z, linear a b z ∂gaussianLaw) = 0 ∧
      (∫ w, (linear a b (coordinates w))^2 ∂discreteLaw) = a^2 + b^2 ∧
      (∫ z, (linear a b z)^2 ∂gaussianLaw) = a^2 + b^2) ∧
    (∀ r : ℝ, 1 ≤ r → r ≤ 2 →
      (∀ i j : Bool, HasSubgaussianMGF (fun w => entry r i j (coordinates w)) 16 discreteLaw) ∧
      (∫ w, minmax r (coordinates w) ∂discreteLaw) = r - 1/2 ∧
      (∫ z, minmax r z ∂gaussianLaw) = (r - 1) * ∫ x : ℝ, |x| ∂normal) := by
  sorry

end OMA.S_mo_266396
