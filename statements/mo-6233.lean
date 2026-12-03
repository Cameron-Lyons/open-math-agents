import Mathlib

/-!
# Order statistics for the absolute coordinates of a uniform unit vector

Source: https://mathoverflow.net/questions/6233

Dimension is written as `d + 1`. Taking absolute values folds the uniform
surface measure onto the positive orthant. We express its integral in
hyperspherical coordinates. The parametrization (cos θ, sin θ · w)
has a unit meridian tangent orthogonal to the tangents from w, each of
which is scaled by sin θ. Thus the surface element in dimension d+2 is
sin(θ)^d dθ times the surface element for w in dimension d+1. Reflection
symmetry gives the orthant angle range [0, π/2]. See Appendix A of
T.-Y. Chen et al., “A Sphere-Packing Analysis of Incremental Redundancy with Feedback,” for the
hyperspherical Jacobian (https://www.seas.ucla.edu/csl/files/publications/tychen_ICC_2011_final.pdf).

The event defining the CDF is that strictly fewer than i coordinates exceed x.
The answer is a finite recursion of one-dimensional quadratures. It takes just
a radius, a threshold and a rank as state. The base is the one-dimensional
sphere, whose absolute coordinate is 1. There is also an explicit expression
for both ranks in the plane.
-/

namespace OMA.S_mo_6233

noncomputable section

abbrev Vec (d : ℕ) := Fin (d + 1) → ℝ

def angleIntegral (d : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ θ in 0..Real.pi / 2, Real.sin θ ^ d * f θ) /
    (∫ θ in 0..Real.pi / 2, Real.sin θ ^ d)

def surfaceMean : (d : ℕ) → (Vec d → ℝ) → ℝ
  | 0, f => f (fun _ => 1)
  | d + 1, f => angleIntegral d fun θ =>
      surfaceMean d fun w => f (Fin.cons (Real.cos θ) fun j => Real.sin θ * w j)

def rankCDF (d i : ℕ) (x : ℝ) : ℝ :=
  surfaceMean d fun v => if (∑ j, if x < v j then 1 else 0 : ℕ) < i then 1 else 0

def quadrature : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, i, r, x => if (if x < r then 1 else 0 : ℕ) < i then 1 else 0
  | d + 1, i, r, x => angleIntegral d fun θ =>
      quadrature d (i - (if x < r * Real.cos θ then 1 else 0)) (r * Real.sin θ) x

theorem main :
    (∀ (d i : ℕ) (x : ℝ), rankCDF d i x = quadrature d i 1 x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      rankCDF 1 1 x = max 0 (Real.arcsin x - Real.arccos x) / (Real.pi / 2) ∧
      rankCDF 1 2 x = 1 - max 0 (Real.arccos x - Real.arcsin x) / (Real.pi / 2)) := by
  sorry

end

end OMA.S_mo_6233
