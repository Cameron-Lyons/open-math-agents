import Mathlib

/-!
# A Gaussian divided by a linear factor on the positive half-line

Source: https://mathoverflow.net/questions/440673

We work with real parameters and ordinary convergent integrals. Write the
quadratic coefficient as s² with s > 0 and the linear coefficient as -2sν.
Completing the square gives a closed form in the standard incomplete plasma
dispersion function Z(ν,w) of S. D. Baalrud, Phys. Plasmas 20, 012118 (2013),
equation (1), https://doi.org/10.1063/1.4789387. Here w < ν so the defining
integral has no pole or boundary-value prescription. A constant denominator
gives erfc. Without the quadratic term one obtains E₁ or an elementary
exponential integral.

The source also asks to sum the termwise Hermite expansion. With a,b,c > 0
and d = -t < 0, collect xⁿ in exp(-cx²)/(a+bx) before doing the Laplace
integral. Multiplying the Taylor coefficients of exp(-cx²) and the geometric
series for 1/(a+bx) gives coeff n below. The Laplace moment of xⁿ is n!/tⁿ⁺¹.
These integrated terms fail even the necessary term test. This explains why
the proposed interchange cannot give an ordinarily convergent series.
-/

namespace OMA.S_mo_440673

open Real Set MeasureTheory
open scoped BigOperators

noncomputable section

def integral (a b c d : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), exp (-c * x^2 + d*x) / (a+b*x)

def plasma (ν w : ℝ) : ℝ :=
  (∫ u in Ioi ν, exp (-u^2) / (u-w)) / sqrt π

def erfc (ν : ℝ) : ℝ :=
  2 / sqrt π * ∫ u in Ioi ν, exp (-u^2)

def E₁ (z : ℝ) : ℝ :=
  ∫ u in Ioi z, exp (-u) / u

def coeff (a b c : ℝ) (n : ℕ) : ℝ :=
  (-b/a)^n / a * ∑ j ∈ Finset.range (n/2+1),
    (-c*(a/b)^2)^j / (j.factorial : ℝ)

def laplaceTerm (a b c t : ℝ) (n : ℕ) : ℝ :=
  coeff a b c n * (n.factorial : ℝ) / t^(n+1)

theorem main :
    (∀ a b c d : ℝ, a ≠ 0 → 0 ≤ b/a → 0 < c →
      IntegrableOn (fun x : ℝ => exp (-c*x^2+d*x) / (a+b*x)) (Ioi 0)) ∧
    (∀ a b s ν : ℝ, 0 < s → 0 < a/b →
      integral a b (s^2) (-2*s*ν) =
        sqrt π * exp (ν^2) / b * plasma ν (ν - a*s/b)) ∧
    (∀ a s ν : ℝ, a ≠ 0 → 0 < s →
      integral a 0 (s^2) (-2*s*ν) =
        sqrt π * exp (ν^2) / (2*a*s) * erfc ν) ∧
    (∀ a b t : ℝ, 0 < t → 0 < a/b →
      integral a b 0 (-t) = exp (t*a/b) / b * E₁ (t*a/b)) ∧
    (∀ a t : ℝ, a ≠ 0 → 0 < t → integral a 0 0 (-t) = 1/(a*t)) ∧
    (∀ a b c t : ℝ, 0 < a → 0 < b → 0 < c → 0 < t →
      ¬ Filter.Tendsto (laplaceTerm a b c t) Filter.atTop (nhds 0)) := by
  sorry

end
end OMA.S_mo_440673
