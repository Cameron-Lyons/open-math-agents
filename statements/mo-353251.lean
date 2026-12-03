import Mathlib

/-!
# An integral representation for the Le Roy function

MathOverflow 353251 asks for an integral representation of the series with
coefficients `1 / (n!)^α` for arbitrary real `α > 1`. The function is known
as the Le Roy function. Gerhold, “Asymptotics for a variant of the
Mittag-Leffler function” (2012), studies this series. A real-axis formula
follows by interpolating the coefficients with the gamma function and
applying summation by parts. It works for every complex argument.
-/

namespace OMA.S_mo_353251

open MeasureTheory Set
noncomputable section

/-- Smooth primitive on the positive real axis whose increments supply the weights. -/
def primitive (α t : ℝ) : ℝ := -((Real.Gamma (t + 2)) ^ (-α))

/-- Closed form of the geometric progression through exponent `⌊t⌋` for `t ≥ 0`. -/
def geometricKernel (z : ℂ) (t : ℝ) : ℂ :=
  if z = 1 then (⌊t⌋₊ + 1 : ℕ) else (z ^ (⌊t⌋₊ + 1) - 1) / (z - 1)

def integrand (α : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  geometricKernel z t * Complex.ofReal (deriv (primitive α) t)

/-- For every real exponent above one, the defining series converges to an
absolutely convergent single integral involving the gamma function. -/
theorem main : ∀ (α : ℝ), 1 < α → ∀ z : ℂ,
    IntegrableOn (integrand α z) (Ici 0) ∧
    HasSum (fun n : ℕ => z ^ n / ((n.factorial : ℝ) ^ α : ℝ))
      (1 + z * ∫ t in Ici 0, integrand α z t) := by
  sorry

end

end OMA.S_mo_353251
