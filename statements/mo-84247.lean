import Mathlib

/-!
# The half-step relative zeta regularization of power sums

Source: https://mathoverflow.net/questions/84247

The question obtains a value by evaluating a Faulhaber polynomial at
`-1/2` and asks for a different motivation for that value. Consider two
positive lattices of the same density, the integers and the half-integers.
Subtract the Dirichlet series of the latter from that of the former.
The common pole cancels, giving an entire relative zeta function. Its
values at every nonpositive integer recover the proposed regularization.
At the harmonic exponent its value is `-2 log 2`.

This uses the classical Hurwitz zeta multiplication relation
(NIST DLMF 25.11.15, https://dlmf.nist.gov/25.11.E15). The prescription
compares the lattice with its translated copy. It does not assert
ordinary convergence of a series of positive powers.
-/

namespace OMA.S_mo_84247

open Complex HurwitzZeta

noncomputable def relative (s : ℂ) : ℂ :=
  riemannZeta s - hurwitzZeta ((1/2 : ℝ) : UnitAddCircle) s

theorem main :
    (∀ s : ℂ, 1 < s.re → HasSum
      (fun n : ℕ => 1 / (n+1 : ℂ)^s - 1 / (n+1/2 : ℂ)^s) (relative s)) ∧
    Differentiable ℂ relative ∧
    (∀ s : ℂ, s ≠ 1 → relative s = (2 - (2 : ℂ)^s) * riemannZeta s) ∧
    (∀ k : ℕ, relative (-(k : ℂ)) = (2 - ((2 : ℂ)^k)⁻¹) * riemannZeta (-(k : ℂ))) ∧
    relative 1 = -2 * Complex.log 2 := by
  sorry

end OMA.S_mo_84247
