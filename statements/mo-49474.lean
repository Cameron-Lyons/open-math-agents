import Mathlib

/-!
# Fourier fractional sums depend on the approximating sequence

Source: https://mathoverflow.net/questions/49474

The proposed operator sends c exp(w z) to c (exp(w z)-1)/(exp(w)-1)
when exp(w) ≠ 1. Our approximants have only the frequencies h, 2h and
optionally 2πi+h, with h=2πi/(n+3), hence a common positive real period.
They converge locally uniformly on the complex plane to the same entire
aperiodic function. The resulting normalized sums have different locally
uniform limits. The second frequency approaching 2πi contributes a
nonconstant one-periodic difference. This refutes independence even with
compact-uniform convergence of the inputs and of both output sequences.

For alternative axioms see Müller and Schleicher, "Fractional sums and
Euler-like identities", https://arxiv.org/abs/math/0502109.
-/

namespace OMA.S_mo_49474

open Complex Filter

noncomputable section

def τ : ℂ := 2 * Real.pi * I
def h (n : ℕ) : ℂ := τ / ((n+3 : ℕ) : ℂ)
def wave (w z : ℂ) : ℂ := exp (w*z)
def term (w z : ℂ) : ℂ := (wave w z-1)/(exp w-1)

def input (n : ℕ) (b : Bool) (z : ℂ) : ℂ :=
  let u := h n
  ((exp (2*u)-1)*wave (2*u) z - 2*(exp u-1)*wave u z)/u^2 +
    if b then (exp (τ+u)-1)*wave (τ+u) z else 0

def fractional (n : ℕ) (b : Bool) (z : ℂ) : ℂ :=
  let u := h n
  ((exp (2*u)-1)*term (2*u) z - 2*(exp u-1)*term u z)/u^2 +
    if b then (exp (τ+u)-1)*term (τ+u) z else 0

def limitSum (b : Bool) (z : ℂ) : ℂ :=
  z^2 + if b then exp (τ*z)-1 else 0

theorem main :
    (∀ n : ℕ, exp (h n) ≠ 1 ∧ exp (2*h n) ≠ 1 ∧ exp (τ+h n) ≠ 1) ∧
    (∀ (n : ℕ) (b : Bool), Differentiable ℂ (input n b) ∧
      Function.Periodic (input n b) ((n+3:ℕ):ℂ) ∧
      ∀ z, fractional n b (z+1) - fractional n b z = input n b z) ∧
    (∀ b : Bool, TendstoLocallyUniformly (fun n => input n b)
      (fun z => 2*z+1) atTop ∧
      TendstoLocallyUniformly (fun n => fractional n b) (limitSum b) atTop) ∧
    (∀ P : ℂ, Function.Periodic (fun z : ℂ => 2*z+1) P → P=0) ∧
    limitSum false (1/2) ≠ limitSum true (1/2) := by
  sorry

end
end OMA.S_mo_49474
