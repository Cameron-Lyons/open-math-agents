import Mathlib

/-!
# Removing the lower-order term in a local Sobolev inequality

Source: https://mathoverflow.net/questions/185363

Both proposed estimates fail with Y = X. We give the complete Dirichlet
space data for the one-point probability space. Every L² function is a
single real number (no nonempty set is null). The full-domain zero form
is bilinear, symmetric, positive and strongly local. Its form norm is the
ordinary complete real norm. All functions belong to the continuous
compactly supported core, so the form is regular. Its energy measure is
zero. The intrinsic metric, the stated ball assumptions and the two failures
are expressed below. The doubling ratio is one, so any upper dimension N > 2
is allowed. The same constant-function obstruction applies to the usual
squared Poincaré assumption and to the first-power oscillation printed in
the question.

Compare K.-T. Sturm, Analysis on local Dirichlet spaces II, assumption (B)
and the scale-invariant Sobolev estimate (Osaka J. Math. 32 (1995)).
-/

namespace OMA.S_mo_185363
open MeasureTheory Set Metric

abbrev Pt := Unit
noncomputable section

def μ : Measure Pt := Measure.dirac ()
def field (u : ℝ) : Pt → ℝ := fun _ => u
def form (_u _v : ℝ) : ℝ := 0
def gamma (_u _v : ℝ) : Pt → ℝ := fun _ => 0

/-- The form on the full L² domain, identified with ℝ by evaluation.
It vanishes on every pair, in particular on the pairs in the strong locality
condition. Every normal contraction decreases its quadratic energy. -/
def formProperties : Prop :=
  (∀ a u v w : ℝ, form (a*u+v) w = a * form u w + form v w) ∧
  (∀ u v : ℝ, form u v = form v u) ∧ (∀ u : ℝ, 0 ≤ form u u) ∧
  (∀ (φ : ℝ → ℝ) (u : ℝ), φ 0 = 0 → LipschitzWith 1 φ → form (φ u) (φ u) ≤ form u u) ∧
  (∀ u v : ℝ, form u v = 0)

def intrinsic (x y : Pt) : ℝ :=
  sSup {d : ℝ | ∃ u : ℝ, (∀ z : Pt, gamma u u z ≤ 1) ∧ d = |field u x - field u y|}

def estimate (N C : ℝ) (Y : Set Pt) (u : ℝ) : Prop :=
  (∫ x in Y, |field u x| ^ (2*N/(N-2)) ∂μ) ^ ((N-2)/N) ≤
    C * (Metric.diam Y)^2 / (μ.real Y)^(2/N) * ∫ x in Y, gamma u u x ∂μ

/-- The intrinsic metric model, its hypotheses, and counterexamples for both
the compact-support test and the positive truncation test. -/
theorem main :
    formProperties ∧
    (∀ f : Pt → ℝ, ∃ u : ℝ, field u = f ∧ Continuous f ∧ HasCompactSupport f ∧ MemLp f 2 μ) ∧
    (∀ u v : ℝ, form u v = ∫ x, gamma u v x ∂μ) ∧
    (∀ u : ℝ, Real.sqrt (u^2 + form u u) = ‖u‖) ∧
    (∀ x y : Pt, intrinsic x y = dist x y) ∧
    (∀ (x : Pt) (r : ℝ), 0 < r →
      IsCompact (closedBall x r) ∧ μ (ball x (2*r)) = μ (ball x r) ∧
      ∀ u : ℝ,
        (∫ y in ball x r, |field u y -
          (∫ z in ball x r, field u z ∂μ) / μ.real (ball x r)| ∂μ) ≤
          r^2 * ∫ y in ball x (2*r), gamma u u y ∂μ) ∧
    (∀ N : ℝ, 2 < N → ∀ C : ℝ,
      (∃ u : ℝ, HasCompactSupport (field u) ∧ ¬ estimate N C univ u) ∧
      ∀ k : ℝ, ∃ u : ℝ, ¬ estimate N C univ (max (u-k) 0)) := by
  sorry

end
end OMA.S_mo_185363
