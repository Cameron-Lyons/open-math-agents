import Mathlib

/-!
# Two-coloring randomly selected triples of balls

Source: lchen, https://mathoverflow.net/questions/375795/triangle-coloring-in-random-graph
Credit: @Cameron-Lyons

Each person selects a uniform three-element set independently. Color the union of the men's
selections black and the remaining balls white. For every fixed set of men's selections the
failure probability is at most `3 w * choose (3a) 2 / choose n 2`, where `a` and `w` are the
two group sizes. Thus this algorithm succeeds with high probability without reselection
whenever `w * a² / n²` tends to zero. This is a sufficient bound for this algorithm.
-/

namespace OMA.S_mo_375795

open Finset

/-- The possible uniform draws of three distinct balls. -/
def triples (n : ℕ) := (univ : Finset (Fin n)).powersetCard 3

def black {n a : ℕ} (men : Fin a → Finset (Fin n)) := univ.biUnion men

/-- All equally likely profiles of `w` women's choices. Each valid profile has the same weight. -/
def profiles (n w : ℕ) := Fintype.piFinset (fun _ : Fin w ↦ triples n)

/-- A color class `B` succeeds when every man gets at least two black balls and every woman
gets at least two white balls. -/
def wins {n a w : ℕ} (B : Finset (Fin n)) (M : Fin a → Finset (Fin n))
    (W : Fin w → Finset (Fin n)) : Prop :=
  (∀ i, 2 ≤ (M i ∩ B).card) ∧ ∀ j, 2 ≤ (W j \ B).card

open scoped Classical in
/-- Probability of success, conditional on the men's selections. -/
noncomputable def success {n a : ℕ} (w : ℕ) (M : Fin a → Finset (Fin n)) : ℝ :=
  (((profiles n w).filter (wins (black M) M)).card : ℝ) / (profiles n w).card

open Filter in
theorem main :
    (∀ (n a w : ℕ) (_ : 3 ≤ n) (M : Fin a → Finset (Fin n)), (∀ i, M i ∈ triples n) →
      1 - 3 * (w : ℝ) * (3 * a).choose 2 / n.choose 2 ≤ success w M) ∧
    ∀ (n a w : ℕ → ℕ) (M : (k : ℕ) → Fin (a k) → Finset (Fin (n k))),
      (∀ k i, M k i ∈ triples (n k)) → Tendsto n atTop atTop →
      Tendsto (fun k ↦ (w k : ℝ) * (a k : ℝ)^2 / (n k : ℝ)^2) atTop (nhds 0) →
      Tendsto (fun k ↦ success (w k) (M k)) atTop (nhds 1) := by
  sorry

end OMA.S_mo_375795
