import Mathlib

/-!
# Classification of convex uniform 5-polytopes

Source: https://en.wikipedia.org/wiki/Uniform_5-polytope
Candidate classification: P. Graham, https://hexagonmath.org/2611.00845v1, §1.
Credit: @Cameron-Lyons

We state the classification up to Euclidean congruence after scaling the common
edge length to one. The source lists reflection constructions, prisms and
polygon–polyhedron products. Graham makes the proposed exhaustive families
explicit. Exhaustiveness is part of the question here.
-/

namespace OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

open scoped RealInnerProductSpace
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def dimension {d : ℕ} (P : Set (Space d)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

/-- The face where a linear functional attains its maximum on the polytope. -/
def supportFace {d : ℕ} (P : Set (Space d)) (u : Space d) : Set (Space d) :=
  {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- Recursive uniformity at unit edge length. In dimension two the recursion
requires an equilateral, vertex-transitive convex polygon, equivalently a
regular polygon. For a finite polytope all facets are exposed. -/
def unitUniform {d : ℕ} : ℕ → Set (Space d) → Prop
  | 0, P => ∃ x, P = {x}
  | 1, P => ∃ x y, dist x y = 1 ∧ P = segment ℝ x y
  | k + 2, P =>
    (∃ vertices : Finset (Space d), vertices.Nonempty ∧ P = convexHull ℝ (vertices : Set _)) ∧
    dimension P = k + 2 ∧
    (∀ x ∈ P.extremePoints ℝ, ∀ y ∈ P.extremePoints ℝ,
      ∃ g : Space d ≃ᵃⁱ[ℝ] Space d, g '' P = P ∧ g x = y) ∧
    (∀ u, (supportFace P u).Nonempty → dimension (supportFace P u) = k + 1 →
      unitUniform (k + 1) (supportFace P u))

/-- Congruence to an orthogonal product, expressed by the Euclidean product metric. -/
def productShape {a b : ℕ} (P : Set (Space 5)) (Q : Set (Space a)) (S : Set (Space b)) : Prop :=
  ∃ f : P ≃ Q × S, ∀ x y : P,
    dist x y ^ 2 = dist (f x).1 (f y).1 ^ 2 + dist (f x).2 (f y).2 ^ 2

inductive Diagram where
  | A | B | D
  deriving DecidableEq

/-- Inner products of unit simple roots in the rank-five diagrams. The
D fork is at node 2, and B has its edge labeled 4 between nodes 3 and 4. -/
def gram (T : Diagram) (i j : Fin 5) : ℝ :=
  let a := min i.val j.val
  let b := max i.val j.val
  if i = j then 1
  else if T = .D then
    if (a + 1 = b ∧ b ≤ 3) ∨ (a = 2 ∧ b = 4) then -(1/2) else 0
  else if a + 1 = b then
    if T = .B ∧ b = 4 then -Real.sqrt 2 / 2 else -(1/2)
  else 0

/-- The orbit hull of a unit-edge Wythoff seed, allowing every nonempty
ring pattern. Roots may be in any orthogonal orientation. -/
def wythoff (P : Set (Space 5)) : Prop :=
  ∃ (T : Diagram) (roots : Fin 5 → Space 5) (rings : Finset (Fin 5)) (seed : Space 5),
    rings.Nonempty ∧ (∀ i j, ⟪roots i, roots j⟫ = gram T i j) ∧
    (∀ i, ⟪roots i, seed⟫ = if i ∈ rings then (1/2 : ℝ) else 0) ∧
    let step := fun (x y : Space 5) => ∃ i, y = x - (2 * ⟪roots i, x⟫) • roots i
    Nonempty (P ≃ᵢ (convexHull ℝ {x | Relation.ReflTransGen step seed x} : Set (Space 5)))

/-- Each unit convex uniform 5-polytope, and only such a polytope, is
congruent to a listed construction. Families can overlap. -/
theorem main : ∀ P : Set (Space 5), unitUniform 5 P ↔
    wythoff P ∨
    (∃ (base : Set (Space 4)) (interval : Set (Space 1)),
      unitUniform 4 base ∧ unitUniform 1 interval ∧ productShape P base interval) ∨
    (∃ (polygon : Set (Space 2)) (solid : Set (Space 3)),
      unitUniform 2 polygon ∧ unitUniform 3 solid ∧ productShape P polygon solid) := by
  sorry

end

end OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes
