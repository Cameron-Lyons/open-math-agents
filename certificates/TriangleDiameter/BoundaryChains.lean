import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing from the diameter theorem to the convex sphere question

The definitions E3, IsTriangleSet, IsFacet and the proposition Question
reproduce the corresponding statement by @max-otc in
open-math-agents, statements/mo-376462.lean, with a new namespace
and a definition for the proposition to be refuted.

The hypothesis ChainBound is supplied by the written proof. Start and end
on triangular facets, join to a vertex on each of them, and follow a graph
path between these vertices. Repeat the endpoint to pad shorter paths.
This file proves the implication from that geometric bound to ¬ Question.
-/

namespace BoundaryChains

open Set Metric
open scoped Topology

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

def IsTriangleSet (F : Set E3) : Prop :=
  ∃ a b c : E3, AffineIndependent ℝ ![a, b, c] ∧ F = convexHull ℝ {a, b, c}

def IsFacet (P F : Set E3) : Prop :=
  IsExposed ℝ P F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 2

def Question : Prop :=
    ∃ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ S : Finset E3,
        (interior (convexHull ℝ (S : Set E3))).Nonempty ∧
        (∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F → IsTriangleSet F) ∧
        Metric.hausdorffDist (frontier (convexHull ℝ (S : Set E3)))
          (Metric.sphere (0 : E3) 1) ≤ ε ∧
        ∃ T : Finset (Set E3), T.card ≤ k ∧
          ∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F →
            ∃ G ∈ T, ∃ f : E3 ≃ᵢ E3, f '' F = G

def Chains (n : ℕ) (K : Set E3) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ g : ℕ → E3, g 0 = x ∧ g n = y ∧
    ∀ i < n, g i ∈ K ∧ g (i+1) ∈ K ∧ (1/2:ℝ) • (g i + g (i+1)) ∈ K

def ChainBound : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ S : Finset E3,
    (interior (convexHull ℝ (S : Set E3))).Nonempty →
    (∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F → IsTriangleSet F) →
    (∃ T : Finset (Set E3), T.card ≤ k ∧
      ∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F →
        ∃ G ∈ T, ∃ f : E3 ≃ᵢ E3, f '' F = G) →
    Chains n (frontier (convexHull ℝ (S : Set E3)))

/-- Use r² as the thickness of the shell. -/
theorem chord {x y : E3} {r : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hx : ‖x‖ ≤ 1+r^2) (hy : ‖y‖ ≤ 1+r^2)
    (hm : 1-r^2 ≤ ‖(1/2:ℝ) • (x+y)‖) : dist x y ≤ 4*r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hm
  have hn : 0 ≤ 2*(1-r^2) := by nlinarith
  have hp : 2*(1-r^2) ≤ ‖x+y‖ := by linarith only [hm]
  have s := pow_le_pow_left₀ hn hp 2
  have ux := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have uy := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [dist_eq_norm]
  nlinarith only [s,ux,uy,parallelogram_law_with_norm ℝ x y,hr,norm_nonneg (x-y)]

theorem chain_dist {n : ℕ} {K : Set E3} (hc : Chains n K)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (hs : ∀ x ∈ K, 1-r^2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1+r^2)
    {x y : E3} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ n*(4*r) := by
  obtain ⟨g,h0,h1,hg⟩ := hc x hx y hy
  have step : ∀ {i : ℕ}, i < n → dist (g i) (g (i+1)) ≤ 4*r := by
    intro i hi
    obtain ⟨p,q,t⟩ := hg i hi
    exact chord hr hu (hs _ p).2 (hs _ q).2 (hs _ t).1
  simpa [h0,h1] using dist_le_range_sum_of_dist_le (f:=g) (d:=fun _ => 4*r) n step

theorem obstruction {n : ℕ} {K : Set E3} (hc : Chains n K)
    (hne : K.Nonempty) (hb : Bornology.IsBounded K)
    {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/8) (hs : n*(4*r) ≤ 1) :
    ¬ hausdorffDist K (sphere 0 1) < r^2 := by
  intro h
  obtain ⟨u,hu₀⟩ := exists_norm_eq E3 (by norm_num : (0:ℝ) ≤ 1)
  have up : u ∈ sphere (0:E3) 1 := mem_sphere_zero_iff_norm.mpr hu₀
  have un : -u ∈ sphere (0:E3) 1 := mem_sphere_zero_iff_norm.mpr (by rwa [norm_neg])
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded hne ⟨u,up⟩ hb isBounded_sphere
  obtain ⟨x,hx,dx⟩ := exists_dist_lt_of_hausdorffDist_lt' up h fin
  obtain ⟨y,hy,dy⟩ := exists_dist_lt_of_hausdorffDist_lt' un h fin
  have shell : ∀ z ∈ K, 1-r^2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1+r^2 := by
    intro z hz
    obtain ⟨w,hw,dw⟩ := exists_dist_lt_of_hausdorffDist_lt hz h fin
    rw [dist_eq_norm] at dw
    have e := abs_lt.mp ((abs_norm_sub_norm_le z w).trans_lt dw)
    rw [mem_sphere_zero_iff_norm.mp hw] at e
    constructor <;> linarith
  have far : dist u (-u) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hu₀]
    norm_num
  have b := (dist_triangle u x (-u)).trans
    (add_le_add le_rfl (dist_triangle x y (-u)))
  rw [far, dist_comm u x] at b
  have short := (chain_dist hc hr (by linarith) shell hx hy).trans hs
  nlinarith [mul_le_mul_of_nonneg_left hu hr.le]

theorem negative_answer (claim : ChainBound) : ¬ Question := by
  rintro ⟨k,hk⟩
  obtain ⟨n,steps⟩ := claim k
  let r : ℝ := 1 / (8 * (n+1 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1/8 := by
    unfold r
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hs : n*(4*r) ≤ 1 := by
    unfold r
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨S,hi,hf,hd,ht⟩ := hk (r^2/2) (by positivity)
  have hcompact := S.finite_toSet.isCompact_convexHull ℝ
  have hfront : (frontier (convexHull ℝ (S : Set E3))).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hi.mono interior_subset,hcompact.ne_univ⟩
  have hb := hcompact.isBounded.subset hcompact.isClosed.frontier_subset
  exact obstruction (steps S hi hf ht) hfront hb hr hu hs (hd.trans_lt (half_lt_self (sq_pos_of_pos hr)))

end BoundaryChains

#print axioms BoundaryChains.chord
#print axioms BoundaryChains.chain_dist
#print axioms BoundaryChains.obstruction
#print axioms BoundaryChains.negative_answer
