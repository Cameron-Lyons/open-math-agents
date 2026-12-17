import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.Span.Basic

/-!
# A sign obstruction for a sum of vectors

Index the positive-mass signatures by i. In the notation of the proof,
take x i = p i • (2 • λ - s i), repeating λ at all three corners of a
type. If no corner mass is missing then the family sums to zero. The
angle functional at stage n would eventually be positive on each x i,
which is impossible even when the stages depend on i.
-/

open Filter Topology

namespace CornerMass

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero functional must take a negative value on some member of a
spanning summable family with sum zero. -/
theorem negative {x : ι → E} (hs : HasSum x 0)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ i, f (x i) < 0 := by
  by_contra hout
  have hn : ∀ i, 0 ≤ f (x i) := fun i => le_of_not_gt fun bad => hout ⟨i,bad⟩
  have hsum := f.hasSum hs
  have hz : ∀ i, f (x i) = 0 := by
    intro i
    by_contra hne
    have hpos := hsum.summable.tsum_pos hn i (lt_of_le_of_ne (hn i) (Ne.symm hne))
    rw [hsum.tsum_eq, map_zero] at hpos
    exact (lt_irrefl _ hpos)
  have heq : f.toLinearMap = (0 : E →ₗ[ℝ] ℝ) := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨i,rfl⟩
    exact hz i
  apply hf
  exact ContinuousLinearMap.ext fun y => DFunLike.congr_fun heq y

variable [FiniteDimensional ℝ E]

/-- A compactness argument preserves one strict sign even though the
index set need neither be finite nor have bounded support. -/
theorem spanning [Nonempty ι] {x : ι → E} (hs : HasSum x 0)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (g : ℕ → (E →L[ℝ] ℝ))
    (hp : ∀ i, ∀ᶠ n in atTop, 0 < g n (x i)) : False := by
  classical
  let U : ι → Set (E →L[ℝ] ℝ) := fun i => {f | f (x i) < 0}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ (x i)).continuous) continuous_const
  have cov : Metric.sphere (0 : E →L[ℝ] ℝ) 1 ⊆ ⋃ i, U i := by
    intro f hf
    have ne : f ≠ 0 := by
      intro h
      simpa [h] using mem_sphere_zero_iff_norm.mp hf
    obtain ⟨i,hi⟩ := negative hs hspan f ne
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨t,ht⟩ := (isCompact_sphere _ _).elim_finite_subcover U ho cov
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he : ∀ᶠ n in atTop, ∀ j ∈ t, 0 < g n (x j) :=
    (eventually_all_finset t).mpr (fun j _ => hp j)
  obtain ⟨n,hn,hpos⟩ := (he.and (hp i)).exists
  have ne : g n ≠ 0 := fun h => by simp [h] at hpos
  have hunit : ‖g n‖⁻¹ • g n ∈ Metric.sphere (0 : E →L[ℝ] ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  obtain ⟨j,hj,hbad⟩ := Set.mem_iUnion₂.mp (ht hunit)
  change (‖g n‖⁻¹ • g n) (x j) < 0 at hbad
  rw [smul_apply, smul_eq_mul] at hbad
  exact (not_lt_of_ge (mul_pos (inv_pos.mpr (norm_pos_iff.mpr ne)) (hn j hj)).le) hbad

theorem obstruction [Nonempty ι] {x : ι → E} (hs : HasSum x 0)
    (g : ℕ → (E →L[ℝ] ℝ))
    (hp : ∀ i, ∀ᶠ n in atTop, 0 < g n (x i)) : False := by
  let P := Submodule.span ℝ (Set.range x)
  have mx : ∀ i, x i ∈ P := fun i => Submodule.subset_span ⟨i,rfl⟩
  let y : ι → P := fun i => ⟨x i, mx i⟩
  have hy : HasSum y 0 := by
    apply tendsto_subtype_rng.mpr
    simpa only [HasSum, Submodule.coe_sum, Submodule.coe_zero, y] using hs
  have hyspan : Submodule.span ℝ (Set.range y) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff P mx).mpr rfl
  exact spanning hy hyspan (fun n => (g n).comp P.subtypeL) hp

end CornerMass

#print axioms CornerMass.negative
#print axioms CornerMass.spanning
#print axioms CornerMass.obstruction
