import OMAReductions.R_mo_261700_R1
import Mathlib

/-!
# Proof of `mo-261700.R1.H1`

We construct an explicit sequence of Jordan regions `(S k, γ k)` in `Plane = EuclideanSpace ℝ (Fin 2)`
approximating two tangent unit disks joined by a vanishing rectangular bridge:
1. For `θ k = 1 / (k + 4)`, `a k = 1 - cos (θ k)`, `h k = sin (θ k)`, define the continuous even
   profile `f k x = if |x| ≤ a k then h k else √(1 - (|x| - 1)²)` and the compact subgraph region
   `S k = {p | |p 0| ≤ 2 ∧ |p 1| ≤ f k (p 0)}`.
2. We show `D_L ∪ D_R ⊆ S k ⊆ D_L ∪ D_R ∪ R k`, prove `interior (S k) = {p | |p 0| < 2 ∧ |p 1| < f k (p 0)}`,
   `S k = closure (interior (S k))`, and `frontier (S k) = {p | |p 0| ≤ 2 ∧ |p 1| = f k (p 0)}`.
3. We parametrize `frontier (S k)` by a 4-piece 1-periodic continuous injective loop `γ k` (two
   horizontal bridge segments and two circular arcs of angle `2π - 2 θ k`), bound `perimeter (γ k)`
   above by `4π - 4 θ k + 4 a k` via a telescoping cumulative arc-length majorant `Φ` and below by
   `4π - 4 θ k` via uniform circular-arc chords, giving `perimeter (γ k) → 4π`.
4. Using `EuclideanSpace.volume_closedBall` and rectangular volume, `(volume (S k)).toReal → 2π`.
5. For invisible pairs, convexity of `D_L` and `D_R` gives the upper bound
   `vol²(invisiblePairs (S k)) ≤ vol(S k)² - 2π² → 2π²`, while crossing the vertical axis `x = 0`
   above height `h k` gives the lower bound `2π² - 2 vol²(B k) → 2π²` by `tendsto_measure_iInter_atTop`
   and `Measure.addHaar_submodule` on 1D lines.
-/

namespace OMA.Proof_mo_261700_R1_H1

open Set MeasureTheory Filter Topology Finset OMA.S_mo_261700
open scoped ENNReal NNReal BigOperators

noncomputable section

/- ### Basic geometry on `Plane = EuclideanSpace ℝ (Fin 2)` -/

private def mkP (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private lemma mkP_zero (x y : ℝ) : mkP x y 0 = x := rfl
private lemma mkP_one (x y : ℝ) : mkP x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

private lemma continuous_mkP : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => mkP p.1 p.2) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun p : ℝ × ℝ => ![p.1, p.2]) := rfl
  rw [h]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma continuous_coord0 : Continuous (fun p : Plane => p 0) :=
  (continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma continuous_coord1 : Continuous (fun p : Plane => p 1) :=
  (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma mem_closedBall_iff_sq (c p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← dist_sq_eq]
  constructor
  · intro h; exact pow_le_pow_left₀ dist_nonneg h 2
  · intro h; nlinarith [dist_nonneg (x := p) (y := c)]

private lemma dist_mkP_le (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkP x₁ y₁) (mkP x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, mkP]

private lemma dist_unit_circle_le (α β : ℝ) :
    dist (mkP (1 - Real.cos α) (Real.sin α)) (mkP (1 - Real.cos β) (Real.sin β)) ≤ |α - β| := by
  rw [dist_mkP_le]
  have htrig : (1 - Real.cos α - (1 - Real.cos β)) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      4 * Real.sin ((α - β) / 2) ^ 2 := by
    have hcos : Real.cos β - Real.cos α = 2 * Real.sin ((α + β) / 2) * Real.sin ((α - β) / 2) := by
      have := Real.cos_sub_cos β α
      have h1 : (β + α) / 2 = (α + β) / 2 := by ring
      have h2 : (β - α) / 2 = -((α - β) / 2) := by ring
      rw [h1, h2, Real.sin_neg] at this; linarith
    have hsin : Real.sin α - Real.sin β = 2 * Real.sin ((α - β) / 2) * Real.cos ((α + β) / 2) := by
      simpa using Real.sin_sub_sin α β
    have h1 : 1 - Real.cos α - (1 - Real.cos β) = Real.cos β - Real.cos α := by ring
    rw [h1, hcos, hsin]
    have hpy := Real.sin_sq_add_cos_sq ((α + β) / 2)
    linear_combination 4 * Real.sin ((α - β) / 2) ^ 2 * hpy
  rw [htrig]
  have hsq : Real.sqrt (4 * Real.sin ((α - β) / 2) ^ 2) = 2 * |Real.sin ((α - β) / 2)| := by
    rw [show 4 * Real.sin ((α - β) / 2) ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 by
      rw [mul_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  rw [hsq]
  have hsin_le := Real.abs_sin_le_abs (x := (α - β) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
  linarith

private lemma dist_unit_circle_eq {α β : ℝ} (h0 : 0 ≤ β - α) (h1 : β - α ≤ 2 * Real.pi) :
    dist (mkP (1 - Real.cos α) (Real.sin α)) (mkP (1 - Real.cos β) (Real.sin β)) =
      2 * Real.sin ((β - α) / 2) := by
  rw [dist_mkP_le]
  have htrig : (1 - Real.cos α - (1 - Real.cos β)) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      (2 * Real.sin ((β - α) / 2)) ^ 2 := by
    have hcos : Real.cos β - Real.cos α = -2 * Real.sin ((α + β) / 2) * Real.sin ((β - α) / 2) := by
      have := Real.cos_sub_cos β α
      have h1 : (β + α) / 2 = (α + β) / 2 := by ring
      rw [h1] at this; linarith
    have hsin : Real.sin α - Real.sin β = -2 * Real.sin ((β - α) / 2) * Real.cos ((α + β) / 2) := by
      have := Real.sin_sub_sin β α
      have h1 : (β + α) / 2 = (α + β) / 2 := by ring
      rw [h1] at this; linarith
    have h1 : 1 - Real.cos α - (1 - Real.cos β) = Real.cos β - Real.cos α := by ring
    rw [h1, hcos, hsin]
    have hpy := Real.sin_sq_add_cos_sq ((α + β) / 2)
    linear_combination 4 * Real.sin ((β - α) / 2) ^ 2 * hpy
  rw [htrig, Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))]

private lemma dist_unit_circle_neg_le (α β : ℝ) :
    dist (mkP (-(1 - Real.cos α)) (-Real.sin α)) (mkP (-(1 - Real.cos β)) (-Real.sin β)) ≤ |α - β| := by
  have h : dist (mkP (-(1 - Real.cos α)) (-Real.sin α)) (mkP (-(1 - Real.cos β)) (-Real.sin β)) =
      dist (mkP (1 - Real.cos α) (Real.sin α)) (mkP (1 - Real.cos β) (Real.sin β)) := by
    rw [dist_mkP_le, dist_mkP_le]; congr 1; ring
  rw [h]; exact dist_unit_circle_le α β

private lemma dist_unit_circle_neg_eq {α β : ℝ} (h0 : 0 ≤ β - α) (h1 : β - α ≤ 2 * Real.pi) :
    dist (mkP (-(1 - Real.cos α)) (-Real.sin α)) (mkP (-(1 - Real.cos β)) (-Real.sin β)) =
      2 * Real.sin ((β - α) / 2) := by
  have h : dist (mkP (-(1 - Real.cos α)) (-Real.sin α)) (mkP (-(1 - Real.cos β)) (-Real.sin β)) =
      dist (mkP (1 - Real.cos α) (Real.sin α)) (mkP (1 - Real.cos β) (Real.sin β)) := by
    rw [dist_mkP_le, dist_mkP_le]; congr 1; ring
  rw [h]; exact dist_unit_circle_eq h0 h1

/- ### Sequence of two-disk bridged regions `S k` -/

private def θ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4)
private def a (k : ℕ) : ℝ := 1 - Real.cos (θ k)
private def h (k : ℕ) : ℝ := Real.sin (θ k)

private lemma θ_pos (k : ℕ) : 0 < θ k := by unfold θ; positivity

private lemma θ_le_quarter (k : ℕ) : θ k ≤ 1 / 4 := by
  unfold θ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma θ_lt_pi_div_two (k : ℕ) : θ k < Real.pi / 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith [θ_le_quarter k]

private lemma θ_lt_pi (k : ℕ) : θ k < Real.pi := by
  linarith [θ_lt_pi_div_two k, Real.pi_pos]

private lemma a_pos (k : ℕ) : 0 < a k := by
  unfold a
  have hlt : Real.cos (θ k) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨(θ_pos k).le, (θ_lt_pi k).le⟩ (θ_pos k)
  linarith

private lemma a_lt_one (k : ℕ) : a k < 1 := by
  unfold a
  have hc : 0 < Real.cos (θ k) := Real.cos_pos_of_mem_Ioo ⟨by linarith [θ_pos k, Real.pi_pos], θ_lt_pi_div_two k⟩
  linarith

private lemma h_pos (k : ℕ) : 0 < h k :=
  Real.sin_pos_of_pos_of_lt_pi (θ_pos k) (θ_lt_pi k)

private lemma a_h_circle (k : ℕ) : (a k - 1) ^ 2 + (h k) ^ 2 = 1 := by
  unfold a h
  have h1 : (1 - Real.cos (θ k) - 1) ^ 2 = Real.cos (θ k) ^ 2 := by ring
  rw [h1, Real.cos_sq_add_sin_sq]

private lemma tendsto_θ : Tendsto θ atTop (𝓝 0) := by
  unfold θ
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop h1

private lemma tendsto_a : Tendsto a atTop (𝓝 0) := by
  unfold a
  have hcos : Tendsto (fun k => Real.cos (θ k)) atTop (𝓝 (Real.cos 0)) :=
    (Real.continuous_cos.continuousAt.tendsto).comp tendsto_θ
  simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcos

private lemma tendsto_h : Tendsto h atTop (𝓝 0) := by
  unfold h
  have hsin : Tendsto (fun k => Real.sin (θ k)) atTop (𝓝 (Real.sin 0)) :=
    (Real.continuous_sin.continuousAt.tendsto).comp tendsto_θ
  simpa using hsin

private def profile (k : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ a k then h k else Real.sqrt (1 - (|x| - 1) ^ 2)

private lemma profile_at_a (k : ℕ) : Real.sqrt (1 - (a k - 1) ^ 2) = h k := by
  have h1 : 1 - (a k - 1) ^ 2 = (h k) ^ 2 := by linarith [a_h_circle k]
  rw [h1, Real.sqrt_sq (h_pos k).le]

private lemma continuous_profile (k : ℕ) : Continuous (profile k) := by
  have h1 : Continuous (fun x : ℝ => h k) := continuous_const
  have h2 : Continuous (fun x : ℝ => Real.sqrt (1 - (|x| - 1) ^ 2)) := by fun_prop
  have heq : profile k = fun x => if x ∈ {u : ℝ | |u| ≤ a k} then h k else Real.sqrt (1 - (|x| - 1) ^ 2) := rfl
  rw [heq]
  refine Continuous.if ?_ h1 h2
  intro x hx
  have hfr : |x| = a k := by
    have hcl : IsClosed {u : ℝ | |u| ≤ a k} := isClosed_le continuous_abs continuous_const
    have hle : |x| ≤ a k := hcl.frontier_subset hx
    by_contra hne
    have hlt : |x| < a k := lt_of_le_of_ne hle hne
    have hopen : IsOpen {u : ℝ | |u| < a k} := isOpen_lt continuous_abs continuous_const
    have hsub : {u : ℝ | |u| < a k} ⊆ {u : ℝ | |u| ≤ a k} := fun u (hu : |u| < a k) => hu.le
    have hint : x ∈ interior {u : ℝ | |u| ≤ a k} :=
      interior_maximal hsub hopen hlt
    exact hx.2 hint
  rw [hfr, profile_at_a k]

private lemma profile_nonneg (k : ℕ) (x : ℝ) : 0 ≤ profile k x := by
  unfold profile; split_ifs
  · exact (h_pos k).le
  · exact Real.sqrt_nonneg _

private lemma profile_pos (k : ℕ) {x : ℝ} (hx : |x| < 2) : 0 < profile k x := by
  unfold profile; split_ifs with hle
  · exact h_pos k
  · apply Real.sqrt_pos.mpr
    have h1 : a k < |x| := lt_of_not_ge hle
    have h2 : 0 < |x| := (a_pos k).trans h1
    nlinarith

private lemma profile_at_two (k : ℕ) {x : ℝ} (hx : |x| = 2) : profile k x = 0 := by
  unfold profile
  rw [hx, if_neg (by linarith [a_lt_one k])]
  norm_num

private def DL : Set Plane := Metric.closedBall (mkP (-1) 0) 1
private def DR : Set Plane := Metric.closedBall (mkP 1 0) 1
private def Rect (k : ℕ) : Set Plane := {p : Plane | |p 0| ≤ a k ∧ |p 1| ≤ h k}
private def Reg (k : ℕ) : Set Plane := {p : Plane | |p 0| ≤ 2 ∧ |p 1| ≤ profile k (p 0)}

private lemma DL_subset_Reg (k : ℕ) : DL ⊆ Reg k := by
  intro p hp
  rw [DL, mem_closedBall_iff_sq _ _ zero_le_one] at hp
  simp only [mkP_zero, mkP_one, sub_neg_eq_add, sub_zero, one_pow] at hp
  have hx1 : -2 ≤ p 0 ∧ p 0 ≤ 0 := by
    have : (p 0 + 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
    constructor <;> nlinarith
  have habs : |p 0| = -p 0 := abs_of_nonpos hx1.2
  refine ⟨by rw [habs]; linarith, ?_⟩
  unfold profile
  split_ifs with hle
  · have hcos : Real.cos (θ k) ≤ 1 - |p 0| := by unfold a at hle; linarith
    have hcos_nn : 0 ≤ Real.cos (θ k) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [θ_pos k, Real.pi_pos], θ_lt_pi_div_two k⟩).le
    have hsq1 : Real.cos (θ k) ^ 2 ≤ (p 0 + 1) ^ 2 := by
      have heq : p 0 + 1 = 1 - |p 0| := by linarith
      rw [heq]; nlinarith
    have hsq2 : p 1 ^ 2 ≤ h k ^ 2 := by
      unfold h
      have := Real.cos_sq_add_sin_sq (θ k)
      linarith
    rw [← sq_abs (p 1)] at hsq2
    nlinarith [abs_nonneg (p 1), (h_pos k).le]
  · have hsq : p 1 ^ 2 ≤ 1 - (|p 0| - 1) ^ 2 := by
      have heq : (|p 0| - 1) ^ 2 = (p 0 + 1) ^ 2 := by rw [habs]; ring
      rw [heq]; linarith
    rw [← Real.sqrt_sq (abs_nonneg (p 1)), sq_abs]
    exact Real.sqrt_le_sqrt hsq

private lemma DR_subset_Reg (k : ℕ) : DR ⊆ Reg k := by
  intro p hp
  rw [DR, mem_closedBall_iff_sq _ _ zero_le_one] at hp
  simp only [mkP_zero, mkP_one, sub_zero, one_pow] at hp
  have hx1 : 0 ≤ p 0 ∧ p 0 ≤ 2 := by
    have : (p 0 - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
    constructor <;> nlinarith
  have habs : |p 0| = p 0 := abs_of_nonneg hx1.1
  refine ⟨by rw [habs]; linarith, ?_⟩
  unfold profile
  split_ifs with hle
  · have hcos : Real.cos (θ k) ≤ 1 - |p 0| := by unfold a at hle; linarith
    have hcos_nn : 0 ≤ Real.cos (θ k) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [θ_pos k, Real.pi_pos], θ_lt_pi_div_two k⟩).le
    have hsq1 : Real.cos (θ k) ^ 2 ≤ (p 0 - 1) ^ 2 := by
      have heq : (p 0 - 1) ^ 2 = (1 - |p 0|) ^ 2 := by rw [habs]; ring
      rw [heq]; nlinarith
    have hsq2 : p 1 ^ 2 ≤ h k ^ 2 := by
      unfold h
      have := Real.cos_sq_add_sin_sq (θ k)
      linarith
    rw [← sq_abs (p 1)] at hsq2
    nlinarith [abs_nonneg (p 1), (h_pos k).le]
  · have hsq : p 1 ^ 2 ≤ 1 - (|p 0| - 1) ^ 2 := by rw [habs]; linarith
    rw [← Real.sqrt_sq (abs_nonneg (p 1)), sq_abs]
    exact Real.sqrt_le_sqrt hsq

private lemma Reg_subset_union (k : ℕ) : Reg k ⊆ DL ∪ DR ∪ Rect k := by
  intro p ⟨hx, hy⟩
  by_cases hle : |p 0| ≤ a k
  · right
    refine ⟨hle, ?_⟩
    simpa [profile, hle] using hy
  · left
    have hsq0 : 0 ≤ 1 - (|p 0| - 1) ^ 2 := by
      have h1 : 0 ≤ |p 0| := abs_nonneg (p 0)
      nlinarith
    have hy' : |p 1| ≤ Real.sqrt (1 - (|p 0| - 1) ^ 2) := by
      simpa [profile, hle] using hy
    have hsq : p 1 ^ 2 ≤ 1 - (|p 0| - 1) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (p 1)) hy' 2
      rwa [sq_abs, Real.sq_sqrt hsq0] at this
    by_cases hp0 : 0 ≤ p 0
    · right
      rw [DR, mem_closedBall_iff_sq _ _ zero_le_one]
      simp only [mkP_zero, mkP_one, sub_zero, one_pow]
      rw [abs_of_nonneg hp0] at hsq; linarith
    · left
      rw [DL, mem_closedBall_iff_sq _ _ zero_le_one]
      simp only [mkP_zero, mkP_one, sub_neg_eq_add, sub_zero, one_pow]
      rw [abs_of_neg (lt_of_not_ge hp0)] at hsq
      have : (-p 0 - 1) ^ 2 = (p 0 + 1) ^ 2 := by ring
      linarith

/- ### Topology of `Reg k`: compactness, interior, closure, frontier -/

private lemma isClosed_Reg (k : ℕ) : IsClosed (Reg k) := by
  have h1 : IsClosed {p : Plane | |p 0| ≤ 2} :=
    isClosed_le (continuous_abs.comp continuous_coord0) continuous_const
  have h2 : IsClosed {p : Plane | |p 1| ≤ profile k (p 0)} :=
    isClosed_le (continuous_abs.comp continuous_coord1) ((continuous_profile k).comp continuous_coord0)
  exact h1.inter h2

private lemma isCompact_Reg (k : ℕ) : IsCompact (Reg k) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (mkP 0 0) 3) (isClosed_Reg k) ?_
  intro p ⟨hx, hy⟩
  rw [mem_closedBall_iff_sq _ _ (by norm_num)]
  simp only [mkP_zero, mkP_one, sub_zero]
  have hp_le : profile k (p 0) ≤ 1 := by
    unfold profile; split_ifs
    · exact Real.sin_le_one _
    · exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (|p 0| - 1)])
  have hy1 : |p 1| ≤ 1 := hy.trans hp_le
  rw [← sq_abs (p 0), ← sq_abs (p 1)]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]

private lemma interior_Reg (k : ℕ) :
    interior (Reg k) = {p : Plane | |p 0| < 2 ∧ |p 1| < profile k (p 0)} := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hp_mem : p ∈ Reg k := interior_subset hp
    constructor
    · by_contra hge
      have heq : |p 0| = 2 := le_antisymm hp_mem.1 (le_of_not_gt hge)
      rcases eq_or_eq_neg_of_abs_eq heq with h2 | hm2
      · let q := mkP (p 0 + r / 2) (p 1)
        have hq : q ∈ Metric.ball p r := by
          rw [Metric.mem_ball]
          have hsq : dist q p ^ 2 = (r / 2) ^ 2 := by
            rw [dist_sq_eq]; simp only [q, mkP_zero, mkP_one]; ring
          nlinarith [dist_nonneg (x := q) (y := p)]
        have hqR := interior_subset (hball hq)
        have : |q 0| ≤ 2 := hqR.1
        simp only [q, mkP_zero, h2] at this
        rw [abs_of_pos (by linarith)] at this; linarith
      · let q := mkP (p 0 - r / 2) (p 1)
        have hq : q ∈ Metric.ball p r := by
          rw [Metric.mem_ball]
          have hsq : dist q p ^ 2 = (r / 2) ^ 2 := by
            rw [dist_sq_eq]; simp only [q, mkP_zero, mkP_one]; ring
          nlinarith [dist_nonneg (x := q) (y := p)]
        have hqR := interior_subset (hball hq)
        have : |q 0| ≤ 2 := hqR.1
        simp only [q, mkP_zero, hm2] at this
        rw [abs_of_neg (by linarith)] at this; linarith
    · by_contra hge
      have heq : |p 1| = profile k (p 0) := le_antisymm hp_mem.2 (le_of_not_gt hge)
      let sgn : ℝ := if 0 ≤ p 1 then 1 else -1
      let q := mkP (p 0) (p 1 + sgn * (r / 2))
      have hq : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball]
        have hsgn : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> ring
        have hsq : dist q p ^ 2 = (r / 2) ^ 2 := by
          rw [dist_sq_eq]; simp only [q, mkP_zero, mkP_one]
          linear_combination (r / 2) ^ 2 * hsgn
        nlinarith [dist_nonneg (x := q) (y := p)]
      have hqR := interior_subset (hball hq)
      have hq2 : |q 1| ≤ profile k (p 0) := by simpa [q, mkP_zero] using hqR.2
      have hgt : profile k (p 0) < |q 1| := by
        dsimp only [q, mkP_one, sgn]
        split_ifs with h1
        · rw [abs_of_nonneg h1] at heq
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (lt_of_not_ge h1)] at heq
          rw [abs_of_neg (by linarith)]; linarith
      linarith
  · refine interior_maximal (fun p hp => ⟨hp.1.le, hp.2.le⟩) ?_
    have h1 : IsOpen {p : Plane | |p 0| < 2} :=
      isOpen_lt (continuous_abs.comp continuous_coord0) continuous_const
    have h2 : IsOpen {p : Plane | |p 1| < profile k (p 0)} :=
      isOpen_lt (continuous_abs.comp continuous_coord1) ((continuous_profile k).comp continuous_coord0)
    exact h1.inter h2

private lemma interior_Reg_nonempty (k : ℕ) : (interior (Reg k)).Nonempty := by
  refine ⟨mkP 0 0, ?_⟩
  rw [interior_Reg]
  refine ⟨by simp [mkP_zero], ?_⟩
  simp only [mkP_one, abs_zero, mkP_zero]
  exact profile_pos k (by simp)

private lemma Reg_eq_closure_interior (k : ℕ) : Reg k = closure (interior (Reg k)) := by
  apply Set.Subset.antisymm
  · intro p ⟨hx, hy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hx2 : |p 0| < 2
    · have hfp : 0 < profile k (p 0) := profile_pos k hx2
      let t : ℝ := min (1 / 2) (ε / (2 * (|p 1| + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨mkP (p 0) ((1 - t) * p 1), ?_, ?_⟩
      · rw [interior_Reg]
        refine ⟨hx2, ?_⟩
        simp only [mkP_one, mkP_zero, abs_mul, abs_of_pos (sub_pos.mpr ht_lt1)]
        calc (1 - t) * |p 1| ≤ (1 - t) * profile k (p 0) :=
              mul_le_mul_of_nonneg_left hy (sub_pos.mpr ht_lt1).le
          _ < 1 * profile k (p 0) := mul_lt_mul_of_pos_right (by linarith) hfp
          _ = profile k (p 0) := one_mul _
      · have hsq : dist p (mkP (p 0) ((1 - t) * p 1)) ^ 2 = (t * |p 1|) ^ 2 := by
          rw [dist_sq_eq]; simp only [mkP_zero, mkP_one]; rw [mul_pow, sq_abs]; ring
        have hd : dist p (mkP (p 0) ((1 - t) * p 1)) = t * |p 1| := by
          have := mul_nonneg ht_pos.le (abs_nonneg (p 1))
          nlinarith [dist_nonneg (x := p) (y := mkP (p 0) ((1 - t) * p 1))]
        rw [hd]
        have ht2 : t ≤ ε / (2 * (|p 1| + 1)) := min_le_right _ _
        calc t * |p 1| ≤ (ε / (2 * (|p 1| + 1))) * |p 1| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
          _ < (ε / (2 * (|p 1| + 1))) * (|p 1| + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : |p 1| + 1 ≠ 0)]
          _ < ε := by linarith
    · have heq : |p 0| = 2 := le_antisymm hx (le_of_not_gt hx2)
      have hy0 : p 1 = 0 := abs_eq_zero.mp (le_antisymm (by rwa [profile_at_two k heq] at hy) (abs_nonneg _))
      let δ : ℝ := min (1 / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_lt2 : δ < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      rcases eq_or_eq_neg_of_abs_eq heq with h2 | hm2
      · refine ⟨mkP (2 - δ) 0, ?_, ?_⟩
        · rw [interior_Reg]
          have hlt : |2 - δ| < 2 := by rw [abs_of_pos (by linarith)]; linarith
          exact ⟨by rw [mkP_zero]; exact hlt, by simp [mkP_zero, mkP_one, profile_pos k hlt]⟩
        · have hsq : dist p (mkP (2 - δ) 0) ^ 2 = δ ^ 2 := by
            rw [dist_sq_eq]; simp only [mkP_zero, mkP_one, h2, hy0]; ring
          have hd : dist p (mkP (2 - δ) 0) = δ := by nlinarith [dist_nonneg (x := p) (y := mkP (2 - δ) 0)]
          rw [hd]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · refine ⟨mkP (-2 + δ) 0, ?_, ?_⟩
        · rw [interior_Reg]
          have hlt : |-2 + δ| < 2 := by rw [abs_of_neg (by linarith)]; linarith
          exact ⟨by rw [mkP_zero]; exact hlt, by simp [mkP_zero, mkP_one, profile_pos k hlt]⟩
        · have hsq : dist p (mkP (-2 + δ) 0) ^ 2 = δ ^ 2 := by
            rw [dist_sq_eq]; simp only [mkP_zero, mkP_one, hm2, hy0]; ring
          have hd : dist p (mkP (-2 + δ) 0) = δ := by nlinarith [dist_nonneg (x := p) (y := mkP (-2 + δ) 0)]
          rw [hd]
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · exact closure_minimal interior_subset (isClosed_Reg k)

private lemma frontier_Reg (k : ℕ) :
    frontier (Reg k) = {p : Plane | |p 0| ≤ 2 ∧ |p 1| = profile k (p 0)} := by
  rw [frontier, (isClosed_Reg k).closure_eq, interior_Reg]
  ext p
  simp only [Set.mem_sdiff, mem_ofPred_eq, Reg]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnot⟩
    refine ⟨hx, ?_⟩
    by_cases hx2 : |p 0| < 2
    · exact le_antisymm hy (le_of_not_gt fun hlt => hnot ⟨hx2, hlt⟩)
    · have heq : |p 0| = 2 := le_antisymm hx (le_of_not_gt hx2)
      rw [profile_at_two k heq] at hy ⊢
      exact le_antisymm hy (abs_nonneg _)
  · rintro ⟨hx, hy⟩
    exact ⟨⟨hx, hy.le⟩, fun ⟨_, hlt⟩ => hlt.ne hy⟩

/- ### Boundary loop `γ k` and its Jordan properties -/

private def loop0 (k : ℕ) (t : ℝ) : Plane :=
  if t ≤ 1 / 4 then
    mkP (-a k + 8 * a k * t) (h k)
  else if t ≤ 1 / 2 then
    let α := θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)
    mkP (1 - Real.cos α) (Real.sin α)
  else if t ≤ 3 / 4 then
    mkP (a k - 8 * a k * (t - 1 / 2)) (-h k)
  else
    let α := θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)
    mkP (-(1 - Real.cos α)) (-Real.sin α)

private def loop (k : ℕ) (t : ℝ) : Plane := loop0 k (Int.fract t)

private lemma loop_periodic (k : ℕ) : Function.Periodic (loop k) 1 := by
  intro t; unfold loop; rw [Int.fract_add_one]

private lemma loop0_zero (k : ℕ) : loop0 k 0 = mkP (-a k) (h k) := by
  unfold loop0; rw [if_pos (by norm_num)]; apply plane_ext <;> simp

private lemma loop0_one (k : ℕ) : loop0 k 1 = mkP (-a k) (h k) := by
  unfold loop0
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  have hα : θ k + 4 * ((1 : ℝ) - 3 / 4) * (2 * Real.pi - 2 * θ k) = 2 * Real.pi - θ k := by ring
  dsimp only; rw [hα, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  apply plane_ext <;> simp [a, h]

private lemma continuous_loop0 (k : ℕ) : Continuous (loop0 k) := by
  have hc1 : Continuous (fun t : ℝ => mkP (-a k + 8 * a k * t) (h k)) :=
    continuous_mkP.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
  have hc2 : Continuous (fun t : ℝ =>
      let α := θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)
      mkP (1 - Real.cos α) (Real.sin α)) := by
    have hα : Continuous (fun t : ℝ => θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)) := by fun_prop
    exact continuous_mkP.comp ((continuous_const.sub (Real.continuous_cos.comp hα)).prodMk
      (Real.continuous_sin.comp hα))
  have hc3 : Continuous (fun t : ℝ => mkP (a k - 8 * a k * (t - 1 / 2)) (-h k)) :=
    continuous_mkP.comp ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).prodMk continuous_const)
  have hc4 : Continuous (fun t : ℝ =>
      let α := θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)
      mkP (-(1 - Real.cos α)) (-Real.sin α)) := by
    have hα : Continuous (fun t : ℝ => θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)) := by fun_prop
    exact continuous_mkP.comp (((continuous_const.sub (Real.continuous_cos.comp hα)).neg).prodMk
      ((Real.continuous_sin.comp hα).neg))
  have hfr_Iic : ∀ c : ℝ, frontier {t : ℝ | t ≤ c} = {c} := fun c => by
    change frontier (Iic c) = {c}; exact frontier_Iic
  have hc34 : Continuous (fun t : ℝ =>
      if t ≤ 3 / 4 then mkP (a k - 8 * a k * (t - 1 / 2)) (-h k)
      else let α := θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)
           mkP (-(1 - Real.cos α)) (-Real.sin α)) := by
    refine Continuous.if ?_ hc3 hc4
    intro t ht
    have ht' : t = 3 / 4 := by simpa [hfr_Iic] using ht
    subst ht'
    apply plane_ext <;> simp [a, h] <;> ring
  have hc234 : Continuous (fun t : ℝ =>
      if t ≤ 1 / 2 then
        let α := θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)
        mkP (1 - Real.cos α) (Real.sin α)
      else if t ≤ 3 / 4 then mkP (a k - 8 * a k * (t - 1 / 2)) (-h k)
      else let α := θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)
           mkP (-(1 - Real.cos α)) (-Real.sin α)) := by
    refine Continuous.if ?_ hc2 hc34
    intro t ht
    have ht' : t = 1 / 2 := by simpa [hfr_Iic] using ht
    subst ht'
    rw [if_pos (by norm_num)]
    have hα : θ k + 4 * ((1 / 2 : ℝ) - 1 / 4) * (2 * Real.pi - 2 * θ k) = 2 * Real.pi - θ k := by ring
    dsimp only; rw [hα, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    apply plane_ext <;> simp [a, h]
  refine Continuous.if ?_ hc1 hc234
  intro t ht
  have ht' : t = 1 / 4 := by simpa [hfr_Iic] using ht
  subst ht'
  rw [if_pos (by norm_num)]
  apply plane_ext <;> simp [a, h] <;> ring

private lemma continuous_loop (k : ℕ) : Continuous (loop k) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hint : ∃ n : ℤ, t = n
  · rcases hint with ⟨n, rfl⟩
    have hnhds : 𝓝 (n : ℝ) = nhdsWithin (n : ℝ) (Iic (n : ℝ)) ⊔ nhdsWithin (n : ℝ) (Ici (n : ℝ)) := by
      rw [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ]
    rw [ContinuousAt, loop, Int.fract_intCast, hnhds, tendsto_sup]
    constructor
    · have hev : loop k =ᶠ[nhdsWithin (n : ℝ) (Iic (n : ℝ))] fun u => loop0 k (u - ((n - 1 : ℤ) : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by push_cast; linarith : ((n - 1 : ℤ) : ℝ) < (n : ℝ)))] with u hu1 hu2
        have h1 : u ≤ (n : ℝ) := mem_Iic.mp hu1
        have h2 : ((n - 1 : ℤ) : ℝ) < u := mem_Ioi.mp hu2
        by_cases hne : u = (n : ℝ)
        · subst hne
          unfold loop
          rw [Int.fract_intCast, show (n : ℝ) - ((n - 1 : ℤ) : ℝ) = 1 by push_cast; ring, loop0_zero, loop0_one]
        · have hlt : u < (n : ℝ) := lt_of_le_of_ne h1 hne
          have hfl : ⌊u⌋ = n - 1 := Int.floor_eq_iff.mpr ⟨h2.le, by push_cast; linarith⟩
          unfold loop; rw [Int.fract, hfl]
      have hlim : Tendsto (fun u : ℝ => loop0 k (u - ((n - 1 : ℤ) : ℝ)))
          (nhdsWithin (n : ℝ) (Iic (n : ℝ))) (𝓝 (loop0 k 0)) := by
        have ht1 : Tendsto (fun u : ℝ => u - ((n - 1 : ℤ) : ℝ)) (nhdsWithin (n : ℝ) (Iic (n : ℝ))) (𝓝 1) := by
          have : ((n : ℝ) - ((n - 1 : ℤ) : ℝ)) = 1 := by push_cast; ring
          rw [← this]
          exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        rw [loop0_zero, ← loop0_one]
        exact (continuous_loop0 k).continuousAt.tendsto.comp ht1
      exact hlim.congr' hev.symm
    · have hev : loop k =ᶠ[nhdsWithin (n : ℝ) (Ici (n : ℝ))] fun u => loop0 k (u - (n : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by push_cast; linarith : (n : ℝ) < ((n + 1 : ℤ) : ℝ)))] with u hu1 hu2
        have h1 : (n : ℝ) ≤ u := mem_Ici.mp hu1
        have h2 : u < ((n + 1 : ℤ) : ℝ) := mem_Iio.mp hu2
        have hfl : ⌊u⌋ = n := Int.floor_eq_iff.mpr ⟨h1, by push_cast at h2; linarith⟩
        unfold loop; rw [Int.fract, hfl]
      have hlim : Tendsto (fun u : ℝ => loop0 k (u - (n : ℝ)))
          (nhdsWithin (n : ℝ) (Ici (n : ℝ))) (𝓝 (loop0 k 0)) := by
        have ht0 : Tendsto (fun u : ℝ => u - (n : ℝ)) (nhdsWithin (n : ℝ) (Ici (n : ℝ))) (𝓝 0) := by
          have : (n : ℝ) - (n : ℝ) = 0 := sub_self _
          rw [← this]
          exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        exact (continuous_loop0 k).continuousAt.tendsto.comp ht0
      exact hlim.congr' hev.symm
  · have hlt1 : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (fun heq => hint ⟨⌊t⌋, heq.symm⟩)
    have hlt2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hev : loop k =ᶠ[nhds t] fun u => loop0 k (u - (⌊t⌋ : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩] with u hu
      have hfl : ⌊u⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
      unfold loop; rw [Int.fract, hfl]
    exact ((continuous_loop0 k).comp (continuous_id.sub continuous_const)).continuousAt.congr hev.symm

private lemma circle_injOn {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hβ : β ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) : α = β := by
  have hexp : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have him : α = β + (m : ℝ) * (2 * Real.pi) := by
    have := congr_arg Complex.im hm
    simp at this; linarith
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hα.1, hβ.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      nlinarith [hα.2, hβ.1, Real.pi_pos]
  subst hm0; simp at him; exact him

private lemma cos_lt_cos_θ {k : ℕ} {α : ℝ} (h1 : θ k < α) (h2 : α < 2 * Real.pi - θ k) :
    Real.cos α < Real.cos (θ k) := by
  by_cases hpi : α ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨(θ_pos k).le, (θ_lt_pi k).le⟩ ⟨by linarith [θ_pos k], hpi⟩ h1
  · have hpi' : Real.pi < α := lt_of_not_ge hpi
    have hsub : Real.cos α = Real.cos (2 * Real.pi - α) := (Real.cos_two_pi_sub α).symm
    rw [hsub]
    exact Real.strictAntiOn_cos ⟨(θ_pos k).le, (θ_lt_pi k).le⟩
      ⟨by linarith [θ_pos k], by linarith⟩ (by linarith)

private lemma injOn_loop (k : ℕ) : InjOn (loop k) (Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hf1 : Int.fract t₁ = t₁ := Int.fract_eq_self.mpr ht₁
  have hf2 : Int.fract t₂ = t₂ := Int.fract_eq_self.mpr ht₂
  unfold loop at heq; rw [hf1, hf2] at heq
  have ha := a_pos k
  have hh := h_pos k
  have hspan : 0 < 2 * Real.pi - 2 * θ k := by linarith [θ_lt_pi k]
  have hx_eq : loop0 k t₁ 0 = loop0 k t₂ 0 := congr_arg (fun p : Plane => p 0) heq
  have hy_eq : loop0 k t₁ 1 = loop0 k t₂ 1 := congr_arg (fun p : Plane => p 1) heq
  -- Coordinate characterization on each of the 4 half-open quarters of [0, 1)
  have hQ0 : ∀ t ∈ Ico (0 : ℝ) (1 / 4),
      loop0 k t = mkP (-a k + 8 * a k * t) (h k) ∧
      -a k ≤ loop0 k t 0 ∧ loop0 k t 0 < a k ∧ loop0 k t 1 = h k := by
    intro t ht
    have h0 : loop0 k t = mkP (-a k + 8 * a k * t) (h k) := by unfold loop0; rw [if_pos ht.2.le]
    refine ⟨h0, ?_, ?_, by rw [h0, mkP_one]⟩
    · rw [h0, mkP_zero]; nlinarith [ht.1]
    · rw [h0, mkP_zero]; nlinarith [ht.2]
  have hQ1 : ∀ t ∈ Ico (1 / 4 : ℝ) (1 / 2),
      loop0 k t = mkP (1 - Real.cos (θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)))
        (Real.sin (θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k))) ∧
      (a k < loop0 k t 0 ∨ (loop0 k t 0 = a k ∧ loop0 k t 1 = h k)) := by
    intro t ht
    by_cases he : t = 1 / 4
    · subst he
      have h0 : loop0 k (1 / 4) = mkP (a k) (h k) := by
        unfold loop0; rw [if_pos le_rfl]; apply plane_ext <;> simp [mkP_zero, mkP_one] <;> ring
      have h0' : mkP (a k) (h k) = mkP (1 - Real.cos (θ k + 4 * ((1 / 4 : ℝ) - 1 / 4) * (2 * Real.pi - 2 * θ k)))
          (Real.sin (θ k + 4 * ((1 / 4 : ℝ) - 1 / 4) * (2 * Real.pi - 2 * θ k))) := by
        apply plane_ext <;> simp [mkP_zero, mkP_one, a, h]
      exact ⟨h0.trans h0', Or.inr ⟨by rw [h0, mkP_zero], by rw [h0, mkP_one]⟩⟩
    · have hgt : 1 / 4 < t := lt_of_le_of_ne ht.1 (Ne.symm he)
      let α := θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)
      have h0 : loop0 k t = mkP (1 - Real.cos α) (Real.sin α) := by
        unfold loop0; rw [if_neg (not_le.mpr hgt), if_pos ht.2.le]
      have hα1 : θ k < α := by dsimp only [α]; nlinarith
      have hα2 : α < 2 * Real.pi - θ k := by dsimp only [α]; nlinarith [ht.2]
      have hcos := cos_lt_cos_θ hα1 hα2
      exact ⟨h0, Or.inl (by rw [h0, mkP_zero]; unfold a; linarith)⟩
  have hQ2 : ∀ t ∈ Ico (1 / 2 : ℝ) (3 / 4),
      loop0 k t = mkP (a k - 8 * a k * (t - 1 / 2)) (-h k) ∧
      -a k < loop0 k t 0 ∧ loop0 k t 0 ≤ a k ∧ loop0 k t 1 = -h k := by
    intro t ht
    have h0 : loop0 k t = mkP (a k - 8 * a k * (t - 1 / 2)) (-h k) := by
      by_cases he : t = 1 / 2
      · subst he; unfold loop0; rw [if_neg (by norm_num), if_pos le_rfl]
        have hα : θ k + 4 * ((1 / 2 : ℝ) - 1 / 4) * (2 * Real.pi - 2 * θ k) = 2 * Real.pi - θ k := by ring
        dsimp only; rw [hα, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
        apply plane_ext <;> simp [mkP_zero, mkP_one, a, h]
      · unfold loop0; rw [if_neg (by linarith [ht.1]), if_neg (not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm he))), if_pos ht.2.le]
    refine ⟨h0, ?_, ?_, by rw [h0, mkP_one]⟩
    · rw [h0, mkP_zero]; nlinarith [ht.2]
    · rw [h0, mkP_zero]; nlinarith [ht.1]
  have hQ3 : ∀ t ∈ Ico (3 / 4 : ℝ) 1,
      loop0 k t = mkP (-(1 - Real.cos (θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k))))
        (-Real.sin (θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k))) ∧
      (loop0 k t 0 < -a k ∨ (loop0 k t 0 = -a k ∧ loop0 k t 1 = -h k)) := by
    intro t ht
    by_cases he : t = 3 / 4
    · subst he
      have h0 : loop0 k (3 / 4) = mkP (-a k) (-h k) := by
        unfold loop0; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
        apply plane_ext <;> simp [mkP_zero, mkP_one] <;> ring
      have h0' : mkP (-a k) (-h k) = mkP (-(1 - Real.cos (θ k + 4 * ((3 / 4 : ℝ) - 3 / 4) * (2 * Real.pi - 2 * θ k))))
          (-Real.sin (θ k + 4 * ((3 / 4 : ℝ) - 3 / 4) * (2 * Real.pi - 2 * θ k))) := by
        apply plane_ext <;> simp [mkP_zero, mkP_one, a, h]
      exact ⟨h0.trans h0', Or.inr ⟨by rw [h0, mkP_zero], by rw [h0, mkP_one]⟩⟩
    · have hgt : 3 / 4 < t := lt_of_le_of_ne ht.1 (Ne.symm he)
      let α := θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)
      have h0 : loop0 k t = mkP (-(1 - Real.cos α)) (-Real.sin α) := by
        unfold loop0; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr hgt)]
      have hα1 : θ k < α := by dsimp only [α]; nlinarith
      have hα2 : α < 2 * Real.pi - θ k := by dsimp only [α]; nlinarith [ht.2]
      have hcos := cos_lt_cos_θ hα1 hα2
      exact ⟨h0, Or.inl (by rw [h0, mkP_zero]; unfold a; linarith)⟩
  -- Quarter index of t ∈ [0, 1)
  have hsplit : ∀ t ∈ Ico (0 : ℝ) 1,
      t ∈ Ico (0 : ℝ) (1 / 4) ∨ t ∈ Ico (1 / 4 : ℝ) (1 / 2) ∨
      t ∈ Ico (1 / 2 : ℝ) (3 / 4) ∨ t ∈ Ico (3 / 4 : ℝ) 1 := by
    intro t ht
    by_cases h1 : t < 1 / 4
    · exact Or.inl ⟨ht.1, h1⟩
    · by_cases h2 : t < 1 / 2
      · exact Or.inr (Or.inl ⟨le_of_not_gt h1, h2⟩)
      · by_cases h3 : t < 3 / 4
        · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_gt h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_gt h3, ht.2⟩))
  rcases hsplit t₁ ht₁ with q1 | q1 | q1 | q1 <;> rcases hsplit t₂ ht₂ with q2 | q2 | q2 | q2
  · obtain ⟨e1, _, _, _⟩ := hQ0 t₁ q1; obtain ⟨e2, _, _, _⟩ := hQ0 t₂ q2
    rw [e1, e2, mkP_zero, mkP_zero] at hx_eq; nlinarith
  · obtain ⟨_, _, h1b, _⟩ := hQ0 t₁ q1; obtain ⟨_, h2c⟩ := hQ1 t₂ q2
    rcases h2c with h2 | ⟨h2, _⟩ <;> linarith
  · obtain ⟨_, _, _, h1y⟩ := hQ0 t₁ q1; obtain ⟨_, _, _, h2y⟩ := hQ2 t₂ q2; linarith
  · obtain ⟨_, h1a, _, h1y⟩ := hQ0 t₁ q1; obtain ⟨_, h2c⟩ := hQ3 t₂ q2
    rcases h2c with h2 | ⟨_, h2⟩ <;> linarith
  · obtain ⟨_, h1c⟩ := hQ1 t₁ q1; obtain ⟨_, _, h2b, _⟩ := hQ0 t₂ q2
    rcases h1c with h1 | ⟨h1, _⟩ <;> linarith
  · obtain ⟨e1, _⟩ := hQ1 t₁ q1; obtain ⟨e2, _⟩ := hQ1 t₂ q2
    rw [e1, e2, mkP_zero, mkP_zero] at hx_eq; rw [e1, e2, mkP_one, mkP_one] at hy_eq
    have hα := circle_injOn
      ⟨by nlinarith [θ_pos k, q1.1], by nlinarith [θ_pos k, q1.2]⟩
      ⟨by nlinarith [θ_pos k, q2.1], by nlinarith [θ_pos k, q2.2]⟩
      (by linarith) hy_eq
    nlinarith
  · obtain ⟨_, h1c⟩ := hQ1 t₁ q1; obtain ⟨_, _, h2b, h2y⟩ := hQ2 t₂ q2
    rcases h1c with h1 | ⟨_, h1y⟩ <;> linarith
  · obtain ⟨_, h1c⟩ := hQ1 t₁ q1; obtain ⟨_, h2c⟩ := hQ3 t₂ q2
    rcases h1c with h1 | ⟨h1, _⟩ <;> rcases h2c with h2 | ⟨h2, _⟩ <;> linarith
  · obtain ⟨_, _, _, h1y⟩ := hQ2 t₁ q1; obtain ⟨_, _, _, h2y⟩ := hQ0 t₂ q2; linarith
  · obtain ⟨_, _, h1b, h1y⟩ := hQ2 t₁ q1; obtain ⟨_, h2c⟩ := hQ1 t₂ q2
    rcases h2c with h2 | ⟨_, h2y⟩ <;> linarith
  · obtain ⟨e1, _, _, _⟩ := hQ2 t₁ q1; obtain ⟨e2, _, _, _⟩ := hQ2 t₂ q2
    rw [e1, e2, mkP_zero, mkP_zero] at hx_eq; nlinarith
  · obtain ⟨_, h1a, _, _⟩ := hQ2 t₁ q1; obtain ⟨_, h2c⟩ := hQ3 t₂ q2
    rcases h2c with h2 | ⟨h2, _⟩ <;> linarith
  · obtain ⟨_, h1c⟩ := hQ3 t₁ q1; obtain ⟨_, h2a, _, h2y⟩ := hQ0 t₂ q2
    rcases h1c with h1 | ⟨_, h1y⟩ <;> linarith
  · obtain ⟨_, h1c⟩ := hQ3 t₁ q1; obtain ⟨_, h2c⟩ := hQ1 t₂ q2
    rcases h1c with h1 | ⟨h1, _⟩ <;> rcases h2c with h2 | ⟨h2, _⟩ <;> linarith
  · obtain ⟨_, h1c⟩ := hQ3 t₁ q1; obtain ⟨_, h2a, _, _⟩ := hQ2 t₂ q2
    rcases h1c with h1 | ⟨h1, _⟩ <;> linarith
  · obtain ⟨e1, _⟩ := hQ3 t₁ q1; obtain ⟨e2, _⟩ := hQ3 t₂ q2
    rw [e1, e2, mkP_zero, mkP_zero] at hx_eq; rw [e1, e2, mkP_one, mkP_one] at hy_eq
    let α₁ := θ k + 4 * (t₁ - 3 / 4) * (2 * Real.pi - 2 * θ k)
    let α₂ := θ k + 4 * (t₂ - 3 / 4) * (2 * Real.pi - 2 * θ k)
    have hα₁ : α₁ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by dsimp [α₁]; nlinarith [θ_pos k, q1.1, hspan], by dsimp [α₁]; nlinarith [θ_pos k, q1.2, hspan]⟩
    have hα₂ : α₂ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by dsimp [α₂]; nlinarith [θ_pos k, q2.1, hspan], by dsimp [α₂]; nlinarith [θ_pos k, q2.2, hspan]⟩
    have hα : α₁ = α₂ := circle_injOn hα₁ hα₂ (by dsimp [α₁, α₂]; linarith) (by dsimp [α₁, α₂]; linarith)
    dsimp [α₁, α₂] at hα; nlinarith

private lemma range_loop (k : ℕ) : range (loop k) = frontier (Reg k) := by
  rw [frontier_Reg]
  ext p
  simp only [Set.mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    set u := Int.fract t
    have hu0 : 0 ≤ u := Int.fract_nonneg t
    have hu1 : u < 1 := Int.fract_lt_one t
    have ha := a_pos k
    have ha1 := a_lt_one k
    have hh := h_pos k
    have hspan : 0 < 2 * Real.pi - 2 * θ k := by linarith [θ_lt_pi k]
    change |loop0 k u 0| ≤ 2 ∧ |loop0 k u 1| = profile k (loop0 k u 0)
    unfold loop0
    split_ifs with h1 h2 h3
    · have hx : |-a k + 8 * a k * u| ≤ a k := by rw [abs_le]; constructor <;> nlinarith [hu0, h1, ha]
      refine ⟨by rw [mkP_zero]; linarith, ?_⟩
      rw [mkP_one, mkP_zero, profile, if_pos hx, abs_of_pos hh]
    · set α := θ k + 4 * (u - 1 / 4) * (2 * Real.pi - 2 * θ k)
      have hα1 : θ k < α := by dsimp [α]; nlinarith [lt_of_not_ge h1]
      have hα2 : α ≤ 2 * Real.pi - θ k := by dsimp [α]; nlinarith
      have hcos_le : Real.cos α ≤ Real.cos (θ k) := by
        rcases hα2.eq_or_lt with heq | hlt
        · rw [heq, Real.cos_two_pi_sub]
        · exact (cos_lt_cos_θ hα1 hlt).le
      have hx_nn : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
      have hx_ge : a k ≤ 1 - Real.cos α := by unfold a; linarith
      have hx_le2 : |1 - Real.cos α| ≤ 2 := by rw [abs_of_nonneg hx_nn]; linarith [Real.neg_one_le_cos α]
      dsimp only
      refine ⟨by rw [mkP_zero]; exact hx_le2, ?_⟩
      simp only [mkP_one, mkP_zero]
      unfold profile
      rw [abs_of_nonneg hx_nn]
      split_ifs with hle
      · have heq : 1 - Real.cos α = a k := le_antisymm hle hx_ge
        have hcos_eq : Real.cos α = Real.cos (θ k) := by unfold a at heq; linarith
        have hsin2 : Real.sin α ^ 2 = h k ^ 2 := by
          unfold h
          have h1' := Real.sin_sq_add_cos_sq α
          rw [hcos_eq] at h1'
          linarith [Real.sin_sq_add_cos_sq (θ k)]
        rw [← sq_abs (Real.sin α)] at hsin2
        nlinarith [abs_nonneg (Real.sin α), hh]
      · have hsq : 1 - (1 - Real.cos α - 1) ^ 2 = Real.sin α ^ 2 := by
          have := Real.sin_sq_add_cos_sq α; linarith
        rw [hsq, Real.sqrt_sq_eq_abs]
    · have hx : |a k - 8 * a k * (u - 1 / 2)| ≤ a k := by
        rw [abs_le]; constructor <;> nlinarith [lt_of_not_ge h2, h3, ha]
      refine ⟨by rw [mkP_zero]; linarith, ?_⟩
      rw [mkP_one, mkP_zero, profile, if_pos hx, abs_neg, abs_of_pos hh]
    · set α := θ k + 4 * (u - 3 / 4) * (2 * Real.pi - 2 * θ k)
      have hα1 : θ k < α := by dsimp [α]; nlinarith [lt_of_not_ge h3]
      have hα2 : α < 2 * Real.pi - θ k := by dsimp [α]; nlinarith
      have hcos_lt : Real.cos α < Real.cos (θ k) := cos_lt_cos_θ hα1 hα2
      have hx_nn : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
      have hx_gt : a k < 1 - Real.cos α := by unfold a; linarith
      have habs : |-(1 - Real.cos α)| = 1 - Real.cos α := by rw [abs_neg, abs_of_nonneg hx_nn]
      dsimp only
      refine ⟨by rw [mkP_zero, habs]; linarith [Real.neg_one_le_cos α], ?_⟩
      simp only [mkP_one, mkP_zero, abs_neg]
      unfold profile
      rw [habs, if_neg (not_le.mpr hx_gt)]
      have hsq : 1 - (1 - Real.cos α - 1) ^ 2 = Real.sin α ^ 2 := by
        have := Real.sin_sq_add_cos_sq α; linarith
      rw [hsq, Real.sqrt_sq_eq_abs]
  · rintro ⟨hx, hy⟩
    have ha := a_pos k
    have hh := h_pos k
    have hspan : 0 < 2 * Real.pi - 2 * θ k := by linarith [θ_lt_pi k]
    by_cases hle : |p 0| ≤ a k
    · have hle' := abs_le.mp hle
      have hy' : |p 1| = h k := by simpa [profile, hle] using hy
      rcases eq_or_eq_neg_of_abs_eq hy' with hpos | hneg
      · let t := (p 0 + a k) / (8 * a k)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
        have ht14 : t ≤ 1 / 4 := by
          dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        refine ⟨t, ?_⟩
        unfold loop; rw [Int.fract_eq_self.mpr ⟨ht0, by linarith⟩]
        unfold loop0; rw [if_pos ht14]
        apply plane_ext
        · rw [mkP_zero]; dsimp [t]; field_simp [ha.ne']; ring
        · rw [mkP_one, hpos]
      · let t := 1 / 2 + (a k - p 0) / (8 * a k)
        have hq0 : 0 ≤ (a k - p 0) / (8 * a k) := div_nonneg (by linarith) (by positivity)
        have hq1 : (a k - p 0) / (8 * a k) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have ht12 : 1 / 2 ≤ t := by dsimp [t]; linarith
        have ht34 : t ≤ 3 / 4 := by dsimp [t]; linarith
        refine ⟨t, ?_⟩
        unfold loop; rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        unfold loop0
        by_cases he : t = 1 / 2
        · have hp0 : p 0 = a k := by
            dsimp [t] at he
            have : (a k - p 0) / (8 * a k) = 0 := by linarith
            rw [div_eq_zero_iff] at this
            rcases this with h0 | h0 <;> linarith
          rw [he, if_neg (by norm_num), if_pos le_rfl]
          have hα : θ k + 4 * ((1 / 2 : ℝ) - 1 / 4) * (2 * Real.pi - 2 * θ k) = 2 * Real.pi - θ k := by ring
          dsimp only; rw [hα, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
          apply plane_ext
          · rw [mkP_zero, hp0]; rfl
          · rw [mkP_one, hneg]; rfl
        · rw [if_neg (by linarith), if_neg (not_le.mpr (lt_of_le_of_ne ht12 (Ne.symm he))), if_pos ht34]
          apply plane_ext
          · rw [mkP_zero]; dsimp [t]; field_simp [ha.ne']; ring
          · rw [mkP_one, hneg]
    · have hgt : a k < |p 0| := lt_of_not_ge hle
      have hy' : |p 1| = Real.sqrt (1 - (|p 0| - 1) ^ 2) := by simpa [profile, hle] using hy
      have hu_ge : -1 ≤ 1 - |p 0| := by linarith
      have hu_lt : 1 - |p 0| < Real.cos (θ k) := by unfold a at hgt; linarith
      have hu_le : 1 - |p 0| ≤ 1 := by linarith [Real.cos_le_one (θ k)]
      let β := Real.arccos (1 - |p 0|)
      have hβ_cos : Real.cos β = 1 - |p 0| := Real.cos_arccos hu_ge hu_le
      have hβ_sin : Real.sin β = |p 1| := by
        rw [Real.sin_arccos, hy']
        congr 1; ring
      have hβ_gt : θ k < β := by
        have h1 : Real.arccos (Real.cos (θ k)) = θ k := Real.arccos_cos (θ_pos k).le (θ_lt_pi k).le
        rw [← h1]
        exact Real.strictAntiOn_arccos ⟨hu_ge, hu_le⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hu_lt
      have hβ_le : β ≤ Real.pi := Real.arccos_le_pi _
      by_cases hp0 : 0 ≤ p 0
      · have habs : |p 0| = p 0 := abs_of_nonneg hp0
        let α := if 0 ≤ p 1 then β else 2 * Real.pi - β
        have hα1 : θ k < α := by dsimp [α]; split_ifs <;> linarith
        have hα2 : α < 2 * Real.pi - θ k := by dsimp [α]; split_ifs <;> linarith
        have hα_cos : 1 - Real.cos α = p 0 := by
          dsimp [α]; split_ifs
          · rw [hβ_cos, habs]; ring
          · rw [Real.cos_two_pi_sub, hβ_cos, habs]; ring
        have hα_sin : Real.sin α = p 1 := by
          dsimp [α]; split_ifs with h1
          · rw [hβ_sin, abs_of_nonneg h1]
          · rw [Real.sin_two_pi_sub, hβ_sin, abs_of_neg (lt_of_not_ge h1)]; ring
        let t := 1 / 4 + (α - θ k) / (4 * (2 * Real.pi - 2 * θ k))
        have hq0 : 0 < (α - θ k) / (4 * (2 * Real.pi - 2 * θ k)) := div_pos (by linarith) (by positivity)
        have hq1 : (α - θ k) / (4 * (2 * Real.pi - 2 * θ k)) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have ht1 : 1 / 4 < t := by dsimp [t]; linarith
        have ht2 : t < 1 / 2 := by dsimp [t]; linarith
        refine ⟨t, ?_⟩
        unfold loop; rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        unfold loop0; rw [if_neg (not_le.mpr ht1), if_pos ht2.le]
        have hα_rec : θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k) = α := by
          have hden : 4 * (2 * Real.pi - 2 * θ k) ≠ 0 := by linarith
          calc θ k + 4 * (t - 1 / 4) * (2 * Real.pi - 2 * θ k)
              = θ k + ((α - θ k) / (4 * (2 * Real.pi - 2 * θ k))) * (4 * (2 * Real.pi - 2 * θ k)) := by dsimp [t]; ring
            _ = θ k + (α - θ k) := by rw [div_mul_cancel₀ _ hden]
            _ = α := by ring
        dsimp only; rw [hα_rec]
        exact plane_ext (by rw [mkP_zero]; exact hα_cos) (by rw [mkP_one]; exact hα_sin)
      · have habs : |p 0| = -p 0 := abs_of_neg (lt_of_not_ge hp0)
        let α := if p 1 ≤ 0 then β else 2 * Real.pi - β
        have hα1 : θ k < α := by dsimp [α]; split_ifs <;> linarith
        have hα2 : α < 2 * Real.pi - θ k := by dsimp [α]; split_ifs <;> linarith
        have hα_cos : -(1 - Real.cos α) = p 0 := by
          dsimp [α]; split_ifs
          · rw [hβ_cos, habs]; ring
          · rw [Real.cos_two_pi_sub, hβ_cos, habs]; ring
        have hα_sin : -Real.sin α = p 1 := by
          dsimp [α]; split_ifs with h1
          · rw [hβ_sin, abs_of_nonpos h1]; ring
          · rw [Real.sin_two_pi_sub, hβ_sin, abs_of_pos (lt_of_not_ge h1)]; ring
        let t := 3 / 4 + (α - θ k) / (4 * (2 * Real.pi - 2 * θ k))
        have hq0 : 0 < (α - θ k) / (4 * (2 * Real.pi - 2 * θ k)) := div_pos (by linarith) (by positivity)
        have hq1 : (α - θ k) / (4 * (2 * Real.pi - 2 * θ k)) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have ht1 : 3 / 4 < t := by dsimp [t]; linarith
        have ht2 : t < 1 := by dsimp [t]; linarith
        refine ⟨t, ?_⟩
        unfold loop; rw [Int.fract_eq_self.mpr ⟨by linarith, ht2⟩]
        unfold loop0; rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr ht1)]
        have hα_rec : θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k) = α := by
          have hden : 4 * (2 * Real.pi - 2 * θ k) ≠ 0 := by linarith
          calc θ k + 4 * (t - 3 / 4) * (2 * Real.pi - 2 * θ k)
              = θ k + ((α - θ k) / (4 * (2 * Real.pi - 2 * θ k))) * (4 * (2 * Real.pi - 2 * θ k)) := by dsimp [t]; ring
            _ = θ k + (α - θ k) := by rw [div_mul_cancel₀ _ hden]
            _ = α := by ring
        dsimp only; rw [hα_rec]
        exact plane_ext (by rw [mkP_zero]; exact hα_cos) (by rw [mkP_one]; exact hα_sin)

/- ### Perimeter bounds and limit `perimeter (loop k) → 4π` -/

private lemma loop0_piece_lipschitz (k : ℕ) :
    (∀ u v, u ∈ Icc (0 : ℝ) (1 / 4) → v ∈ Icc (0 : ℝ) (1 / 4) →
      dist (loop0 k u) (loop0 k v) ≤ (8 * a k) * |v - u|) ∧
    (∀ u v, u ∈ Icc (1 / 4 : ℝ) (1 / 2) → v ∈ Icc (1 / 4 : ℝ) (1 / 2) →
      dist (loop0 k u) (loop0 k v) ≤ (4 * (2 * Real.pi - 2 * θ k)) * |v - u|) ∧
    (∀ u v, u ∈ Icc (1 / 2 : ℝ) (3 / 4) → v ∈ Icc (1 / 2 : ℝ) (3 / 4) →
      dist (loop0 k u) (loop0 k v) ≤ (8 * a k) * |v - u|) ∧
    (∀ u v, u ∈ Icc (3 / 4 : ℝ) 1 → v ∈ Icc (3 / 4 : ℝ) 1 →
      dist (loop0 k u) (loop0 k v) ≤ (4 * (2 * Real.pi - 2 * θ k)) * |v - u|) := by
  have ha := a_pos k
  have hspan : 0 < 2 * Real.pi - 2 * θ k := by linarith [θ_lt_pi k]
  have h1_eq : ∀ u ∈ Icc (0 : ℝ) (1 / 4), loop0 k u = mkP (-a k + 8 * a k * u) (h k) := by
    intro u hu; unfold loop0; rw [if_pos hu.2]
  have h2_eq : ∀ u ∈ Icc (1 / 4 : ℝ) (1 / 2),
      loop0 k u = mkP (1 - Real.cos (θ k + 4 * (u - 1 / 4) * (2 * Real.pi - 2 * θ k)))
        (Real.sin (θ k + 4 * (u - 1 / 4) * (2 * Real.pi - 2 * θ k))) := by
    intro u hu
    by_cases he : u = 1 / 4
    · subst he; unfold loop0; rw [if_pos le_rfl]; apply plane_ext <;> simp [a, h] <;> ring
    · unfold loop0; rw [if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm he))), if_pos hu.2]
  have h3_eq : ∀ u ∈ Icc (1 / 2 : ℝ) (3 / 4),
      loop0 k u = mkP (a k - 8 * a k * (u - 1 / 2)) (-h k) := by
    intro u hu
    by_cases he : u = 1 / 2
    · subst he; unfold loop0; rw [if_neg (by norm_num), if_pos le_rfl]
      have hα : θ k + 4 * ((1 / 2 : ℝ) - 1 / 4) * (2 * Real.pi - 2 * θ k) = 2 * Real.pi - θ k := by ring
      dsimp only; rw [hα, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      apply plane_ext <;> simp [a, h]
    · unfold loop0; rw [if_neg (by linarith [hu.1]), if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm he))), if_pos hu.2]
  have h4_eq : ∀ u ∈ Icc (3 / 4 : ℝ) 1,
      loop0 k u = mkP (-(1 - Real.cos (θ k + 4 * (u - 3 / 4) * (2 * Real.pi - 2 * θ k))))
        (-Real.sin (θ k + 4 * (u - 3 / 4) * (2 * Real.pi - 2 * θ k))) := by
    intro u hu
    by_cases he : u = 3 / 4
    · subst he; unfold loop0; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
      apply plane_ext <;> simp [a, h] <;> ring
    · unfold loop0; rw [if_neg (by linarith [hu.1]), if_neg (by linarith [hu.1]),
        if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm he)))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    rw [h1_eq u hu, h1_eq v hv, dist_mkP_le]
    have : (-a k + 8 * a k * u - (-a k + 8 * a k * v)) ^ 2 + (h k - h k) ^ 2 =
        (8 * a k * |v - u|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  · intro u v hu hv
    rw [h2_eq u hu, h2_eq v hv]
    refine (dist_unit_circle_le _ _).trans_eq ?_
    have : (θ k + 4 * (u - 1 / 4) * (2 * Real.pi - 2 * θ k)) -
        (θ k + 4 * (v - 1 / 4) * (2 * Real.pi - 2 * θ k)) =
        -(4 * (2 * Real.pi - 2 * θ k) * (v - u)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]
  · intro u v hu hv
    rw [h3_eq u hu, h3_eq v hv, dist_mkP_le]
    have : (a k - 8 * a k * (u - 1 / 2) - (a k - 8 * a k * (v - 1 / 2))) ^ 2 + (-h k - -h k) ^ 2 =
        (8 * a k * |v - u|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  · intro u v hu hv
    rw [h4_eq u hu, h4_eq v hv]
    refine (dist_unit_circle_neg_le _ _).trans_eq ?_
    have : (θ k + 4 * (u - 3 / 4) * (2 * Real.pi - 2 * θ k)) -
        (θ k + 4 * (v - 3 / 4) * (2 * Real.pi - 2 * θ k)) =
        -(4 * (2 * Real.pi - 2 * θ k) * (v - u)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]

private lemma partitionLengths_le (k : ℕ) :
    ∀ l ∈ partitionLengths (loop k), l ≤ 4 * Real.pi - 4 * θ k + 4 * a k := by
  let L₁ : ℝ := 8 * a k
  let L₂ : ℝ := 4 * (2 * Real.pi - 2 * θ k)
  let Φ (t : ℝ) : ℝ :=
    if t ≤ 1 / 4 then L₁ * t
    else if t ≤ 1 / 2 then L₁ / 4 + L₂ * (t - 1 / 4)
    else if t ≤ 3 / 4 then (L₁ + L₂) / 4 + L₁ * (t - 1 / 2)
    else (2 * L₁ + L₂) / 4 + L₂ * (t - 3 / 4)
  have hΦ0 : Φ 0 = 0 := by dsimp [Φ]; rw [if_pos (by norm_num)]; ring
  have hΦ1 : Φ 1 = 4 * Real.pi - 4 * θ k + 4 * a k := by
    dsimp [Φ, L₁, L₂]; rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]; ring
  obtain ⟨hLip1, hLip2, hLip3, hLip4⟩ := loop0_piece_lipschitz k
  have hloop_eq : ∀ t ∈ Icc (0 : ℝ) 1, loop k t = loop0 k t := by
    intro t ht
    unfold loop
    rcases ht.2.eq_or_lt with rfl | hlt
    · rw [Int.fract_one, loop0_zero, loop0_one]
    · rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]
  have hstep1 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 / 4 → dist (loop0 k u) (loop0 k v) ≤ Φ v - Φ u := by
    intro u v hu huv hv
    have hd := hLip1 u v ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hd
    dsimp only [Φ]; rw [if_pos (huv.trans hv), if_pos hv]; linarith
  have hstep2 : ∀ u v, 1 / 4 ≤ u → u ≤ v → v ≤ 1 / 2 → dist (loop0 k u) (loop0 k v) ≤ Φ v - Φ u := by
    intro u v hu huv hv
    have hd := hLip2 u v ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hd
    have hΦ_at : ∀ x, 1 / 4 ≤ x → x ≤ 1 / 2 → Φ x = L₁ / 4 + L₂ * (x - 1 / 4) := by
      intro x hx1 hx2
      dsimp only [Φ]
      by_cases hx : x ≤ 1 / 4
      · have hxe : x = 1 / 4 := le_antisymm hx hx1; subst hxe; rw [if_pos le_rfl]; ring
      · rw [if_neg hx, if_pos hx2]
    rw [hΦ_at u hu (huv.trans hv), hΦ_at v (hu.trans huv) hv]; linarith
  have hstep3 : ∀ u v, 1 / 2 ≤ u → u ≤ v → v ≤ 3 / 4 → dist (loop0 k u) (loop0 k v) ≤ Φ v - Φ u := by
    intro u v hu huv hv
    have hd := hLip3 u v ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hd
    have hΦ_at : ∀ x, 1 / 2 ≤ x → x ≤ 3 / 4 → Φ x = (L₁ + L₂) / 4 + L₁ * (x - 1 / 2) := by
      intro x hx1 hx2
      dsimp only [Φ]
      rw [if_neg (by linarith)]
      by_cases hx : x ≤ 1 / 2
      · have hxe : x = 1 / 2 := le_antisymm hx hx1; subst hxe; rw [if_pos le_rfl]; ring
      · rw [if_neg hx, if_pos hx2]
    rw [hΦ_at u hu (huv.trans hv), hΦ_at v (hu.trans huv) hv]; linarith
  have hstep4 : ∀ u v, 3 / 4 ≤ u → u ≤ v → v ≤ 1 → dist (loop0 k u) (loop0 k v) ≤ Φ v - Φ u := by
    intro u v hu huv hv
    have hd := hLip4 u v ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hd
    have hΦ_at : ∀ x, 3 / 4 ≤ x → x ≤ 1 → Φ x = (2 * L₁ + L₂) / 4 + L₂ * (x - 3 / 4) := by
      intro x hx1 _
      dsimp only [Φ]
      rw [if_neg (by linarith), if_neg (by linarith)]
      by_cases hx : x ≤ 3 / 4
      · have hxe : x = 3 / 4 := le_antisymm hx hx1; subst hxe; rw [if_pos le_rfl]; ring
      · rw [if_neg hx]
    rw [hΦ_at u hu (huv.trans hv), hΦ_at v (hu.trans huv) hv]; linarith
  have hdist_Φ : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → dist (loop0 k u) (loop0 k v) ≤ Φ v - Φ u := by
    intro u v hu huv hv
    by_cases hu1 : u ≤ 1 / 4
    · by_cases hv1 : v ≤ 1 / 4
      · exact hstep1 u v hu huv hv1
      · by_cases hv2 : v ≤ 1 / 2
        · linarith [dist_triangle (loop0 k u) (loop0 k (1 / 4)) (loop0 k v),
            hstep1 u (1 / 4) hu hu1 le_rfl, hstep2 (1 / 4) v le_rfl (le_of_not_ge hv1) hv2]
        · by_cases hv3 : v ≤ 3 / 4
          · linarith [dist_triangle (loop0 k u) (loop0 k (1 / 4)) (loop0 k v),
              dist_triangle (loop0 k (1 / 4)) (loop0 k (1 / 2)) (loop0 k v),
              hstep1 u (1 / 4) hu hu1 le_rfl, hstep2 (1 / 4) (1 / 2) le_rfl (by norm_num) le_rfl,
              hstep3 (1 / 2) v le_rfl (le_of_not_ge hv2) hv3]
          · linarith [dist_triangle (loop0 k u) (loop0 k (1 / 4)) (loop0 k v),
              dist_triangle (loop0 k (1 / 4)) (loop0 k (1 / 2)) (loop0 k v),
              dist_triangle (loop0 k (1 / 2)) (loop0 k (3 / 4)) (loop0 k v),
              hstep1 u (1 / 4) hu hu1 le_rfl, hstep2 (1 / 4) (1 / 2) le_rfl (by norm_num) le_rfl,
              hstep3 (1 / 2) (3 / 4) le_rfl (by norm_num) le_rfl,
              hstep4 (3 / 4) v le_rfl (le_of_not_ge hv3) hv]
    · by_cases hu2 : u ≤ 1 / 2
      · by_cases hv2 : v ≤ 1 / 2
        · exact hstep2 u v (le_of_not_ge hu1) huv hv2
        · by_cases hv3 : v ≤ 3 / 4
          · linarith [dist_triangle (loop0 k u) (loop0 k (1 / 2)) (loop0 k v),
              hstep2 u (1 / 2) (le_of_not_ge hu1) hu2 le_rfl,
              hstep3 (1 / 2) v le_rfl (le_of_not_ge hv2) hv3]
          · linarith [dist_triangle (loop0 k u) (loop0 k (1 / 2)) (loop0 k v),
              dist_triangle (loop0 k (1 / 2)) (loop0 k (3 / 4)) (loop0 k v),
              hstep2 u (1 / 2) (le_of_not_ge hu1) hu2 le_rfl,
              hstep3 (1 / 2) (3 / 4) le_rfl (by norm_num) le_rfl,
              hstep4 (3 / 4) v le_rfl (le_of_not_ge hv3) hv]
      · by_cases hu3 : u ≤ 3 / 4
        · by_cases hv3 : v ≤ 3 / 4
          · exact hstep3 u v (le_of_not_ge hu2) huv hv3
          · linarith [dist_triangle (loop0 k u) (loop0 k (3 / 4)) (loop0 k v),
              hstep3 u (3 / 4) (le_of_not_ge hu2) hu3 le_rfl,
              hstep4 (3 / 4) v le_rfl (le_of_not_ge hv3) hv]
        · exact hstep4 u v (le_of_not_ge hu3) huv hv
  rintro l ⟨n, t, hmono, ht0, htn, rfl⟩
  have hmem : ∀ i : Fin (n + 1), t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨ht0 ▸ hmono.monotone (Fin.zero_le i), htn ▸ hmono.monotone (Fin.le_last i)⟩
  calc ∑ i : Fin n, dist (loop k (t i.castSucc)) (loop k (t i.succ))
      ≤ ∑ i : Fin n, (Φ (t i.succ) - Φ (t i.castSucc)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hloop_eq _ (hmem i.castSucc), hloop_eq _ (hmem i.succ)]
        exact hdist_Φ _ _ (hmem i.castSucc).1 (hmono.monotone i.castSucc_le_succ) (hmem i.succ).2
    _ = Φ (t (Fin.last n)) - Φ (t 0) := by
        have htele : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
            ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
          intro m
          induction m with
          | zero => intro f; simp
          | succ m ih =>
            intro f
            rw [Fin.sum_univ_castSucc]
            have hstep : ∀ j : Fin m, f j.castSucc.succ = f j.succ.castSucc := fun j =>
              congr_arg f (Fin.castSucc_succ j).symm
            simp_rw [hstep]
            rw [ih (fun j => f j.castSucc)]
            simp [Fin.succ_last]
        exact htele n (Φ ∘ t)
    _ = 4 * Real.pi - 4 * θ k + 4 * a k := by rw [htn, ht0, hΦ1, hΦ0, sub_zero]

private lemma bddAbove_partitionLengths (k : ℕ) : BddAbove (partitionLengths (loop k)) :=
  ⟨4 * Real.pi - 4 * θ k + 4 * a k, partitionLengths_le k⟩

private lemma perimeter_le (k : ℕ) : perimeter (loop k) ≤ 4 * Real.pi - 4 * θ k + 4 * a k := by
  unfold perimeter
  refine csSup_le ?_ (partitionLengths_le k)
  refine ⟨dist (loop k 0) (loop k 1), 1, ![0, 1], ?_, rfl, rfl, by simp⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma perimeter_ge (k : ℕ) : 4 * Real.pi - 4 * θ k ≤ perimeter (loop k) := by
  have hspan : 0 < 2 * Real.pi - 2 * θ k := by linarith [θ_lt_pi k]
  have hchord : ∀ m : ℕ, 1 ≤ m →
      4 * (m : ℝ) * Real.sin ((Real.pi - θ k) / (m : ℝ)) ≤ perimeter (loop k) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let n : ℕ := 4 * m
    let t : Fin (n + 1) → ℝ := fun i => (i.1 : ℝ) / (n : ℝ)
    have ht_mono : StrictMono t := by
      intro i j hij; dsimp [t]
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
    have ht0 : t 0 = 0 := by simp [t]
    have htn : t (Fin.last n) = 1 := by
      dsimp [t]; exact div_self (by positivity)
    have hmem : (∑ i : Fin n, dist (loop k (t i.castSucc)) (loop k (t i.succ))) ∈
        partitionLengths (loop k) := ⟨n, t, ht_mono, ht0, htn, rfl⟩
    have hle_perim := le_csSup (bddAbove_partitionLengths k) hmem
    have hloop_eq : ∀ u ∈ Icc (0 : ℝ) 1, loop k u = loop0 k u := by
      intro u hu; unfold loop
      rcases hu.2.eq_or_lt with rfl | hlt
      · rw [Int.fract_one, loop0_zero, loop0_one]
      · rw [Int.fract_eq_self.mpr ⟨hu.1, hlt⟩]
    have hloop2 : ∀ u ∈ Icc (1 / 4 : ℝ) (1 / 2),
        loop k u = mkP (1 - Real.cos (θ k + 4 * (u - 1 / 4) * (2 * Real.pi - 2 * θ k)))
          (Real.sin (θ k + 4 * (u - 1 / 4) * (2 * Real.pi - 2 * θ k))) := by
      intro u hu
      rw [hloop_eq u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      by_cases he : u = 1 / 4
      · subst he; unfold loop0; rw [if_pos le_rfl]; apply plane_ext <;> simp [a, h] <;> ring
      · unfold loop0; rw [if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm he))), if_pos hu.2]
    have hloop4 : ∀ u ∈ Icc (3 / 4 : ℝ) 1,
        loop k u = mkP (-(1 - Real.cos (θ k + 4 * (u - 3 / 4) * (2 * Real.pi - 2 * θ k))))
          (-Real.sin (θ k + 4 * (u - 3 / 4) * (2 * Real.pi - 2 * θ k))) := by
      intro u hu
      rw [hloop_eq u ⟨by linarith [hu.1], hu.2⟩]
      by_cases he : u = 3 / 4
      · subst he; unfold loop0; rw [if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]
        apply plane_ext <;> simp [a, h] <;> ring
      · unfold loop0; rw [if_neg (by linarith [hu.1]), if_neg (by linarith [hu.1]),
          if_neg (not_le.mpr (lt_of_le_of_ne hu.1 (Ne.symm he)))]
    let I2 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => m ≤ i.1 ∧ i.1 < 2 * m)
    let I4 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 3 * m ≤ i.1 ∧ i.1 < 4 * m)
    have hdisj : Disjoint I2 I4 := by
      rw [Finset.disjoint_left]
      intro i hi2 hi4
      simp only [I2, I4, Finset.mem_filter, Finset.mem_univ, true_and] at hi2 hi4
      omega
    have hcard2 : I2.card = m := by
      have hbij : I2.card = (Finset.range m).card := by
        refine Finset.card_bij (fun i _ => i.1 - m) ?_ ?_ ?_
        · intro i hi
          simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨⟨m + j, by dsimp [n]; omega⟩, ?_, by dsimp; omega⟩
          simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hcard4 : I4.card = m := by
      have hbij : I4.card = (Finset.range m).card := by
        refine Finset.card_bij (fun i _ => i.1 - 3 * m) ?_ ?_ ?_
        · intro i hi
          simp only [I4, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [I4, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨⟨3 * m + j, by dsimp [n]; omega⟩, ?_, by dsimp; omega⟩
          simp only [I4, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hbij, Finset.card_range]
    have hstep_len : ∀ i : Fin n, t i.succ - t i.castSucc = 1 / (4 * (m : ℝ)) := by
      intro i; dsimp [t, n]; push_cast; field_simp [hm_pos.ne']; ring
    have hval2 : ∀ i ∈ I2, dist (loop k (t i.castSucc)) (loop k (t i.succ)) =
        2 * Real.sin ((Real.pi - θ k) / (m : ℝ)) := by
      intro i hi
      simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have ht1 : t i.castSucc ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
        dsimp [t, n]; push_cast
        constructor
        · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
          linarith
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (i.1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hi.2.le
          linarith
      have ht2 : t i.succ ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
        dsimp [t, n]; push_cast
        constructor
        · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
          linarith
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (i.1 : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hi.2
          linarith
      rw [hloop2 _ ht1, hloop2 _ ht2]
      have hdiff : (θ k + 4 * (t i.succ - 1 / 4) * (2 * Real.pi - 2 * θ k)) -
          (θ k + 4 * (t i.castSucc - 1 / 4) * (2 * Real.pi - 2 * θ k)) =
          (2 * Real.pi - 2 * θ k) / (m : ℝ) := by
        have hst := hstep_len i
        have h4 : 4 * (t i.succ - 1 / 4) - 4 * (t i.castSucc - 1 / 4) = 1 / (m : ℝ) := by
          rw [show 4 * (t i.succ - 1 / 4) - 4 * (t i.castSucc - 1 / 4) = 4 * (t i.succ - t i.castSucc) by ring, hst]
          field_simp [hm_pos.ne']
        linear_combination (2 * Real.pi - 2 * θ k) * h4
      rw [dist_unit_circle_eq (by rw [hdiff]; positivity)
        (by rw [hdiff, div_le_iff₀ hm_pos]; nlinarith [θ_pos k, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])]
      rw [hdiff]; congr 1; ring
    have hval4 : ∀ i ∈ I4, dist (loop k (t i.castSucc)) (loop k (t i.succ)) =
        2 * Real.sin ((Real.pi - θ k) / (m : ℝ)) := by
      intro i hi
      simp only [I4, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have ht1 : t i.castSucc ∈ Icc (3 / 4 : ℝ) 1 := by
        dsimp [t, n]; push_cast
        constructor
        · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : 3 * (m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
          linarith
        · rw [div_le_one (by positivity)]
          have : (i.1 : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hi.2.le
          linarith
      have ht2 : t i.succ ∈ Icc (3 / 4 : ℝ) 1 := by
        dsimp [t, n]; push_cast
        constructor
        · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : 3 * (m : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
          linarith
        · rw [div_le_one (by positivity)]
          have : (i.1 : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast hi.2
          linarith
      rw [hloop4 _ ht1, hloop4 _ ht2]
      have hdiff : (θ k + 4 * (t i.succ - 3 / 4) * (2 * Real.pi - 2 * θ k)) -
          (θ k + 4 * (t i.castSucc - 3 / 4) * (2 * Real.pi - 2 * θ k)) =
          (2 * Real.pi - 2 * θ k) / (m : ℝ) := by
        have hst := hstep_len i
        have h4 : 4 * (t i.succ - 3 / 4) - 4 * (t i.castSucc - 3 / 4) = 1 / (m : ℝ) := by
          rw [show 4 * (t i.succ - 3 / 4) - 4 * (t i.castSucc - 3 / 4) = 4 * (t i.succ - t i.castSucc) by ring, hst]
          field_simp [hm_pos.ne']
        linear_combination (2 * Real.pi - 2 * θ k) * h4
      rw [dist_unit_circle_neg_eq (by rw [hdiff]; positivity)
        (by rw [hdiff, div_le_iff₀ hm_pos]; nlinarith [θ_pos k, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])]
      rw [hdiff]; congr 1; ring
    have hsum_ge : 4 * (m : ℝ) * Real.sin ((Real.pi - θ k) / (m : ℝ)) ≤
        ∑ i : Fin n, dist (loop k (t i.castSucc)) (loop k (t i.succ)) := by
      calc 4 * (m : ℝ) * Real.sin ((Real.pi - θ k) / (m : ℝ))
          = (∑ _i ∈ I2, 2 * Real.sin ((Real.pi - θ k) / (m : ℝ))) +
            (∑ _i ∈ I4, 2 * Real.sin ((Real.pi - θ k) / (m : ℝ))) := by
              rw [Finset.sum_const, Finset.sum_const, hcard2, hcard4, nsmul_eq_mul]; ring
        _ = (∑ i ∈ I2, dist (loop k (t i.castSucc)) (loop k (t i.succ))) +
            (∑ i ∈ I4, dist (loop k (t i.castSucc)) (loop k (t i.succ))) := by
              rw [Finset.sum_congr rfl hval2, Finset.sum_congr rfl hval4]
        _ = ∑ i ∈ I2 ∪ I4, dist (loop k (t i.castSucc)) (loop k (t i.succ)) :=
              (Finset.sum_union hdisj).symm
        _ ≤ ∑ i : Fin n, dist (loop k (t i.castSucc)) (loop k (t i.succ)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => dist_nonneg
    exact hsum_ge.trans hle_perim
  -- Pass m → ∞ using hasDerivAt_sin 0
  have hlim : Tendsto (fun m : ℕ => 4 * (m : ℝ) * Real.sin ((Real.pi - θ k) / (m : ℝ)))
      atTop (𝓝 (4 * Real.pi - 4 * θ k)) := by
    have hd : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h0
    have hseq : Tendsto (fun m : ℕ => (Real.pi - θ k) / (m : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using tendsto_const_nhds (x := Real.pi - θ k) |>.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact div_ne_zero (by linarith [θ_lt_pi k]) (by positivity : (m : ℝ) ≠ 0)
    have hcomp := (hd.comp hseq).const_mul (4 * Real.pi - 4 * θ k)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hpi' : Real.pi - θ k ≠ 0 := by linarith [θ_lt_pi k]
    dsimp only [Function.comp_def]
    field_simp [hm', hpi']
  exact le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 1] with m hm; exact hchord m hm)

private lemma perimeter_pos (k : ℕ) : 0 < perimeter (loop k) := by
  have hge := perimeter_ge k
  linarith [θ_lt_pi k]

private lemma tendsto_perimeter : Tendsto (fun k => perimeter (loop k)) atTop (𝓝 (4 * Real.pi)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ perimeter_ge perimeter_le
  · have h1 : Tendsto (fun k => 4 * Real.pi - 4 * θ k) atTop (𝓝 (4 * Real.pi - 4 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_θ)
    simpa using h1
  · have h2 : Tendsto (fun k => 4 * Real.pi - 4 * θ k + 4 * a k) atTop (𝓝 (4 * Real.pi - 4 * 0 + 4 * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_θ)).add (tendsto_const_nhds.mul tendsto_a)
    simpa using h2

private lemma isJordanRegion_Reg (k : ℕ) : IsJordanRegion (Reg k) (loop k) :=
  ⟨isCompact_Reg k, interior_Reg_nonempty k, Reg_eq_closure_interior k,
    continuous_loop k, loop_periodic k, injOn_loop k, range_loop k,
    bddAbove_partitionLengths k, perimeter_pos k⟩

/- ### Volume of `DL`, `DR`, `Rect k`, and `Reg k` -/

private lemma volume_unit_disk (c : Plane) : volume (Metric.closedBall c 1) = ENNReal.ofReal Real.pi := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have h2 : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
  rw [h2, Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le]

private lemma volume_DL : volume DL = ENNReal.ofReal Real.pi := volume_unit_disk _
private lemma volume_DR : volume DR = ENNReal.ofReal Real.pi := volume_unit_disk _

private lemma DL_inter_DR : DL ∩ DR = {mkP 0 0} := by
  ext p
  simp only [mem_inter_iff, mem_singleton_iff, DL, DR, mem_closedBall_iff_sq _ _ zero_le_one,
    mkP_zero, mkP_one, sub_neg_eq_add, sub_zero, one_pow]
  constructor
  · rintro ⟨h1, h2⟩
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith
    exact plane_ext hp0 hp1
  · rintro rfl; simp [mkP_zero, mkP_one]

private lemma volume_DL_union_DR : volume (DL ∪ DR) = ENNReal.ofReal (2 * Real.pi) := by
  have h1 : volume (DL ∪ DR) + volume (DL ∩ DR) = volume DL + volume DR :=
    measure_union_add_inter DL (Metric.isClosed_closedBall.measurableSet)
  rw [DL_inter_DR, measure_singleton, add_zero, volume_DL, volume_DR,
    ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le] at h1
  simpa [two_mul] using h1

private lemma volume_Rect (k : ℕ) : volume (Rect k) = ENNReal.ofReal (4 * a k * h k) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  have hpre : Rect k = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
      (Set.univ.pi ![Icc (-a k) (a k), Icc (-h k) (h k)]) := by
    ext p
    simp only [Rect, mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, abs_le]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    · intro hi; exact ⟨hi 0, hi 1⟩
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith [a_pos k])]
  congr 1; ring

private lemma tendsto_area : Tendsto (fun k => (volume (Reg k)).toReal) atTop (𝓝 (2 * Real.pi)) := by
  have hlo : ∀ k, 2 * Real.pi ≤ (volume (Reg k)).toReal := by
    intro k
    have hsub : DL ∪ DR ⊆ Reg k := union_subset (DL_subset_Reg k) (DR_subset_Reg k)
    have hfin : volume (Reg k) ≠ ⊤ := (isCompact_Reg k).measure_lt_top.ne
    have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [volume_DL_union_DR, ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  have hhi : ∀ k, (volume (Reg k)).toReal ≤ 2 * Real.pi + 4 * a k * h k := by
    intro k
    have ha := a_pos k
    have hh := h_pos k
    have hle1 : volume (Reg k) ≤ volume (DL ∪ DR) + volume (Rect k) :=
      (measure_mono (Reg_subset_union k)).trans (measure_union_le _ _)
    rw [volume_DL_union_DR, volume_Rect, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle1
    have hle2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlo hhi
  have hlim : Tendsto (fun k => 2 * Real.pi + 4 * a k * h k) atTop (𝓝 (2 * Real.pi + 4 * 0 * 0)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_a).mul tendsto_h)
  simpa using hlim

/- ### Invisible-pair measure limit `vol²(invisiblePairs (Reg k)) → 2π²` -/

private lemma line_measure_zero {x₁ y₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    volume {q : Plane | q 0 * y₁ = q 1 * x₁} = 0 := by
  let φ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun q => q 0 * y₁ - q 1 * x₁
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp; ring }
  have hker : {q : Plane | q 0 * y₁ = q 1 * x₁} = (LinearMap.ker φ : Set Plane) := by
    ext q; simp only [mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact sub_eq_zero.symm
  have hne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hmem : mkP 0 1 ∈ LinearMap.ker φ := by rw [htop]; trivial
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, mkP_zero, mkP_one,
      zero_mul, one_mul, zero_sub, neg_eq_zero] at hmem
    exact hx₁ hmem
  rw [hker]
  exact Measure.addHaar_submodule volume (LinearMap.ker φ) hne

private lemma invisiblePairs_le (k : ℕ) :
    ((volume.prod volume) (invisiblePairs (Reg k))).toReal ≤
      (volume (Reg k)).toReal ^ 2 - 2 * Real.pi ^ 2 := by
  have hdisjL : Disjoint (invisiblePairs (Reg k)) (DL ×ˢ DL) := by
    rw [Set.disjoint_left]
    rintro ⟨p, q⟩ ⟨_, _, t, ht, hnot⟩ ⟨hpL, hqL⟩
    have hconv : Convex ℝ DL := convex_closedBall _ _
    have hmem : (1 - t) • p + t • q ∈ DL := hconv hpL hqL (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hnot (DL_subset_Reg k hmem)
  have hdisjR : Disjoint (invisiblePairs (Reg k)) (DR ×ˢ DR) := by
    rw [Set.disjoint_left]
    rintro ⟨p, q⟩ ⟨_, _, t, ht, hnot⟩ ⟨hpR, hqR⟩
    have hconv : Convex ℝ DR := convex_closedBall _ _
    have hmem : (1 - t) • p + t • q ∈ DR := hconv hpR hqR (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hnot (DR_subset_Reg k hmem)
  have hdisjU : Disjoint (invisiblePairs (Reg k)) ((DL ×ˢ DL) ∪ (DR ×ˢ DR)) :=
    disjoint_union_right.mpr ⟨hdisjL, hdisjR⟩
  have hsub : invisiblePairs (Reg k) ∪ ((DL ×ˢ DL) ∪ (DR ×ˢ DR)) ⊆ Reg k ×ˢ Reg k := by
    refine union_subset (fun p hp => ⟨hp.1, hp.2.1⟩) (union_subset ?_ ?_)
    · exact prod_mono (DL_subset_Reg k) (DL_subset_Reg k)
    · exact prod_mono (DR_subset_Reg k) (DR_subset_Reg k)
  have hmL : MeasurableSet (DL ×ˢ DL) :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hmR : MeasurableSet (DR ×ˢ DR) :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hvolU : (volume.prod volume) ((DL ×ˢ DL) ∪ (DR ×ˢ DR)) = ENNReal.ofReal (2 * Real.pi ^ 2) := by
    have h1 := measure_union_add_inter (μ := volume.prod volume) (DL ×ˢ DL) hmR
    have hinter : (DL ×ˢ DL) ∩ (DR ×ˢ DR) = {(mkP 0 0, mkP 0 0)} := by
      rw [prod_inter_prod, DL_inter_DR, singleton_prod_singleton]
    rw [hinter, measure_singleton, add_zero, Measure.prod_prod, Measure.prod_prod,
      volume_DL, volume_DR, ← ENNReal.ofReal_mul Real.pi_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    simpa [sq, two_mul] using h1
  have hadd : (volume.prod volume) (invisiblePairs (Reg k)) +
      (volume.prod volume) ((DL ×ˢ DL) ∪ (DR ×ˢ DR)) ≤ (volume.prod volume) (Reg k ×ˢ Reg k) := by
    rw [← measure_union hdisjU (hmL.union hmR)]
    exact measure_mono hsub
  have hfinS : (volume.prod volume) (Reg k ×ˢ Reg k) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (isCompact_Reg k).measure_lt_top.ne (isCompact_Reg k).measure_lt_top.ne
  have hfinInv : (volume.prod volume) (invisiblePairs (Reg k)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinS (measure_mono fun p hp => ⟨hp.1, hp.2.1⟩)
  have hto := ENNReal.toReal_mono hfinS hadd
  rw [ENNReal.toReal_add hfinInv (by rw [hvolU]; exact ENNReal.ofReal_ne_top),
    hvolU, ENNReal.toReal_ofReal (by positivity), Measure.prod_prod,
    ENNReal.toReal_mul, ← sq] at hto
  linarith

private lemma invisible_of_cross_axis {k : ℕ} {p q : Plane}
    (hpL : p ∈ DL) (hqR : q ∈ DR) (hp0 : p 0 < 0) (hq0 : 0 < q 0)
    (hgt : h k * (q 0 - p 0) < |q 0 * p 1 - p 0 * q 1|) :
    (p, q) ∈ invisiblePairs (Reg k) ∧ (q, p) ∈ invisiblePairs (Reg k) := by
  have hLR : (p, q) ∈ invisiblePairs (Reg k) := by
    refine ⟨DL_subset_Reg k hpL, DR_subset_Reg k hqR, ?_⟩
    let t : ℝ := -p 0 / (q 0 - p 0)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    intro hmem
    have hmid0 : ((1 - t) • p + t • q) 0 = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [t]; field_simp [(by linarith : q 0 - p 0 ≠ 0)]; ring
    have hmid1 : ((1 - t) • p + t • q) 1 = (q 0 * p 1 - p 0 * q 1) / (q 0 - p 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [t]; field_simp [(by linarith : q 0 - p 0 ≠ 0)]; ring
    have hy : |((1 - t) • p + t • q) 1| ≤ profile k (((1 - t) • p + t • q) 0) := hmem.2
    rw [hmid0, hmid1] at hy
    have hp0_prof : profile k 0 = h k := by unfold profile; simp [(a_pos k).le]
    rw [hp0_prof, abs_div, abs_of_pos (by linarith : 0 < q 0 - p 0),
      div_le_iff₀ (by linarith : 0 < q 0 - p 0)] at hy
    linarith
  refine ⟨hLR, ?_⟩
  rcases hLR with ⟨hpS, hqS, t, ht, hnot⟩
  refine ⟨hqS, hpS, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have heq : (1 - (1 - t)) • q + (1 - t) • p = (1 - t) • p + t • q := by
    rw [sub_sub_cancel, add_comm]
  rwa [heq]

private lemma tendsto_invisiblePairs :
    Tendsto (fun k => ((volume.prod volume) (invisiblePairs (Reg k))).toReal)
      atTop (𝓝 (2 * Real.pi ^ 2)) := by
  let DL0 : Set Plane := DL \ {mkP 0 0}
  let DR0 : Set Plane := DR \ {mkP 0 0}
  have hDL0_neg : ∀ p ∈ DL0, p 0 < 0 := by
    intro p ⟨hp, hne⟩
    rw [DL, mem_closedBall_iff_sq _ _ zero_le_one] at hp
    simp only [mkP_zero, mkP_one, sub_neg_eq_add, sub_zero, one_pow] at hp
    have hle : p 0 ≤ 0 := by nlinarith [sq_nonneg (p 1)]
    refine lt_of_le_of_ne hle fun h0 => hne ?_
    have h1 : p 1 = 0 := by nlinarith
    exact plane_ext h0 h1
  have hDR0_pos : ∀ q ∈ DR0, 0 < q 0 := by
    intro q ⟨hq, hne⟩
    rw [DR, mem_closedBall_iff_sq _ _ zero_le_one] at hq
    simp only [mkP_zero, mkP_one, sub_zero, one_pow] at hq
    have hge : 0 ≤ q 0 := by nlinarith [sq_nonneg (q 1)]
    refine lt_of_le_of_ne hge fun h0 => hne ?_
    have h1 : q 1 = 0 := by nlinarith
    exact plane_ext h0.symm h1
  have hmDL0 : MeasurableSet DL0 := Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton _)
  have hmDR0 : MeasurableSet DR0 := Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton _)
  have hvolDL0 : volume DL0 = ENNReal.ofReal Real.pi := by
    rw [measure_sdiff_null (measure_singleton _), volume_DL]
  have hvolDR0 : volume DR0 = ENNReal.ofReal Real.pi := by
    rw [measure_sdiff_null (measure_singleton _), volume_DR]
  let B (k : ℕ) : Set (Plane × Plane) :=
    {pq ∈ DL0 ×ˢ DR0 | |pq.2 0 * pq.1 1 - pq.1 0 * pq.2 1| ≤ h k * (pq.2 0 - pq.1 0)}
  have hB_meas : ∀ k, MeasurableSet (B k) := by
    intro k
    have hc1 : Continuous (fun pq : Plane × Plane => |pq.2 0 * pq.1 1 - pq.1 0 * pq.2 1|) :=
      continuous_abs.comp (((continuous_coord0.comp continuous_snd).mul (continuous_coord1.comp continuous_fst)).sub
        ((continuous_coord0.comp continuous_fst).mul (continuous_coord1.comp continuous_snd)))
    have hc2 : Continuous (fun pq : Plane × Plane => h k * (pq.2 0 - pq.1 0)) :=
      continuous_const.mul ((continuous_coord0.comp continuous_snd).sub (continuous_coord0.comp continuous_fst))
    exact (hmDL0.prod hmDR0).inter (isClosed_le hc1 hc2).measurableSet
  have hB_anti : Antitone B := by
    intro i j hij pq ⟨hpq, hle⟩
    refine ⟨hpq, hle.trans ?_⟩
    have hθ_anti : θ j ≤ θ i := by
      unfold θ; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hh_anti : h j ≤ h i :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [θ_pos j, Real.pi_pos])
        (θ_lt_pi_div_two i).le hθ_anti
    have hdiff : 0 < pq.2 0 - pq.1 0 := by linarith [hDL0_neg pq.1 hpq.1, hDR0_pos pq.2 hpq.2]
    exact mul_le_mul_of_nonneg_right hh_anti hdiff.le
  have hB_inter : (⋂ k, B k) = {pq ∈ DL0 ×ˢ DR0 | pq.2 0 * pq.1 1 = pq.1 0 * pq.2 1} := by
    ext pq
    simp only [mem_iInter, B, mem_ofPred_eq]
    constructor
    · intro hall
      refine ⟨(hall 0).1, ?_⟩
      have hlim : Tendsto (fun k => h k * (pq.2 0 - pq.1 0)) atTop (𝓝 0) := by
        simpa using tendsto_h.mul tendsto_const_nhds
      have hle0 : |pq.2 0 * pq.1 1 - pq.1 0 * pq.2 1| ≤ 0 :=
        ge_of_tendsto hlim (Eventually.of_forall fun k => (hall k).2)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
    · rintro ⟨hpq, heq⟩ k
      refine ⟨hpq, ?_⟩
      rw [heq, sub_self, abs_zero]
      have hdiff : 0 < pq.2 0 - pq.1 0 := by linarith [hDL0_neg pq.1 hpq.1, hDR0_pos pq.2 hpq.2]
      exact mul_nonneg (h_pos k).le hdiff.le
  have hB_inter_zero : (volume.prod volume) (⋂ k, B k) = 0 := by
    rw [hB_inter]
    have hm : MeasurableSet {pq ∈ DL0 ×ˢ DR0 | pq.2 0 * pq.1 1 = pq.1 0 * pq.2 1} := by
      have hc1 : Continuous (fun pq : Plane × Plane => pq.2 0 * pq.1 1) :=
        (continuous_coord0.comp continuous_snd).mul (continuous_coord1.comp continuous_fst)
      have hc2 : Continuous (fun pq : Plane × Plane => pq.1 0 * pq.2 1) :=
        (continuous_coord0.comp continuous_fst).mul (continuous_coord1.comp continuous_snd)
      exact (hmDL0.prod hmDR0).inter (isClosed_eq hc1 hc2).measurableSet
    rw [Measure.prod_apply hm]
    have hzero : ∀ p : Plane,
        volume (Prod.mk p ⁻¹' {pq ∈ DL0 ×ˢ DR0 | pq.2 0 * pq.1 1 = pq.1 0 * pq.2 1}) = 0 := by
      intro p
      by_cases hp : p ∈ DL0
      · have hsub : Prod.mk p ⁻¹' {pq ∈ DL0 ×ˢ DR0 | pq.2 0 * pq.1 1 = pq.1 0 * pq.2 1} ⊆
            {q : Plane | q 0 * p 1 = q 1 * p 0} := by
          intro q hq; simpa [mul_comm] using hq.2
        exact measure_mono_null hsub (line_measure_zero (hDL0_neg p hp).ne)
      · have hemp : Prod.mk p ⁻¹' {pq ∈ DL0 ×ˢ DR0 | pq.2 0 * pq.1 1 = pq.1 0 * pq.2 1} = ∅ := by
          ext q; simp [hp]
        rw [hemp, measure_empty]
    simp_rw [hzero, lintegral_zero]
  have hB_tendsto : Tendsto (fun k => ((volume.prod volume) (B k)).toReal) atTop (𝓝 0) := by
    have hfin : (volume.prod volume) (B 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (fun pq hpq => hpq.1))
      rw [Measure.prod_prod, hvolDL0, hvolDR0]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have ht := tendsto_measure_iInter_atTop (fun k => (hB_meas k).nullMeasurableSet) hB_anti ⟨0, hfin⟩
    rw [hB_inter_zero] at ht
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  let B' (k : ℕ) : Set (Plane × Plane) := Prod.swap ⁻¹' B k
  have hsubLR : ∀ k, (DL0 ×ˢ DR0) \ B k ⊆ invisiblePairs (Reg k) := by
    intro k ⟨p, q⟩ ⟨⟨hp, hq⟩, hnotB⟩
    have hgt : h k * (q 0 - p 0) < |q 0 * p 1 - p 0 * q 1| := by
      by_contra hle; push Not at hle; exact hnotB ⟨⟨hp, hq⟩, hle⟩
    exact (invisible_of_cross_axis hp.1 hq.1 (hDL0_neg p hp) (hDR0_pos q hq) hgt).1
  have hsubRL : ∀ k, (DR0 ×ˢ DL0) \ B' k ⊆ invisiblePairs (Reg k) := by
    intro k ⟨q, p⟩ ⟨⟨hq, hp⟩, hnotB'⟩
    have hgt : h k * (q 0 - p 0) < |q 0 * p 1 - p 0 * q 1| := by
      by_contra hle; push Not at hle; exact hnotB' ⟨⟨hp, hq⟩, hle⟩
    exact (invisible_of_cross_axis hp.1 hq.1 (hDL0_neg p hp) (hDR0_pos q hq) hgt).2
  have hlo : ∀ k, 2 * Real.pi ^ 2 - 2 * ((volume.prod volume) (B k)).toReal ≤
      ((volume.prod volume) (invisiblePairs (Reg k))).toReal := by
    intro k
    have hdisj : Disjoint ((DL0 ×ˢ DR0) \ B k) ((DR0 ×ˢ DL0) \ B' k) := by
      rw [Set.disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      linarith [hDL0_neg p h1.1.1, hDR0_pos p h2.1.1]
    have hm2 : MeasurableSet ((DR0 ×ˢ DL0) \ B' k) := (hmDR0.prod hmDL0).diff (measurable_swap (hB_meas k))
    have hvolB' : (volume.prod volume) (B' k) = (volume.prod volume) (B k) :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).measure_preimage (hB_meas k).nullMeasurableSet
    have hle_B : (volume.prod volume) (B k) ≤ ENNReal.ofReal (Real.pi ^ 2) := by
      calc (volume.prod volume) (B k) ≤ (volume.prod volume) (DL0 ×ˢ DR0) := measure_mono fun _ hx => hx.1
        _ = ENNReal.ofReal (Real.pi ^ 2) := by
            rw [Measure.prod_prod, hvolDL0, hvolDR0, ← ENNReal.ofReal_mul Real.pi_pos.le, sq]
    have hfinB : (volume.prod volume) (B k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_B
    have hfinB' : (volume.prod volume) (B' k) ≠ ⊤ := by rw [hvolB']; exact hfinB
    have hsubB' : B' k ⊆ DR0 ×ˢ DL0 := fun pq hpq => ⟨hpq.1.2, hpq.1.1⟩
    have hvol1 : (volume.prod volume) ((DL0 ×ˢ DR0) \ B k) =
        ENNReal.ofReal (Real.pi ^ 2) - (volume.prod volume) (B k) := by
      rw [measure_sdiff (fun _ hx => hx.1) (hB_meas k).nullMeasurableSet hfinB,
        Measure.prod_prod, hvolDL0, hvolDR0, ← ENNReal.ofReal_mul Real.pi_pos.le, sq]
    have hvol2 : (volume.prod volume) ((DR0 ×ˢ DL0) \ B' k) =
        ENNReal.ofReal (Real.pi ^ 2) - (volume.prod volume) (B k) := by
      rw [measure_sdiff hsubB' (measurable_swap (hB_meas k)).nullMeasurableSet hfinB',
        hvolB', Measure.prod_prod, hvolDR0, hvolDL0, ← ENNReal.ofReal_mul Real.pi_pos.le, sq]
    have hfinInv : (volume.prod volume) (invisiblePairs (Reg k)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (show invisiblePairs (Reg k) ⊆ Reg k ×ˢ Reg k from fun p hp => ⟨hp.1, hp.2.1⟩))
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (isCompact_Reg k).measure_lt_top.ne (isCompact_Reg k).measure_lt_top.ne
    have hmon := measure_mono (μ := volume.prod volume) (union_subset (hsubLR k) (hsubRL k))
    rw [measure_union hdisj hm2, hvol1, hvol2] at hmon
    have hto := ENNReal.toReal_mono hfinInv hmon
    have hfinDiff : ENNReal.ofReal (Real.pi ^ 2) - (volume.prod volume) (B k) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self
    rw [ENNReal.toReal_add hfinDiff hfinDiff, ENNReal.toReal_sub_of_le hle_B ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hto
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlo invisiblePairs_le
  · have h1 : Tendsto (fun k => 2 * Real.pi ^ 2 - 2 * ((volume.prod volume) (B k)).toReal)
        atTop (𝓝 (2 * Real.pi ^ 2 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hB_tendsto)
    simpa using h1
  · have h2 : Tendsto (fun k => (volume (Reg k)).toReal ^ 2 - 2 * Real.pi ^ 2)
        atTop (𝓝 ((2 * Real.pi) ^ 2 - 2 * Real.pi ^ 2)) :=
      (tendsto_area.pow 2).sub tendsto_const_nhds
    have hval : (2 * Real.pi) ^ 2 - 2 * Real.pi ^ 2 = 2 * Real.pi ^ 2 := by ring
    rwa [hval] at h2

private theorem main_H1 : OMA.R_mo_261700_R1.H1 :=
  ⟨Reg, loop, isJordanRegion_Reg, tendsto_area, tendsto_perimeter, tendsto_invisiblePairs⟩

end

end OMA.Proof_mo_261700_R1_H1

theorem OMA.solution : OMA.R_mo_261700_R1.H1 :=
  OMA.Proof_mo_261700_R1_H1.main_H1
