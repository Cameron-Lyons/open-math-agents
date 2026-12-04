import OMAReductions.R_Bugeaud61_problem_10_61_R1_H1_R1

/-!
# Uniform integer approximation for `8 ≤ m < 100` in Bugeaud Problem 10.61 (step R1.H1.R1.H2)

Adapts the trace-splitting decomposition of `reductions/Bugeaud61.problem_10_61.R1.lean`
(by `@alexbesp18`). For any root `a > 2` of `a ^ 3 = m * a ^ 2 + 1` with `m ≥ 8`, we have
`a > 8` (`a⁻¹ ≤ 1 / 8`). Keeping track of the signs of the first five shadow errors
(`j = 0, 1` positive with sum `≤ 1 / 4`, `j = 2, 3` nonpositive with sum `≥ -147 / 512`,
`j = 4` in `[0, 133 / 4096]`) and bounding the tail `j ≥ 5` geometrically by `11 / 320`
yields `|x * a ^ N - z| ≤ 11 / 24` for every `x ∈ pisotCantorSet a` and every `N : ℕ`.
-/

namespace Bugeaud61MediumCubic

open Bugeaud61 Finset

private def digit (ε : ℕ → Bool) (j : ℕ) : ℝ := if ε j then 1 else 0

private lemma digit_bounds (ε : ℕ → Bool) (j : ℕ) : 0 ≤ digit ε j ∧ digit ε j ≤ 1 := by
  unfold digit
  split <;> constructor <;> norm_num

private lemma digit_mul_le (ε : ℕ → Bool) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    digit ε j * x ≤ x := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (digit_bounds ε j).2 hx

private lemma digit_series_summable {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    Summable (fun k => digit ε k * α⁻¹ ^ (k + 1)) := by
  have summable : Summable (fun k : ℕ => α⁻¹ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hα))
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (digit_bounds ε n).1 (by positivity))
    (fun n => digit_mul_le ε n (by positivity)) summable

private lemma cantor_bounds {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    0 ≤ cantorPoint α ε ∧ cantorPoint α ε ≤ 1 := by
  have ha : 0 < α := by linarith
  have hr : 0 ≤ α⁻¹ := by positivity
  have hr' : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have summable : Summable (fun k : ℕ => α⁻¹ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr')
  have htail : (∑' k : ℕ, α⁻¹ ^ (k + 1)) = (α - 1)⁻¹ := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hr hr']
    field_simp [ha.ne', show α - 1 ≠ 0 by linarith, show 1 - α⁻¹ ≠ 0 by linarith]
  have hsum := (digit_series_summable hα ε).tsum_le_tsum
    (fun n => digit_mul_le ε n (by positivity)) summable
  change 0 ≤ (α - 1) * (∑' k, digit ε k * α⁻¹ ^ (k + 1)) ∧
    (α - 1) * (∑' k, digit ε k * α⁻¹ ^ (k + 1)) ≤ 1
  refine ⟨mul_nonneg (sub_nonneg.mpr hα.le) (tsum_nonneg fun n =>
    mul_nonneg (digit_bounds ε n).1 (by positivity)), ?_⟩
  rw [htail] at hsum
  simpa [mul_inv_cancel₀ (show α - 1 ≠ 0 by linarith)] using
    mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hα.le)

private lemma cantor_shift {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    cantorPoint α ε * α = digit ε 0 * (α - 1) + cantorPoint α (fun j => ε (j + 1)) := by
  have ha : α ≠ 0 := by linarith
  let f (j : ℕ) := digit ε j * α⁻¹ ^ (j + 1)
  have hf : Summable f := digit_series_summable hα ε
  have hsplit : (∑' j, f j) = f 0 + (∑' j, f (j + 1)) := by
    simpa only [sum_range_one] using (hf.sum_add_tsum_nat_add 1).symm
  change (α - 1) * (∑' j, f j) * α = _
  rw [hsplit, mul_assoc, add_mul, mul_add, ← tsum_mul_right]
  have hterm (k : ℕ) : f (k + 1) * α = digit (fun j => ε (j + 1)) k * α⁻¹ ^ (k + 1) := by
    unfold f digit
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]
    calc
      _ = ((if ε (k + 1) then (1 : ℝ) else 0) * α⁻¹ ^ (k + 1)) * (α⁻¹ * α) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ha, mul_one]
  simp_rw [hterm]
  change (α - 1) * (f 0 * α) + cantorPoint α (fun j => ε (j + 1)) = _
  simp only [f, Nat.zero_add, pow_one, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  ring

private lemma tail_integer {α : ℝ} (hα : 1 < α) (ε : ℕ → Bool) :
    ∃ z : ℤ, |cantorPoint α ε - (z : ℝ)| ≤ α⁻¹ := by
  have ha : 0 < α := by linarith
  have h := cantor_shift hα ε
  have hb := cantor_bounds hα ε
  have hs := cantor_bounds hα (fun j => ε (j + 1))
  cases he : ε 0
  · refine ⟨0, ?_⟩
    simp [digit, he] at h
    simp only [Int.cast_zero, sub_zero, abs_of_nonneg hb.1, ← one_div]
    exact (le_div_iff₀ ha).2 (by linarith [hs.2])
  · refine ⟨1, ?_⟩
    simp [digit, he] at h
    simp only [Int.cast_one, abs_of_nonpos (sub_nonpos.mpr hb.2), ← one_div]
    apply (le_div_iff₀ ha).2
    rw [neg_sub, sub_mul, one_mul]
    linarith [hs.1]

private def traceInt (m : ℕ) : ℕ → ℤ
  | 0 => 3
  | 1 => m
  | 2 => (m : ℤ) ^ 2
  | n + 3 => (m : ℤ) * traceInt m (n + 2) + traceInt m n

private noncomputable def correction (α : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => -(α⁻¹ ^ 2)
  | n + 2 => -(α⁻¹ ^ 2) * correction α (n + 1) - α⁻¹ * correction α n

private lemma root_diff {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) : α - (m : ℝ) = α⁻¹ ^ 2 := by
  rw [inv_pow, ← one_div, eq_div_iff (pow_ne_zero _ ha)]
  nlinarith only [hroot]

private lemma correction_cubic {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hd : α - (m : ℝ) = α⁻¹ ^ 2) (n : ℕ) :
    correction α (n + 3) = (m : ℝ) * correction α (n + 2) + correction α n := by
  have hib : α * α⁻¹ = 1 := mul_inv_cancel₀ ha
  have hic : α * α⁻¹ ^ 2 = α⁻¹ := by
    calc _ = (α * α⁻¹) * α⁻¹ := by ring
         _ = _ := by rw [hib, one_mul]
  have hmul : α * correction α (n + 2) =
      -α⁻¹ * correction α (n + 1) - correction α n := by
    change α * (-(α⁻¹ ^ 2) * correction α (n + 1) - α⁻¹ * correction α n) = _
    calc
      _ = -(α * α⁻¹ ^ 2) * correction α (n + 1) - (α * α⁻¹) * correction α n := by ring
      _ = _ := by rw [hic, hib, one_mul]
  change -(α⁻¹ ^ 2) * correction α (n + 2) - α⁻¹ * correction α (n + 1) = _
  rw [show (m : ℝ) = α - α⁻¹ ^ 2 by linarith only [hd]]
  linear_combination -hmul

private lemma trace_identity {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (n : ℕ) :
    (traceInt m n : ℝ) = α ^ n + correction α n := by
  have hd := root_diff ha hroot
  have hib : α * α⁻¹ = 1 := mul_inv_cancel₀ ha
  have hic : α * α⁻¹ ^ 2 = α⁻¹ := by
    calc _ = (α * α⁻¹) * α⁻¹ := by ring
         _ = _ := by rw [hib, one_mul]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [traceInt, correction]
    | 1 => simp only [traceInt, correction, Int.cast_natCast, pow_one]; linarith only [hd]
    | 2 =>
      simp only [traceInt, correction, Int.cast_pow, Int.cast_natCast]
      rw [show (m : ℝ) = α - α⁻¹ ^ 2 by linarith only [hd]]
      linear_combination -2 * hic
    | n + 3 =>
      have hp : α ^ (n + 3) = (m : ℝ) * α ^ (n + 2) + α ^ n := by
        rw [pow_add α n 3, hroot, pow_add α n 2]
        ring
      rw [traceInt, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ih (n + 2) (by omega), ih n (by omega), hp, correction_cubic ha hd]
      ring

private def coefficientInt (m : ℕ) : ℕ → ℤ
  | 0 => (m : ℤ) - 1
  | n + 1 => traceInt m (n + 2) - traceInt m (n + 1)

private noncomputable def shadowErr (m : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (α - 1) * α ^ j - (coefficientInt m j : ℝ)

private lemma exact_shadow {m : ℕ} {α : ℝ} (ha : 1 < α) (n : ℕ) (ε : ℕ → Bool) :
    ∃ z : ℤ, cantorPoint α ε * α ^ n = (z : ℝ) + cantorPoint α (fun j => ε (j + n)) +
      ∑ j ∈ range n, digit ε (n - (j + 1)) * shadowErr m α j := by
  induction n generalizing ε with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    let shifted := fun j => ε (j + 1)
    obtain ⟨z, hz⟩ := ih shifted
    let D : ℤ := if ε 0 then coefficientInt m n else 0
    refine ⟨z + D, ?_⟩
    have hd : (D : ℝ) = digit ε 0 * (coefficientInt m n : ℝ) := by
      cases h : ε 0 <;> simp [D, digit, h]
    have ht : (fun j => shifted (j + n)) = fun j => ε (j + (n + 1)) := by
      funext j
      simp [shifted, Nat.add_assoc]
    rw [ht] at hz
    have hform : cantorPoint α ε * α ^ (n + 1) =
        digit ε 0 * ((α - 1) * α ^ n) + cantorPoint α shifted * α ^ n := by
      calc
        _ = (cantorPoint α ε * α) * α ^ n := by rw [pow_succ]; ring
        _ = _ := by rw [cantor_shift ha, add_mul, mul_assoc]
    have hindex : (∑ j ∈ range n, digit shifted (n - (j + 1)) * shadowErr m α j) =
        ∑ j ∈ range n, digit ε (n + 1 - (j + 1)) * shadowErr m α j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hidx : n - (j + 1) + 1 = n + 1 - (j + 1) := by omega
      simp only [digit, shifted, hidx]
    rw [hindex] at hz
    rw [hform, hz, Int.cast_add, hd, sum_range_succ, Nat.sub_self]
    unfold shadowErr
    ring

private lemma shadowErr_zero {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) : shadowErr m α 0 = α⁻¹ ^ 2 := by
  have hd := root_diff ha hroot
  simp only [shadowErr, coefficientInt, pow_zero, mul_one, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  linarith only [hd]

private lemma shadowErr_succ {m : ℕ} {α : ℝ} (ha : α ≠ 0)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (j : ℕ) :
    shadowErr m α (j + 1) = correction α (j + 1) - correction α (j + 2) := by
  simp only [shadowErr, coefficientInt, Int.cast_sub, trace_identity ha hroot]
  rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
  ring

private lemma r_pow_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr8 : r ≤ 1 / 8) (k : ℕ) :
    0 ≤ r ^ k ∧ r ^ k ≤ (1 / 8 : ℝ) ^ k :=
  ⟨pow_nonneg hr0 k, pow_le_pow_left₀ hr0 hr8 k⟩

private lemma unit_mul_nonneg_le {d x u : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hx0 : 0 ≤ x) (hxu : x ≤ u) : 0 ≤ d * x ∧ d * x ≤ u :=
  ⟨mul_nonneg hd0 hx0, (mul_le_of_le_one_left hx0 hd1).trans hxu⟩

private lemma unit_mul_nonpos_ge {d x l : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hxl : l ≤ x) (hx0 : x ≤ 0) : l ≤ d * x ∧ d * x ≤ 0 := by
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hd0 hx0⟩
  have h := mul_le_of_le_one_left (neg_nonneg.mpr hx0) hd1
  linarith only [h, hxl]

private lemma correction_tail_bound {α : ℝ} (hr0 : 0 ≤ α⁻¹) (hr8 : α⁻¹ ≤ 1 / 8) (k : ℕ) :
    |correction α (k + 5)| ≤ (1 / 64 : ℝ) * (3 / 8 : ℝ) ^ k := by
  set r := α⁻¹
  have p2 := r_pow_bounds hr0 hr8 2
  have p3 := r_pow_bounds hr0 hr8 3
  have p4 := r_pow_bounds hr0 hr8 4
  have p5 := r_pow_bounds hr0 hr8 5
  have p6 := r_pow_bounds hr0 hr8 6
  have p7 := r_pow_bounds hr0 hr8 7
  have p8 := r_pow_bounds hr0 hr8 8
  have p9 := r_pow_bounds hr0 hr8 9
  have p10 := r_pow_bounds hr0 hr8 10
  have p11 := r_pow_bounds hr0 hr8 11
  have p12 := r_pow_bounds hr0 hr8 12
  have hcoef : r ^ 2 * (3 / 8 : ℝ) + r ≤ (3 / 8 : ℝ) ^ 2 := by linarith [hr8, p2.2]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have hc5 : correction α 5 = -5 * r ^ 4 + 5 * r ^ 7 - r ^ 10 := by
        simp only [correction, r]
        ring
      rw [hc5, pow_zero, mul_one]
      exact abs_le.mpr ⟨by linarith [p4.2, p7.1, p10.2], by linarith [p4.1, p7.2, p10.1]⟩
    | 1 =>
      have hc6 : correction α 6 = -2 * r ^ 3 + 9 * r ^ 6 - 6 * r ^ 9 + r ^ 12 := by
        simp only [correction, r]
        ring
      rw [hc6, pow_one]
      exact abs_le.mpr ⟨by linarith [p3.2, p6.1, p9.2, p12.1], by linarith [p3.1, p6.2, p9.1, p12.2]⟩
    | k + 2 =>
      have hstep : correction α (k + 7) = -r ^ 2 * correction α (k + 6) - r * correction α (k + 5) := rfl
      rw [hstep]
      calc _
          ≤ |-r ^ 2 * correction α (k + 6)| + |r * correction α (k + 5)| := abs_sub _ _
        _ = r ^ 2 * |correction α (k + 6)| + r * |correction α (k + 5)| := by
            rw [abs_mul, abs_neg, abs_of_nonneg p2.1, abs_mul, abs_of_nonneg hr0]
        _ ≤ r ^ 2 * ((1 / 64 : ℝ) * (3 / 8 : ℝ) ^ (k + 1)) +
              r * ((1 / 64 : ℝ) * (3 / 8 : ℝ) ^ k) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (k + 1) (by omega)) p2.1)
              (mul_le_mul_of_nonneg_left (ih k (by omega)) hr0)
        _ = ((1 / 64 : ℝ) * (3 / 8 : ℝ) ^ k) * (r ^ 2 * (3 / 8 : ℝ) + r) := by
            rw [pow_succ]; ring
        _ ≤ ((1 / 64 : ℝ) * (3 / 8 : ℝ) ^ k) * (3 / 8 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = (1 / 64 : ℝ) * (3 / 8 : ℝ) ^ (k + 2) := by rw [pow_add]; ring

private lemma sum_shadow_bounds {m : ℕ} {α : ℝ} (ha8 : 8 ≤ α)
    (hroot : α ^ 3 = (m : ℝ) * α ^ 2 + 1) (n : ℕ) (ε : ℕ → Bool) :
    -(295 / 1024 + 11 / 320 : ℝ) ≤ ∑ j ∈ range n, digit ε (n - (j + 1)) * shadowErr m α j ∧
      (∑ j ∈ range n, digit ε (n - (j + 1)) * shadowErr m α j) ≤
        1 / 4 + 134 / 4096 + 11 / 320 := by
  have ha0 : α ≠ 0 := by linarith
  set r := α⁻¹
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr8 : r ≤ 1 / 8 := by
    dsimp [r]
    rw [← one_div α]
    exact one_div_le_one_div_of_le (by norm_num) ha8
  have p2 := r_pow_bounds hr0 hr8 2
  have p3 := r_pow_bounds hr0 hr8 3
  have p4 := r_pow_bounds hr0 hr8 4
  have p5 := r_pow_bounds hr0 hr8 5
  have p6 := r_pow_bounds hr0 hr8 6
  have p7 := r_pow_bounds hr0 hr8 7
  have p8 := r_pow_bounds hr0 hr8 8
  have p10 := r_pow_bounds hr0 hr8 10
  let v (j : ℕ) : ℝ := if j < n then digit ε (n - (j + 1)) * shadowErr m α j else 0
  have hv_d (j : ℕ) : ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ v j = d * shadowErr m α j := by
    by_cases hj : j < n
    · refine ⟨digit ε (n - (j + 1)), (digit_bounds ε _).1, (digit_bounds ε _).2, ?_⟩
      simp [v, hj]
    · exact ⟨0, le_rfl, zero_le_one, by simp [v, hj]⟩
  have hsum_eq : (∑ j ∈ range n, digit ε (n - (j + 1)) * shadowErr m α j) =
      ∑ j ∈ range (5 + n), v j := by
    trans ∑ j ∈ range n, v j
    · apply sum_congr rfl
      intro j hj
      simp [v, mem_range.mp hj]
    · apply sum_subset (range_mono (by omega : n ≤ 5 + n))
      intro j _ hnot
      have hj : ¬ j < n := fun h => hnot (mem_range.mpr h)
      simp [v, hj]
  rw [hsum_eq, sum_range_add]
  have he0 : shadowErr m α 0 = r ^ 2 := shadowErr_zero ha0 hroot
  have he1 : shadowErr m α 1 = 2 * r - r ^ 2 - r ^ 4 := by
    rw [shadowErr_succ ha0 hroot 0]
    simp only [correction, r]
    ring
  have he2 : shadowErr m α 2 = -2 * r - 3 * r ^ 3 + r ^ 4 + r ^ 6 := by
    rw [shadowErr_succ ha0 hroot 1]
    simp only [correction, r]
    ring
  have he3 : shadowErr m α 3 = -2 * r ^ 2 + 3 * r ^ 3 + 4 * r ^ 5 - r ^ 6 - r ^ 8 := by
    rw [shadowErr_succ ha0 hroot 2]
    simp only [correction, r]
    ring
  have he4 : shadowErr m α 4 = 2 * r ^ 2 + 5 * r ^ 4 - 4 * r ^ 5 - 5 * r ^ 7 + r ^ 8 + r ^ 10 := by
    rw [shadowErr_succ ha0 hroot 3]
    simp only [correction, r]
    ring
  have hr4_le : r ^ 4 ≤ (1 / 512 : ℝ) * r := by
    calc r ^ 4 = r ^ 3 * r := by ring
      _ ≤ (1 / 8 : ℝ) ^ 3 * r := mul_le_mul_of_nonneg_right p3.2 hr0
      _ = (1 / 512 : ℝ) * r := by ring
  have hr6_le_r3 : r ^ 6 ≤ (1 / 512 : ℝ) * r ^ 3 := by
    calc r ^ 6 = r ^ 3 * r ^ 3 := by ring
      _ ≤ (1 / 8 : ℝ) ^ 3 * r ^ 3 := mul_le_mul_of_nonneg_right p3.2 p3.1
      _ = (1 / 512 : ℝ) * r ^ 3 := by ring
  have hr5_le_r2 : r ^ 5 ≤ (1 / 512 : ℝ) * r ^ 2 := by
    calc r ^ 5 = r ^ 3 * r ^ 2 := by ring
      _ ≤ (1 / 8 : ℝ) ^ 3 * r ^ 2 := mul_le_mul_of_nonneg_right p3.2 p2.1
      _ = (1 / 512 : ℝ) * r ^ 2 := by ring
  have hr7_le_r4 : r ^ 7 ≤ (1 / 512 : ℝ) * r ^ 4 := by
    calc r ^ 7 = r ^ 3 * r ^ 4 := by ring
      _ ≤ (1 / 8 : ℝ) ^ 3 * r ^ 4 := mul_le_mul_of_nonneg_right p3.2 p4.1
      _ = (1 / 512 : ℝ) * r ^ 4 := by ring
  have hs0 : 0 ≤ shadowErr m α 0 := by rw [he0]; exact p2.1
  have hs1 : 0 ≤ shadowErr m α 1 := by
    rw [he1]
    have hr2_le : r ^ 2 ≤ (1 / 8 : ℝ) * r := by
      calc r ^ 2 = r * r := by ring
        _ ≤ (1 / 8 : ℝ) * r := mul_le_mul_of_nonneg_right hr8 hr0
    linarith only [hr0, hr2_le, hr4_le]
  have hs01 : shadowErr m α 0 + shadowErr m α 1 ≤ 1 / 4 := by
    rw [he0, he1]
    linarith only [hr8, p4.1]
  have hs2 : -(131 / 512 : ℝ) ≤ shadowErr m α 2 ∧ shadowErr m α 2 ≤ 0 := by
    rw [he2]
    have hr4_r3 : r ^ 4 ≤ (1 / 8 : ℝ) * r ^ 3 := by
      calc r ^ 4 = r * r ^ 3 := by ring
        _ ≤ (1 / 8 : ℝ) * r ^ 3 := mul_le_mul_of_nonneg_right hr8 p3.1
    exact ⟨by linarith only [hr8, p3.2, p4.1, p6.1],
           by linarith only [hr0, p3.1, hr4_r3, hr6_le_r3]⟩
  have hs3 : -(33 / 1024 : ℝ) ≤ shadowErr m α 3 ∧ shadowErr m α 3 ≤ 0 := by
    rw [he3]
    have hr3_r2 : r ^ 3 ≤ (1 / 8 : ℝ) * r ^ 2 := by
      calc r ^ 3 = r * r ^ 2 := by ring
        _ ≤ (1 / 8 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right hr8 p2.1
    exact ⟨by linarith only [p2.2, p3.1, p5.1, p6.2, p8.2],
           by linarith only [p2.1, hr3_r2, hr5_le_r2, p6.1, p8.1]⟩
  have hs4 : 0 ≤ shadowErr m α 4 ∧ shadowErr m α 4 ≤ 134 / 4096 := by
    rw [he4]
    exact ⟨by linarith only [p2.1, p4.1, hr5_le_r2, hr7_le_r4, p8.1, p10.1],
           by linarith only [p2.2, p4.2, p5.1, p7.1, p8.2, p10.2]⟩
  obtain ⟨d0, hd00, hd01, hv0⟩ := hv_d 0
  obtain ⟨d1, hd10, hd11, hv1⟩ := hv_d 1
  obtain ⟨d2, hd20, hd21, hv2⟩ := hv_d 2
  obtain ⟨d3, hd30, hd31, hv3⟩ := hv_d 3
  obtain ⟨d4, hd40, hd41, hv4⟩ := hv_d 4
  have hhead_eq : ∑ j ∈ range 5, v j = v 0 + v 1 + v 2 + v 3 + v 4 := by
    simp [sum_range_succ]
  have hv0_b := unit_mul_nonneg_le hd00 hd01 hs0 (le_refl _)
  have hv1_b := unit_mul_nonneg_le hd10 hd11 hs1 (le_refl _)
  have hv01 : 0 ≤ v 0 + v 1 ∧ v 0 + v 1 ≤ 1 / 4 := by
    rw [hv0, hv1]
    exact ⟨add_nonneg hv0_b.1 hv1_b.1, (add_le_add hv0_b.2 hv1_b.2).trans hs01⟩
  have hv2_b : -(131 / 512 : ℝ) ≤ v 2 ∧ v 2 ≤ 0 := by
    rw [hv2]
    exact unit_mul_nonpos_ge hd20 hd21 hs2.1 hs2.2
  have hv3_b : -(33 / 1024 : ℝ) ≤ v 3 ∧ v 3 ≤ 0 := by
    rw [hv3]
    exact unit_mul_nonpos_ge hd30 hd31 hs3.1 hs3.2
  have hv4_b : 0 ≤ v 4 ∧ v 4 ≤ 134 / 4096 := by
    rw [hv4]
    exact unit_mul_nonneg_le hd40 hd41 hs4.1 hs4.2
  let q : ℝ := 3 / 8
  have htail_abs : |∑ k ∈ range n, v (5 + k)| ≤ 11 / 320 := by
    calc |∑ k ∈ range n, v (5 + k)|
        ≤ ∑ k ∈ range n, |v (5 + k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range n, ((1 / 64 : ℝ) * (1 + q)) * q ^ k := by
          apply sum_le_sum
          intro k _
          obtain ⟨dk, hdk0, hdk1, hvk⟩ := hv_d (5 + k)
          rw [hvk, abs_mul, abs_of_nonneg hdk0]
          have herr : |shadowErr m α (5 + k)| ≤ ((1 / 64 : ℝ) * (1 + q)) * q ^ k := by
            rw [show 5 + k = (k + 4) + 1 by omega, shadowErr_succ ha0 hroot (k + 4)]
            have htri : |correction α (k + 5) - correction α (k + 6)| ≤
                |correction α (k + 5)| + |correction α (k + 6)| := by
              simpa only [← sub_eq_add_neg, abs_neg] using
                abs_add_le (correction α (k + 5)) (-correction α (k + 6))
            refine htri.trans ((add_le_add (correction_tail_bound hr0 hr8 k)
              (correction_tail_bound hr0 hr8 (k + 1))).trans_eq ?_)
            dsimp [q]
            rw [pow_succ]
            ring
          exact (mul_le_of_le_one_left (abs_nonneg _) hdk1).trans herr
      _ ≤ 11 / 320 := by
          have hgeo := hasSum_geometric_of_lt_one (show 0 ≤ q by norm_num [q]) (show q < 1 by norm_num [q])
          have hg := hgeo.mul_left ((1 / 64 : ℝ) * (1 + q))
          exact (hg.summable.sum_le_tsum _ (fun k _ => by positivity)).trans
            (by rw [hg.tsum_eq]; norm_num [q])
  obtain ⟨htl, htu⟩ := abs_le.mp htail_abs
  rw [hhead_eq]
  exact ⟨by linarith only [hv01.1, hv2_b.1, hv3_b.1, hv4_b.1, htl],
         by linarith only [hv01.2, hv2_b.2, hv3_b.2, hv4_b.2, htu]⟩

end Bugeaud61MediumCubic

theorem OMA.solution : OMA.R_Bugeaud61_problem_10_61_R1_H1_R1.H2 := by
  intro m a hm8 _ ha2 hroot x hx n
  obtain ⟨ε, rfl⟩ := hx
  have hmR : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have ha8 : 8 ≤ a := by
    have ha2pos : 0 < a ^ 2 := by positivity
    nlinarith
  have ha1 : 1 < a := by linarith
  obtain ⟨z1, hz1⟩ := Bugeaud61MediumCubic.exact_shadow (m := m) ha1 (n + 1) ε
  obtain ⟨z2, hz2⟩ := Bugeaud61MediumCubic.tail_integer ha1 (fun j => ε (j + (n + 1)))
  have hr8 : a⁻¹ ≤ 1 / 8 := by
    rw [← one_div a]
    exact one_div_le_one_div_of_le (by norm_num) ha8
  have htail := abs_le.mp (hz2.trans hr8)
  have hshad := Bugeaud61MediumCubic.sum_shadow_bounds ha8 hroot (n + 1) ε
  refine ⟨z1 + z2, ?_⟩
  rw [hz1, Int.cast_add]
  have heq : (z1 : ℝ) + Bugeaud61.cantorPoint a (fun j => ε (j + (n + 1))) +
      (∑ j ∈ Finset.range (n + 1),
        Bugeaud61MediumCubic.digit ε (n + 1 - (j + 1)) * Bugeaud61MediumCubic.shadowErr m a j) -
      ((z1 : ℝ) + (z2 : ℝ)) =
      (Bugeaud61.cantorPoint a (fun j => ε (j + (n + 1))) - (z2 : ℝ)) +
      (∑ j ∈ Finset.range (n + 1),
        Bugeaud61MediumCubic.digit ε (n + 1 - (j + 1)) * Bugeaud61MediumCubic.shadowErr m a j) := by
    ring
  rw [heq]
  exact abs_le.mpr ⟨by linarith [htail.1, hshad.1], by linarith [htail.2, hshad.2]⟩
