import Mathlib

/-! A finite convolution identity for the embedded walk in A361190 reduction R2. -/

namespace A361190

open Finset
open scoped BigOperators

abbrev Site := ℕ × ℕ

noncomputable def stepWeight (x y : Site) : ℝ :=
  if x.1 ≤ y.1 + 1 ∧ y.2 ≤ x.2 + 2 then
    let u := y.1 + 1 - x.1
    let l := x.2 + 2 - y.2
    ((u + l).choose u : ℝ) / (4 : ℝ)^(u + 1) / (2 : ℝ)^l
  else 0

def box (a b : ℕ) : Finset Site := (range a) ×ˢ (range b)

theorem mem_box {x : Site} {a b : ℕ} :
    x ∈ box a b ↔ x.1 < a ∧ x.2 < b := by
  simp [box, mem_product]

theorem box_mono {a b c d : ℕ} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    box a b ⊆ box c d := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨hx₁.trans_le h₁, hx₂.trans_le h₂⟩

noncomputable def kernel : ℕ → Site → Site → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y =>
    ∑ z ∈ box (y.1 + t + 1) (x.2 + 3), stepWeight x z * kernel t z y

theorem stepWeight_zero {x y : Site} (h : y.1 + 1 < x.1 ∨ x.2 + 2 < y.2) :
    stepWeight x y = 0 := by
  rw [stepWeight, if_neg]
  omega

theorem stepWeight_nonneg (x y : Site) : 0 ≤ stepWeight x y := by
  unfold stepWeight
  split <;> positivity

theorem kernel_nonneg (n : ℕ) (x y : Site) : 0 ≤ kernel n x y := by
  induction n generalizing x with
  | zero => simp only [kernel]; split <;> norm_num
  | succ n ih =>
    exact sum_nonneg fun z _ => mul_nonneg (stepWeight_nonneg x z) (ih z)

variable (S : Finset Site)

noncomputable def partialKernel : ℕ → Site → Site → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z ∈ S, stepWeight x z * partialKernel t z y

theorem partial_support {n : ℕ} {x y : Site}
    (h : y.1 + n < x.1 ∨ x.2 + 2*n < y.2) : partialKernel S n x y = 0 := by
  induction n generalizing x y with
  | zero =>
    rw [partialKernel, if_neg]
    rintro rfl
    omega
  | succ n ih =>
    rw [partialKernel]
    apply sum_eq_zero
    intro z _
    by_cases hz : z.1 + 1 < x.1 ∨ x.2 + 2 < z.2
    · rw [stepWeight_zero hz, zero_mul]
    · rw [ih (x := z) (y := y) (by omega), mul_zero]

theorem partial_agrees {n : ℕ} {x y : Site}
    (hS : box (y.1 + n + 1) (x.2 + 2*n + 1) ⊆ S) :
    partialKernel S n x y = kernel n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [partialKernel, kernel]
    have hbox : box (y.1 + n + 1) (x.2 + 3) ⊆ S :=
      (box_mono (by omega) (by omega)).trans hS
    calc
      (∑ z ∈ S, stepWeight x z * partialKernel S n z y) =
          ∑ z ∈ box (y.1 + n + 1) (x.2 + 3),
            stepWeight x z * partialKernel S n z y := by
        symm
        apply sum_subset hbox
        intro z _ hz
        have hz' : ¬ (z.1 < y.1 + n + 1 ∧ z.2 < x.2 + 3) := fun h =>
          hz (mem_box.mpr h)
        by_cases hz₂ : x.2 + 2 < z.2
        · rw [stepWeight_zero (Or.inr hz₂), zero_mul]
        · rw [partial_support S (Or.inl (by omega)), mul_zero]
      _ = _ := by
        apply sum_congr rfl
        intro z hz
        have hz₂ := (mem_box.mp hz).2
        rw [ih ((box_mono (by omega) (by omega)).trans hS)]

theorem partial_add {x y : Site} (hx : x ∈ S) (n m : ℕ) :
    partialKernel S (n + m) x y =
      ∑ z ∈ S, partialKernel S n x z * partialKernel S m z y := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_add]
    simp only [partialKernel, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · exact fun h => (h hx).elim
  | succ n ih =>
    rw [Nat.succ_add, partialKernel]
    calc
      _ = ∑ u ∈ S, ∑ z ∈ S,
          stepWeight x u * (partialKernel S n u z * partialKernel S m z y) := by
        apply sum_congr rfl
        intro u hu
        rw [ih hu, mul_sum]
      _ = _ := by
        simp_rw [partialKernel.eq_2, sum_mul, mul_assoc]
        exact sum_comm

/-- The transition weights are the same as the rectangular recurrence in R2. -/
theorem kernel_succ (n : ℕ) (x y : Site) :
    kernel (n + 1) x y =
      ∑ i ∈ range (y.1 + n + 1), ∑ j ∈ range (x.2 + 3),
        stepWeight x (i,j) * kernel n (i,j) y := by
  rw [kernel, box, sum_product]


theorem partial_nonneg (n : ℕ) (x y : Site) : 0 ≤ partialKernel S n x y := by
  induction n generalizing x with
  | zero => simp only [partialKernel]; split <;> norm_num
  | succ n ih =>
    exact sum_nonneg fun z _ => mul_nonneg (stepWeight_nonneg x z) (ih z)

theorem partial_one {x y : Site} (hy : y ∈ S) :
    partialKernel S 1 x y = stepWeight x y := by
  simp only [partialKernel, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ h
    simp [h]
  · exact fun h => (h hy).elim

/-- The paths entering on the horizontal axis and exiting on the vertical axis
are included in the return kernel after adding one step at each end. -/
theorem boundary_mass_le_return (R T n : ℕ) :
    (∑ r ∈ range R, ∑ s ∈ range T,
      stepWeight (0,0) (r,0) * kernel n (r,0) (0,s) *
        stepWeight (0,s) (0,0)) ≤ kernel (n+2) (0,0) (0,0) := by
  let B := box (R+n+3) (T+2*n+5)
  have hO : (0,0) ∈ B := mem_box.mpr ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩
  have hR : box R 1 ⊆ B := box_mono (by omega) (by omega)
  have hT : box 1 T ⊆ B := box_mono (by omega) (by omega)
  have hreturn : partialKernel B (n+2) (0,0) (0,0) = kernel (n+2) (0,0) (0,0) :=
    partial_agrees B (box_mono (by simp) (by simp; omega))
  rw [← hreturn, show n+2 = 1+(n+1) by omega, partial_add B hO]
  have hcombine (z : Site) (hz : z ∈ B) :
      partialKernel B 1 (0,0) z * partialKernel B (n+1) z (0,0) =
        ∑ w ∈ B, stepWeight (0,0) z * partialKernel B n z w * stepWeight w (0,0) := by
    rw [partial_add B hz n 1, partial_one B hz, mul_sum]
    apply sum_congr rfl
    intro w _
    rw [partial_one B hO, mul_assoc]
  calc
    _ = ∑ z ∈ box R 1, ∑ w ∈ box 1 T,
        stepWeight (0,0) z * partialKernel B n z w * stepWeight w (0,0) := by
      simp only [box, sum_product, sum_range_one]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      have hb : box (0 + n + 1) (0 + 2*n + 1) ⊆ B :=
        box_mono (by omega) (by omega)
      rw [partial_agrees B (x := (r,0)) (y := (0,s)) hb]
    _ ≤ ∑ z ∈ box R 1, ∑ w ∈ B,
        stepWeight (0,0) z * partialKernel B n z w * stepWeight w (0,0) := by
      apply sum_le_sum
      intro z _
      exact sum_le_sum_of_subset_of_nonneg hT fun w _ _ =>
        mul_nonneg (mul_nonneg (stepWeight_nonneg _ _) (partial_nonneg B _ _ _))
          (stepWeight_nonneg _ _)
    _ ≤ ∑ z ∈ B, ∑ w ∈ B,
        stepWeight (0,0) z * partialKernel B n z w * stepWeight w (0,0) := by
      exact sum_le_sum_of_subset_of_nonneg hR fun z _ _ => sum_nonneg fun w _ =>
        mul_nonneg (mul_nonneg (stepWeight_nonneg _ _) (partial_nonneg B _ _ _))
          (stepWeight_nonneg _ _)
    _ = _ := by
      exact sum_congr rfl fun z hz => (hcombine z hz).symm

end A361190

#print axioms A361190.boundary_mass_le_return
