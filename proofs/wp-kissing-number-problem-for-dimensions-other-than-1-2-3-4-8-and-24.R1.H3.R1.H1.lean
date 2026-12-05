import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1

-- Step wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.H3.R1.H1: hypothesis H1 of reduction wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin 7)),     (∀ i, ‖x i‖ = 1) →     (m : ℝ) ^ 2 / 84 ≤ ∑ i, ∑ j, quartic ⟪x i, x j⟫_ℝ

namespace KissingDim7H1Proof

open scoped BigOperators InnerProductSpace

private abbrev Vec := EuclideanSpace ℝ (Fin 7)

private noncomputable def delta (a b : Fin 7) : ℝ :=
  if a = b then 1 else 0

private lemma inner_eq_sum (u v : Vec) :
    ⟪u, v⟫_ℝ = ∑ a : Fin 7, u a * v a := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_comm]

private lemma sum_sq_eq_one {u : Vec} (hu : ‖u‖ = 1) :
    ∑ a : Fin 7, u a * u a = 1 := by
  rw [← inner_eq_sum, real_inner_self_eq_norm_sq, hu]
  norm_num

private lemma sum_delta_mul_right (a : Fin 7) (f : Fin 7 → ℝ) :
    ∑ b : Fin 7, delta a b * f b = f a := by
  simp [delta]

private lemma sum_delta_mul_left (b : Fin 7) (f : Fin 7 → ℝ) :
    ∑ a : Fin 7, delta a b * f a = f b := by
  simp [delta]

private noncomputable def B (u : Vec) (a b : Fin 7) : ℝ :=
  u a * u b - (1 / 7 : ℝ) * delta a b

private lemma sum_B_mul_B {u v : Vec} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ a : Fin 7, ∑ b : Fin 7, B u a b * B v a b = ⟪u, v⟫_ℝ ^ 2 - 1 / 7 := by
  have hu1 := sum_sq_eq_one hu
  have hv1 := sum_sq_eq_one hv
  have h1 : ∑ a : Fin 7, ∑ b : Fin 7, (u a * u b) * (v a * v b) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [inner_eq_sum, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, (u a * u b) * delta a b = 1 := by
    trans ∑ a : Fin 7, u a * u a
    · apply Finset.sum_congr rfl
      intro a _
      simp [delta]
    · exact hu1
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, delta a b * (v a * v b) = 1 := by
    trans ∑ a : Fin 7, v a * v a
    · apply Finset.sum_congr rfl
      intro a _
      simp [delta]
    · exact hv1
  have h4 : ∑ a : Fin 7, ∑ b : Fin 7, delta a b * delta a b = (7 : ℝ) := by
    simp [delta]
  have hexp :
      ∑ a : Fin 7, ∑ b : Fin 7, B u a b * B v a b =
        (∑ a : Fin 7, ∑ b : Fin 7, (u a * u b) * (v a * v b))
        - (1 / 7 : ℝ) * (∑ a : Fin 7, ∑ b : Fin 7, (u a * u b) * delta a b)
        - (1 / 7 : ℝ) * (∑ a : Fin 7, ∑ b : Fin 7, delta a b * (v a * v b))
        + (1 / 49 : ℝ) * (∑ a : Fin 7, ∑ b : Fin 7, delta a b * delta a b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [B]
    ring
  rw [hexp, h1, h2, h3, h4]
  ring

private noncomputable def T0 (u : Vec) (a b c d : Fin 7) : ℝ :=
  u a * u b * u c * u d

private noncomputable def T1 (u : Vec) (a b c d : Fin 7) : ℝ :=
  delta a b * u c * u d + delta a c * u b * u d + delta a d * u b * u c +
  delta b c * u a * u d + delta b d * u a * u c + delta c d * u a * u b

private noncomputable def T2 (a b c d : Fin 7) : ℝ :=
  delta a b * delta c d + delta a c * delta b d + delta a d * delta b c

private noncomputable def E (u : Vec) (a b c d : Fin 7) : ℝ :=
  T0 u a b c d - (1 / 11 : ℝ) * T1 u a b c d + (1 / 99 : ℝ) * T2 a b c d

private noncomputable def inner4 (f g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7, f a b c d * g a b c d

private lemma inner4_comm (f g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) :
    inner4 f g = inner4 g f := by
  unfold inner4
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

private lemma sum2_prod (u v : Vec) :
    ∑ a : Fin 7, ∑ b : Fin 7, u a * u b * (v a * v b) = ⟪u, v⟫_ℝ ^ 2 := by
  rw [inner_eq_sum, sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

private lemma sum4_T0_T0 (u v : Vec) :
    inner4 (T0 u) (T0 v) = ⟪u, v⟫_ℝ ^ 4 := by
  unfold inner4 T0
  have h : (∑ a : Fin 7, u a * v a) ^ 4 =
      ((∑ a : Fin 7, u a * v a) * (∑ b : Fin 7, u b * v b)) *
      ((∑ c : Fin 7, u c * v c) * (∑ d : Fin 7, u d * v d)) := by ring
  rw [inner_eq_sum, h]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

private lemma sum4_T0_T1 {u v : Vec} (hu : ‖u‖ = 1) :
    inner4 (T0 u) (T1 v) = 6 * ⟪u, v⟫_ℝ ^ 2 := by
  have hu1 := sum_sq_eq_one hu
  have huv := sum2_prod u v
  have hbase : ∀ (p q : Vec), ‖p‖ = 1 →
      ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
        (p a * p b * p c * p d) * (delta a b * q c * q d) = ⟪p, q⟫_ℝ ^ 2 := by
    intro p q hp
    have hp1 := sum_sq_eq_one hp
    have hpq := sum2_prod p q
    calc
      ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
          (p a * p b * p c * p d) * (delta a b * q c * q d)
          = ∑ a : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
              (p a * p a) * (p c * p d * (q c * q d)) := by
        apply Finset.sum_congr rfl; intro a _
        trans ∑ b : Fin 7, delta a b *
            (∑ c : Fin 7, ∑ d : Fin 7, (p a * p b) * (p c * p d * (q c * q d)))
        · apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _
          ring
        · rw [sum_delta_mul_right]
      _ = (∑ a : Fin 7, p a * p a) *
          (∑ c : Fin 7, ∑ d : Fin 7, p c * p d * (q c * q d)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        simp only [Finset.mul_sum]
      _ = ⟪p, q⟫_ℝ ^ 2 := by rw [hp1, hpq, one_mul]
  have h1 := hbase u v hu
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta a c * v b * v d) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h1]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta a d * v b * v c) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h4 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta b c * v a * v d) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h5 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta b d * v a * v c) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h3]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h6 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta c d * v a * v b) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h4]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  unfold inner4 T0 T1
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

private lemma sum4_T0_T2 {u : Vec} (hu : ‖u‖ = 1) :
    inner4 (T0 u) T2 = 3 := by
  have hu1 := sum_sq_eq_one hu
  have h1 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta a b * delta c d) = 1 := by
    calc
      _ = ∑ a : Fin 7, ∑ c : Fin 7, (u a * u a) * (u c * u c) := by
        apply Finset.sum_congr rfl; intro a _
        trans ∑ b : Fin 7, delta a b *
            (∑ c : Fin 7, ∑ d : Fin 7, delta c d * ((u a * u b) * (u c * u d)))
        · apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _
          ring
        · rw [sum_delta_mul_right]
          apply Finset.sum_congr rfl; intro c _
          rw [sum_delta_mul_right]
      _ = (∑ a : Fin 7, u a * u a) * (∑ c : Fin 7, u c * u c) := by
        rw [Finset.sum_mul_sum]
      _ = 1 := by rw [hu1]; norm_num
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta a c * delta b d) = 1 := by
    rw [← h1]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (u a * u b * u c * u d) * (delta a d * delta b c) = 1 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  unfold inner4 T0 T2
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

private lemma pair_same (u v : Vec) :
    ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta a b * v c * v d) = 7 * ⟪u, v⟫_ℝ ^ 2 := by
  have huv := sum2_prod u v
  calc
    _ = ∑ a : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7, u c * u d * (v c * v d) := by
      apply Finset.sum_congr rfl; intro a _
      trans ∑ b : Fin 7, delta a b *
          (delta a b * (∑ c : Fin 7, ∑ d : Fin 7, u c * u d * (v c * v d)))
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        ring
      · rw [sum_delta_mul_right]
        simp [delta]
    _ = ∑ _a : Fin 7, ⟪u, v⟫_ℝ ^ 2 := by
      apply Finset.sum_congr rfl; intro _ _; exact huv
    _ = 7 * ⟪u, v⟫_ℝ ^ 2 := by simp

private lemma pair_disj {u v : Vec} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta c d * v a * v b) = 1 := by
  have hu1 := sum_sq_eq_one hu
  have hv1 := sum_sq_eq_one hv
  calc
    _ = ∑ a : Fin 7, ∑ c : Fin 7, (v a * v a) * (u c * u c) := by
      apply Finset.sum_congr rfl; intro a _
      trans ∑ b : Fin 7, delta a b *
          (∑ c : Fin 7, ∑ d : Fin 7, delta c d * ((v a * v b) * (u c * u d)))
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        ring
      · rw [sum_delta_mul_right]
        apply Finset.sum_congr rfl; intro c _
        rw [sum_delta_mul_right]
    _ = (∑ a : Fin 7, v a * v a) * (∑ c : Fin 7, u c * u c) := by
      rw [Finset.sum_mul_sum]
    _ = 1 := by rw [hv1, hu1]; norm_num

private lemma pair_ovlp (u v : Vec) :
    ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta a c * v b * v d) = ⟪u, v⟫_ℝ ^ 2 := by
  have huv := sum2_prod u v
  calc
    _ = ∑ a : Fin 7, ∑ d : Fin 7, u a * u d * (v a * v d) := by
      apply Finset.sum_congr rfl; intro a _
      trans ∑ b : Fin 7, delta a b *
          (∑ c : Fin 7, delta a c * (∑ d : Fin 7, u c * u d * (v b * v d)))
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        ring
      · rw [sum_delta_mul_right, sum_delta_mul_right]
    _ = ⟪u, v⟫_ℝ ^ 2 := huv

private lemma sum4_T1_term {u v : Vec} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * T1 v a b c d = 11 * ⟪u, v⟫_ℝ ^ 2 + 1 := by
  have h1 := pair_same u v
  have h2 := pair_ovlp u v
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta a d * v b * v c) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h4 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta b c * v a * v d) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    have hsym : delta b a = delta a b := by simp [delta, eq_comm]
    rw [hsym]
  have h5 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta b d * v a * v c) = ⟪u, v⟫_ℝ ^ 2 := by
    rw [← h4]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  have h6 := pair_disj hu hv
  unfold T1
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

private lemma T1_swap12 (v : Vec) (a b c d : Fin 7) :
    T1 v b a c d = T1 v a b c d := by
  unfold T1
  have h : delta b a = delta a b := by simp [delta, eq_comm]
  rw [h]; ring

private lemma T1_swap23 (v : Vec) (a b c d : Fin 7) :
    T1 v a c b d = T1 v a b c d := by
  unfold T1
  have h : delta c b = delta b c := by simp [delta, eq_comm]
  rw [h]; ring

private lemma T1_swap34 (v : Vec) (a b c d : Fin 7) :
    T1 v a b d c = T1 v a b c d := by
  unfold T1
  have h : delta d c = delta c d := by simp [delta, eq_comm]
  rw [h]; ring

private lemma sum4_T1_T1 {u v : Vec} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner4 (T1 u) (T1 v) = 66 * ⟪u, v⟫_ℝ ^ 2 + 6 := by
  have h1 := sum4_T1_term hu hv
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a c * u b * u d) * T1 v a b c d = 11 * ⟪u, v⟫_ℝ ^ 2 + 1 := by
    rw [← h1]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T1_swap23]
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a d * u b * u c) * T1 v a b c d = 11 * ⟪u, v⟫_ℝ ^ 2 + 1 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T1_swap34]
  have h4 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta b c * u a * u d) * T1 v a b c d = 11 * ⟪u, v⟫_ℝ ^ 2 + 1 := by
    rw [← h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T1_swap12]
  have h5 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta b d * u a * u c) * T1 v a b c d = 11 * ⟪u, v⟫_ℝ ^ 2 + 1 := by
    rw [← h3]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T1_swap12]
  have h6 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta c d * u a * u b) * T1 v a b c d = 11 * ⟪u, v⟫_ℝ ^ 2 + 1 := by
    rw [← h4]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T1_swap23 v a b d c, T1_swap34 v a b c d]
  unfold inner4
  conv_lhs =>
    enter [2, a, 2, b, 2, c, 2, d]
    rw [show T1 u a b c d * T1 v a b c d =
      (delta a b * u c * u d) * T1 v a b c d +
      (delta a c * u b * u d) * T1 v a b c d +
      (delta a d * u b * u c) * T1 v a b c d +
      (delta b c * u a * u d) * T1 v a b c d +
      (delta b d * u a * u c) * T1 v a b c d +
      (delta c d * u a * u b) * T1 v a b c d by unfold T1; ring]
  simp only [Finset.sum_add_distrib]
  linarith

private lemma T2_swap12 (a b c d : Fin 7) : T2 b a c d = T2 a b c d := by
  unfold T2
  have h : delta b a = delta a b := by simp [delta, eq_comm]
  rw [h]; ring

private lemma T2_swap23 (a b c d : Fin 7) : T2 a c b d = T2 a b c d := by
  unfold T2
  have h : delta c b = delta b c := by simp [delta, eq_comm]
  rw [h]; ring

private lemma T2_swap34 (a b c d : Fin 7) : T2 a b d c = T2 a b c d := by
  unfold T2
  have h : delta d c = delta c d := by simp [delta, eq_comm]
  rw [h]; ring

private lemma sum4_T1_T2_term {u : Vec} (hu : ‖u‖ = 1) :
    ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * T2 a b c d = 9 := by
  have hu1 := sum_sq_eq_one hu
  have h1 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta a b * delta c d) = 7 := by
    calc
      _ = ∑ a : Fin 7, ∑ c : Fin 7, u c * u c := by
        apply Finset.sum_congr rfl; intro a _
        trans ∑ b : Fin 7, delta a b *
            (delta a b * (∑ c : Fin 7, ∑ d : Fin 7, delta c d * (u c * u d)))
        · apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _
          ring
        · rw [sum_delta_mul_right]
          simp only [delta, ↓reduceIte, one_mul]
          apply Finset.sum_congr rfl; intro c _
          exact sum_delta_mul_right c (fun d => u c * u d)
      _ = ∑ _a : Fin 7, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro _ _; exact hu1
      _ = 7 := by simp
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta a c * delta b d) = 1 := by
    calc
      _ = ∑ a : Fin 7, u a * u a := by
        apply Finset.sum_congr rfl; intro a _
        trans ∑ b : Fin 7, delta a b *
            (∑ c : Fin 7, delta a c * (∑ d : Fin 7, delta b d * (u c * u d)))
        · apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d _
          ring
        · rw [sum_delta_mul_right, sum_delta_mul_right, sum_delta_mul_right]
      _ = 1 := hu1
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * u c * u d) * (delta a d * delta b c) = 1 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    ring
  unfold T2
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

private lemma sum4_T1_T2 {u : Vec} (hu : ‖u‖ = 1) :
    inner4 (T1 u) T2 = 54 := by
  have h1 := sum4_T1_T2_term hu
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a c * u b * u d) * T2 a b c d = 9 := by
    rw [← h1]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap23]
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a d * u b * u c) * T2 a b c d = 9 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap34]
  have h4 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta b c * u a * u d) * T2 a b c d = 9 := by
    rw [← h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap12]
  have h5 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta b d * u a * u c) * T2 a b c d = 9 := by
    rw [← h3]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap12]
  have h6 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta c d * u a * u b) * T2 a b c d = 9 := by
    rw [← h4]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap23 a b d c, T2_swap34 a b c d]
  unfold inner4
  conv_lhs =>
    enter [2, a, 2, b, 2, c, 2, d]
    rw [show T1 u a b c d * T2 a b c d =
      (delta a b * u c * u d) * T2 a b c d +
      (delta a c * u b * u d) * T2 a b c d +
      (delta a d * u b * u c) * T2 a b c d +
      (delta b c * u a * u d) * T2 a b c d +
      (delta b d * u a * u c) * T2 a b c d +
      (delta c d * u a * u b) * T2 a b c d by unfold T1; ring]
  simp only [Finset.sum_add_distrib]
  linarith

private lemma sum4_T2_T2 : inner4 T2 T2 = 189 := by
  have hterm : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a b * delta c d) * T2 a b c d = 63 := by
    have h1 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
        (delta a b * delta c d) * (delta a b * delta c d) = 49 := by
      simp [delta]
      norm_num
    have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
        (delta a b * delta c d) * (delta a c * delta b d) = 7 := by
      calc
        _ = ∑ a : Fin 7, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro a _
          trans ∑ b : Fin 7, delta a b *
              (∑ c : Fin 7, delta a c * (∑ d : Fin 7, delta c d * delta b d))
          · apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _
            ring
          · rw [sum_delta_mul_right, sum_delta_mul_right, sum_delta_mul_right]
            simp [delta]
        _ = 7 := by simp
    have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
        (delta a b * delta c d) * (delta a d * delta b c) = 7 := by
      rw [← h2]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      have hsym : delta d c = delta c d := by simp [delta, eq_comm]
      rw [hsym]
    unfold T2
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have h2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a c * delta b d) * T2 a b c d = 63 := by
    rw [← hterm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap23]
  have h3 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
      (delta a d * delta b c) * T2 a b c d = 63 := by
    rw [← h2]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [T2_swap34]
  unfold inner4
  conv_lhs =>
    enter [2, a, 2, b, 2, c, 2, d]
    rw [show T2 a b c d * T2 a b c d =
      (delta a b * delta c d) * T2 a b c d +
      (delta a c * delta b d) * T2 a b c d +
      (delta a d * delta b c) * T2 a b c d by unfold T2; ring]
  simp only [Finset.sum_add_distrib]
  linarith

private lemma inner4_E {u v : Vec} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner4 (E u) (E v) = ⟪u, v⟫_ℝ ^ 4 - (6 / 11 : ℝ) * ⟪u, v⟫_ℝ ^ 2 + 1 / 33 := by
  have hexp :
      inner4 (E u) (E v) =
        inner4 (T0 u) (T0 v)
        - (1 / 11 : ℝ) * inner4 (T0 u) (T1 v)
        - (1 / 11 : ℝ) * inner4 (T1 u) (T0 v)
        + (1 / 99 : ℝ) * inner4 (T0 u) T2
        + (1 / 99 : ℝ) * inner4 T2 (T0 v)
        + (1 / 121 : ℝ) * inner4 (T1 u) (T1 v)
        - (1 / 1089 : ℝ) * inner4 (T1 u) T2
        - (1 / 1089 : ℝ) * inner4 T2 (T1 v)
        + (1 / 9801 : ℝ) * inner4 T2 T2 := by
    unfold inner4
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    dsimp only [E]
    ring
  rw [hexp, sum4_T0_T0, sum4_T0_T1 hu, inner4_comm (T1 u), sum4_T0_T1 hv,
    sum4_T0_T2 hu, inner4_comm T2 (T0 v), sum4_T0_T2 hv,
    sum4_T1_T1 hu hv, sum4_T1_T2 hu, inner4_comm T2 (T1 v), sum4_T1_T2 hv, sum4_T2_T2,
    real_inner_comm v u]
  ring

end KissingDim7H1Proof

open scoped BigOperators InnerProductSpace in
theorem OMA.solution : OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1.H1 := by
  open KissingDim7H1Proof in
  change ∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin 7)),
    (∀ i, ‖x i‖ = 1) →
    (m : ℝ) ^ 2 / 84 ≤ ∑ i, ∑ j, ⟪x i, x j⟫_ℝ ^ 2 * (⟪x i, x j⟫_ℝ ^ 2 - 1 / 4)
  intro m x hx
  have hP2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (⟪x i, x j⟫_ℝ ^ 2 - 1 / 7) := by
    have heq :
        (∑ i : Fin m, ∑ j : Fin m, (⟪x i, x j⟫_ℝ ^ 2 - 1 / 7)) =
          ∑ a : Fin 7, ∑ b : Fin 7, (∑ i : Fin m, B (x i) a b) ^ 2 := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, (⟪x i, x j⟫_ℝ ^ 2 - 1 / 7)
            = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin 7, ∑ b : Fin 7, B (x i) a b * B (x j) a b := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact (sum_B_mul_B (hx i) (hx j)).symm
        _ = ∑ a : Fin 7, ∑ b : Fin 7, ∑ i : Fin m, ∑ j : Fin m, B (x i) a b * B (x j) a b := by
          have swap1 : ∀ (f : Fin m → Fin m → Fin 7 → ℝ),
              (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
            intro f
            calc
              ∑ i, ∑ j, ∑ a, f i j a = ∑ i, ∑ a, ∑ j, f i j a := by
                apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
              _ = ∑ a, ∑ i, ∑ j, f i j a := Finset.sum_comm
          rw [swap1 (fun i j a => ∑ b, B (x i) a b * B (x j) a b)]
          apply Finset.sum_congr rfl; intro a _
          exact swap1 (fun i j b => B (x i) a b * B (x j) a b)
        _ = ∑ a : Fin 7, ∑ b : Fin 7, (∑ i : Fin m, B (x i) a b) ^ 2 := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [sq, Finset.sum_mul_sum]
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP4 :
      0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        (⟪x i, x j⟫_ℝ ^ 4 - (6 / 11 : ℝ) * ⟪x i, x j⟫_ℝ ^ 2 + 1 / 33) := by
    have heq :
        (∑ i : Fin m, ∑ j : Fin m,
          (⟪x i, x j⟫_ℝ ^ 4 - (6 / 11 : ℝ) * ⟪x i, x j⟫_ℝ ^ 2 + 1 / 33)) =
          ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
            (∑ i : Fin m, E (x i) a b c d) ^ 2 := by
      calc
        _ = ∑ i : Fin m, ∑ j : Fin m,
              ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
                E (x i) a b c d * E (x j) a b c d := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact (inner4_E (hx i) (hx j)).symm
        _ = ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
              ∑ i : Fin m, ∑ j : Fin m, E (x i) a b c d * E (x j) a b c d := by
          have swap1 : ∀ (f : Fin m → Fin m → Fin 7 → ℝ),
              (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
            intro f
            calc
              ∑ i, ∑ j, ∑ a, f i j a = ∑ i, ∑ a, ∑ j, f i j a := by
                apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
              _ = ∑ a, ∑ i, ∑ j, f i j a := Finset.sum_comm
          rw [swap1 (fun i j a => ∑ b, ∑ c, ∑ d, E (x i) a b c d * E (x j) a b c d)]
          apply Finset.sum_congr rfl; intro a _
          rw [swap1 (fun i j b => ∑ c, ∑ d, E (x i) a b c d * E (x j) a b c d)]
          apply Finset.sum_congr rfl; intro b _
          rw [swap1 (fun i j c => ∑ d, E (x i) a b c d * E (x j) a b c d)]
          apply Finset.sum_congr rfl; intro c _
          exact swap1 (fun i j d => E (x i) a b c d * E (x j) a b c d)
        _ = ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ d : Fin 7,
              (∑ i : Fin m, E (x i) a b c d) ^ 2 := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro d _
          rw [sq, Finset.sum_mul_sum]
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomb :
      (∑ i : Fin m, ∑ j : Fin m,
        (⟪x i, x j⟫_ℝ ^ 2 * (⟪x i, x j⟫_ℝ ^ 2 - 1 / 4))) - (m : ℝ) ^ 2 / 84 =
      (∑ i : Fin m, ∑ j : Fin m,
        (⟪x i, x j⟫_ℝ ^ 4 - (6 / 11 : ℝ) * ⟪x i, x j⟫_ℝ ^ 2 + 1 / 33)) +
      (13 / 44 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, (⟪x i, x j⟫_ℝ ^ 2 - 1 / 7)) := by
    have hm : (m : ℝ) ^ 2 / 84 = ∑ _i : Fin m, ∑ _j : Fin m, (1 / 84 : ℝ) := by
      simp [sq]
      ring
    rw [hm, Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  linarith
