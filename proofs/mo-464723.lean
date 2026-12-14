import OMAStatements.S_mo_464723
import Mathlib

namespace OMA.S_mo_464723

theorem mk_step {x y z : ℝ} (hy : 2 < y) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y) := by
  have key : (y - 2) * (x * z - y - 2) = (x - z) ^ 2 + 4 := by linear_combination -h
  refine ⟨?_, by linear_combination h⟩
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hy.le) (sub_nonneg.2 hc), sq_nonneg (x - z)]

theorem mk_prev {x y z : ℝ} (hz : 2 < z) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y := by
  have key : (z - 2) * (x * y - z - 2) = (x - y) ^ 2 + 4 := by linear_combination -h
  refine ⟨?_, by linear_combination h⟩
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hz.le) (sub_nonneg.2 hc), sq_nonneg (x - y)]

theorem mk_ineq {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    4 * (x ^ 2 + y ^ 2) ≤ x ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x * y - 2 * z)]

theorem mk_inv {x y z : ℝ} (hx : 2 < x) (hy : 2 < y) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    1 / x ^ 2 + 1 / y ^ 2 ≤ 1 / 4 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx2 : 0 < x ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  rw [div_add_div _ _ hx2.ne' hy2.ne', div_le_div_iff₀ (mul_pos hx2 hy2) (by norm_num)]
  nlinarith [mk_ineq h]

theorem mk_sinh {x y z l l' : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z)
    (hl : 0 < l) (hl' : 0 < l')
    (hxl : x = 2 * Real.cosh (l / 2)) (hyl : y = 2 * Real.cosh (l' / 2)) :
    1 ≤ Real.sinh (l / 2) * Real.sinh (l' / 2) := by
  have h1 : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h2 : 0 < Real.sinh (l' / 2) := Real.sinh_pos_iff.2 (by linarith)
  have e1 := Real.cosh_sq (l / 2)
  have e2 := Real.cosh_sq (l' / 2)
  have hI := mk_ineq h
  rw [hxl, hyl] at hI
  have hI' : (Real.sinh (l / 2) ^ 2 + 1) + (Real.sinh (l' / 2) ^ 2 + 1) ≤
      (Real.sinh (l / 2) ^ 2 + 1) * (Real.sinh (l' / 2) ^ 2 + 1) := by
    rw [← e1, ← e2]
    nlinarith [hI]
  have h3 : 1 ≤ (Real.sinh (l / 2) * Real.sinh (l' / 2)) ^ 2 := by nlinarith [hI']
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos h1 h2, h3]

theorem assoc_exists {v : Fin 2 → ℤ} (hv : IsPrimitive v) :
    ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * v 0 + b * v 1 = 1 := hv
  refine ⟨![-b, a], ?_⟩
  show |v 0 * a - v 1 * (-b)| = 1
  rw [show v 0 * a - v 1 * (-b) = 1 by linear_combination hab]
  exact abs_one

theorem assoc_prim {v w : Fin 2 → ℤ} (h : IsAssociated v w) : IsPrimitive w := by
  have h' : |v 0 * w 1 - v 1 * w 0| = 1 := h
  show ∃ a b : ℤ, a * w 0 + b * w 1 = 1
  rcases (abs_eq (zero_le_one' ℤ)).1 h' with h1 | h1
  · exact ⟨-v 1, v 0, by linear_combination h1⟩
  · exact ⟨v 1, -v 0, by linear_combination -h1⟩

theorem assoc_iff {v : Fin 2 → ℤ} (hv : IsPrimitive v) (w₀ w : Fin 2 → ℤ)
    (h0' : IsAssociated v w₀) :
    IsAssociated v w ↔ ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * v 0 + b * v 1 = 1 := hv
  have h0 : |v 0 * w₀ 1 - v 1 * w₀ 0| = 1 := h0'
  constructor
  · intro h'
    have h : |v 0 * w 1 - v 1 * w 0| = 1 := h'
    rcases abs_eq_abs.1 (h.trans h0.symm) with h1 | h1
    · refine ⟨a * (w 0 - w₀ 0) + b * (w 1 - w₀ 1), Or.inl ?_⟩
      funext i
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(w 0 - w₀ 0)) * hab - b * h1
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a * h1 - (w 1 - w₀ 1) * hab
    · refine ⟨a * (w 0 + w₀ 0) + b * (w 1 + w₀ 1), Or.inr ?_⟩
      funext i
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(w 0 + w₀ 0)) * hab - b * h1
      · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a * h1 - (w 1 + w₀ 1) * hab
  · rintro ⟨k, rfl | rfl⟩
    · show |v 0 * (w₀ + k • v) 1 - v 1 * (w₀ + k • v) 0| = 1
      have e : v 0 * (w₀ + k • v) 1 - v 1 * (w₀ + k • v) 0 = v 0 * w₀ 1 - v 1 * w₀ 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact h0
    · show |v 0 * (-w₀ + k • v) 1 - v 1 * (-w₀ + k • v) 0| = 1
      have e : v 0 * (-w₀ + k • v) 1 - v 1 * (-w₀ + k • v) 0 =
          -(v 0 * w₀ 1 - v 1 * w₀ 0) := by
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e, abs_neg]
      exact h0

theorem toR2_add_smul (w v : Fin 2 → ℤ) (k : ℤ) :
    toR2 (w + k • v) = toR2 w + (k : ℝ) • toR2 v := by
  funext i
  simp [toR2]

theorem toR2_neg_add_smul (w v : Fin 2 → ℤ) (k : ℤ) (t : ℝ) :
    toR2 (-w + k • v) + t • toR2 v = -(toR2 w + (-(k : ℝ) - t) • toR2 v) := by
  funext i
  simp [toR2]
  ring

theorem partB (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ u, N u = 0 → u = 0) (v : Fin 2 → ℤ)
    (hv : IsPrimitive v) :
    ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
      ∃ h : ℝ,
        (∀ w : Fin 2 → ℤ, IsAssociated v w →
          ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
        (∃ t₀ : ℝ, N (toR2 w₀ + t₀ • toR2 v) = h) ∧
        h ≤ N (toR2 w₀) ∧
        N (toR2 w₀) ≤ h + N (toR2 v) / 2 := by
  obtain ⟨w₁, hw₁⟩ := assoc_exists hv
  have hv0 : toR2 v ≠ 0 := by
    intro h0
    have e0 : ((v 0 : ℤ) : ℝ) = 0 := congrFun h0 0
    have e1 : ((v 1 : ℤ) : ℝ) = 0 := congrFun h0 1
    have e0' : v 0 = 0 := by exact_mod_cast e0
    have e1' : v 1 = 0 := by exact_mod_cast e1
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * v 0 + b * v 1 = 1 := hv
    rw [e0', e1'] at hab
    simp at hab
  have hNv : 0 < N (toR2 v) :=
    lt_of_le_of_ne (apply_nonneg N _) (fun h => hv0 (hN _ h.symm))
  have grow : ∀ (u : Fin 2 → ℝ) (t : ℝ),
      |t| * N (toR2 v) ≤ N (u + t • toR2 v) + N u := by
    intro u t
    have h1 : N (t • toR2 v) = |t| * N (toR2 v) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    have h2 : N (t • toR2 v) ≤ N (u + t • toR2 v) + N u := by
      have := map_sub_le_add N (u + t • toR2 v) u
      simpa using this
    linarith
  -- minimise over the integer coset
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * N (toR2 w₁) / N (toR2 v))
  obtain ⟨k₀, hk₀mem, hk₀⟩ := Finset.exists_min_image (Finset.Icc (-(K : ℤ)) K)
    (fun k : ℤ => N (toR2 w₁ + (k : ℝ) • toR2 v)) ⟨0, by simp⟩
  have hmin : ∀ k : ℤ,
      N (toR2 w₁ + (k₀ : ℝ) • toR2 v) ≤ N (toR2 w₁ + (k : ℝ) • toR2 v) := by
    intro k
    by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
    · exact hk₀ k hk
    · have h0 := hk₀ 0 (by simp)
      simp only [Int.cast_zero, zero_smul, add_zero] at h0
      have hkK : (K : ℝ) < |(k : ℝ)| := by
        rw [Finset.mem_Icc, not_and_or] at hk
        rcases hk with hk | hk
        · push_neg at hk
          have hk' : (k : ℝ) < -(K : ℝ) := by exact_mod_cast hk
          have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
          rw [abs_of_neg (by linarith)]
          linarith
        · push_neg at hk
          have hk' : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk
          exact lt_of_lt_of_le hk' (le_abs_self _)
      have hg := grow (toR2 w₁) k
      have hK' : 2 * N (toR2 w₁) < K * N (toR2 v) := (div_lt_iff₀ hNv).1 hK
      have h3 := mul_lt_mul_of_pos_right hkK hNv
      linarith
  have hw₀ : IsAssociated v (w₁ + k₀ • v) := (assoc_iff hv w₁ _ hw₁).2 ⟨k₀, Or.inl rfl⟩
  have hwmin : ∀ w : Fin 2 → ℤ, IsAssociated v w →
      N (toR2 (w₁ + k₀ • v)) ≤ N (toR2 w) := by
    intro w hw
    rw [toR2_add_smul]
    obtain ⟨k, rfl | rfl⟩ := (assoc_iff hv w₁ w hw₁).1 hw
    · rw [toR2_add_smul]
      exact hmin k
    · have e := toR2_neg_add_smul w₁ v k 0
      rw [zero_smul, add_zero, sub_zero] at e
      rw [e, map_neg_eq_map]
      have := hmin (-k)
      rwa [Int.cast_neg] at this
  have hg_lip : ∀ s t : ℝ,
      |N (toR2 (w₁ + k₀ • v) + s • toR2 v) - N (toR2 (w₁ + k₀ • v) + t • toR2 v)| ≤
        N (toR2 v) * |s - t| := by
    intro s t
    have h1 := abs_sub_map_le_sub N (toR2 (w₁ + k₀ • v) + s • toR2 v)
      (toR2 (w₁ + k₀ • v) + t • toR2 v)
    have h2 : (toR2 (w₁ + k₀ • v) + s • toR2 v) - (toR2 (w₁ + k₀ • v) + t • toR2 v) =
        (s - t) • toR2 v := by
      rw [sub_smul]
      abel
    rw [h2, map_smul_eq_mul, Real.norm_eq_abs] at h1
    linarith [mul_comm (N (toR2 v)) |s - t|]
  have hg_cont : Continuous (fun t : ℝ => N (toR2 (w₁ + k₀ • v) + t • toR2 v)) := by
    have hL : LipschitzWith ⟨N (toR2 v), apply_nonneg N _⟩
        (fun t : ℝ => N (toR2 (w₁ + k₀ • v) + t • toR2 v)) :=
      LipschitzWith.of_dist_le_mul (fun s t => by
        rw [Real.dist_eq, Real.dist_eq]
        exact hg_lip s t)
    exact hL.continuous
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 2 * N (toR2 (w₁ + k₀ • v)) / N (toR2 v) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact div_nonneg (mul_nonneg (by norm_num) (apply_nonneg N _)) hNv.le
  obtain ⟨t₀, ht₀mem, ht₀⟩ := (isCompact_Icc (a := -T) (b := T)).exists_isMinOn
    ⟨0, ⟨by linarith, hT0⟩⟩ hg_cont.continuousOn
  have hgmin : ∀ t : ℝ, N (toR2 (w₁ + k₀ • v) + t₀ • toR2 v) ≤
      N (toR2 (w₁ + k₀ • v) + t • toR2 v) := by
    intro t
    by_cases ht : t ∈ Set.Icc (-T) T
    · exact isMinOn_iff.1 ht₀ t ht
    · have h0 : N (toR2 (w₁ + k₀ • v) + t₀ • toR2 v) ≤
          N (toR2 (w₁ + k₀ • v) + (0 : ℝ) • toR2 v) :=
        isMinOn_iff.1 ht₀ 0 ⟨by linarith, hT0⟩
      rw [zero_smul, add_zero] at h0
      have hTt : T < |t| := by
        rw [Set.mem_Icc, not_and_or] at ht
        rcases ht with ht | ht
        · push_neg at ht
          rw [abs_of_neg (by linarith)]
          linarith
        · push_neg at ht
          exact lt_of_lt_of_le ht (le_abs_self _)
      have hg := grow (toR2 (w₁ + k₀ • v)) t
      rw [hTdef] at hTt
      have h3 : 2 * N (toR2 (w₁ + k₀ • v)) < |t| * N (toR2 v) := (div_lt_iff₀ hNv).1 hTt
      linarith
  refine ⟨w₁ + k₀ • v, hw₀, hwmin, ?_, ?_, N (toR2 (w₁ + k₀ • v) + t₀ • toR2 v), ?_, ⟨t₀, rfl⟩,
    ?_, ?_⟩
  · exact hwmin _ ((assoc_iff hv _ _ hw₀).2 ⟨1, Or.inl (by rw [one_smul])⟩)
  · exact hwmin _ ((assoc_iff hv _ _ hw₀).2 ⟨-1, Or.inl (by rw [neg_one_smul, sub_eq_add_neg])⟩)
  · intro w hw t
    obtain ⟨k, rfl | rfl⟩ := (assoc_iff hv _ w hw₀).1 hw
    · rw [toR2_add_smul (w₁ + k₀ • v) v k, add_assoc, ← add_smul]
      exact hgmin _
    · rw [toR2_neg_add_smul, map_neg_eq_map]
      exact hgmin _
  · have := hgmin 0
    rwa [zero_smul, add_zero] at this
  · have hr := abs_sub_round t₀
    have h1 := hg_lip (round t₀ : ℝ) t₀
    rw [abs_sub_comm (round t₀ : ℝ) t₀] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : N (toR2 v) * |t₀ - round t₀| ≤ N (toR2 v) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hr hNv.le
    have h4 := hwmin ((w₁ + k₀ • v) + round t₀ • v)
      ((assoc_iff hv _ _ hw₀).2 ⟨round t₀, Or.inl rfl⟩)
    rw [toR2_add_smul (w₁ + k₀ • v) v (round t₀)] at h4
    linarith

def vEquiv (x : ℝ) : Equiv.Perm (ℝ × ℝ) where
  toFun := vietaStep x
  invFun := vietaPrev x
  left_inv := fun p => by simp [vietaStep, vietaPrev]
  right_inv := fun p => by simp [vietaStep, vietaPrev]

theorem orbit_eq (x y z : ℝ) (n : ℤ) : vietaOrbit x y z n = (vEquiv x ^ n) (y, z) := by
  cases n with
  | ofNat k =>
    show (vietaStep x)^[k] (y, z) = (vEquiv x ^ (k : ℤ)) (y, z)
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    rfl
  | negSucc k =>
    show (vietaPrev x)^[k + 1] (y, z) = (vEquiv x ^ Int.negSucc k) (y, z)
    rw [zpow_negSucc, ← inv_pow, ← Equiv.Perm.iterate_eq_pow]
    rfl

theorem orbit_succ (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n + 1) = vietaStep x (vietaOrbit x y z n) := by
  rw [orbit_eq, orbit_eq, add_comm, zpow_add, zpow_one]
  rfl

theorem orbit_pred (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n - 1) = vietaPrev x (vietaOrbit x y z n) := by
  rw [orbit_eq, orbit_eq, sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one]
  rfl

theorem orbit_rec (x y z : ℝ) (n : ℤ) :
    (vietaOrbit x y z (n + 1)).1 + (vietaOrbit x y z (n - 1)).1 = x * (vietaOrbit x y z n).1 := by
  rw [orbit_succ, orbit_pred]
  show (vietaOrbit x y z n).2 + (x * (vietaOrbit x y z n).1 - (vietaOrbit x y z n).2) = _
  ring

theorem inv_all (x y z : ℝ) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) (n : ℤ) :
    2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
      x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
        x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2 := by
  induction n using Int.induction_on with
  | zero => exact ⟨hy, hz, h⟩
  | succ i ih =>
    rw [orbit_succ]
    obtain ⟨h1, h2, h3⟩ := ih
    have := mk_step (x := x) (y := (vietaOrbit x y z i).1) (z := (vietaOrbit x y z i).2) h1 h3
    exact ⟨h2, this.1, this.2⟩
  | pred i ih =>
    rw [orbit_pred]
    obtain ⟨h1, h2, h3⟩ := ih
    have := mk_prev (x := x) (y := (vietaOrbit x y z (-i)).1)
      (z := (vietaOrbit x y z (-i)).2) h2 h3
    exact ⟨this.1, h1, this.2⟩

theorem conv_min (a : ℤ → ℝ) (hc : ∀ n, 2 * a n ≤ a (n + 1) + a (n - 1)) (n₀ : ℤ)
    (h1 : a n₀ ≤ a (n₀ + 1)) (h2 : a n₀ ≤ a (n₀ - 1)) : ∀ n, a n₀ ≤ a n := by
  have up : ∀ k : ℕ, a (n₀ + k) ≤ a (n₀ + k + 1) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : n₀ + ((k + 1 : ℕ) : ℤ) = n₀ + k + 1 := by push_cast; ring
      rw [e]
      have := hc (n₀ + k + 1)
      rw [add_sub_cancel_right] at this
      linarith
  have up' : ∀ k : ℕ, a n₀ ≤ a (n₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : n₀ + ((k + 1 : ℕ) : ℤ) = n₀ + k + 1 := by push_cast; ring
      rw [e]
      have := up k
      linarith
  have dn : ∀ k : ℕ, a (n₀ - k) ≤ a (n₀ - k - 1) := by
    intro k
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      have e : n₀ - ((k + 1 : ℕ) : ℤ) = n₀ - k - 1 := by push_cast; ring
      rw [e]
      have := hc (n₀ - k - 1)
      rw [sub_add_cancel] at this
      linarith
  have dn' : ∀ k : ℕ, a n₀ ≤ a (n₀ - k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : n₀ - ((k + 1 : ℕ) : ℤ) = n₀ - k - 1 := by push_cast; ring
      rw [e]
      have := dn k
      linarith
  intro n
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (n - n₀)
  · have e : n = n₀ + k := by omega
    rw [e]
    exact up' k
  · have e : n = n₀ - k := by omega
    rw [e]
    exact dn' k

theorem conv_exists (a : ℤ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ n, 2 * a n + δ ≤ a (n + 1) + a (n - 1)) :
    ∃ n₀ : ℤ, a n₀ ≤ a (n₀ + 1) ∧ a n₀ ≤ a (n₀ - 1) := by
  have up : ∀ k : ℕ, a 1 - a 0 + k * δ ≤ a ((k : ℤ) + 1) - a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hc ((k : ℤ) + 1)
      rw [add_sub_cancel_right] at this
      push_cast
      linarith
  have dn : ∀ k : ℕ, a (-(k : ℤ) + 1) - a (-(k : ℤ)) ≤ a 1 - a 0 - k * δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hc (-(k : ℤ))
      have e : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      rw [e, sub_add_cancel]
      push_cast
      linarith
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((a 0 - a 1) / δ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((a 1 - a 0) / δ)
  have hK₁' : a 0 - a 1 < K₁ * δ := (div_lt_iff₀ hδ).1 hK₁
  have hK₂' : a 1 - a 0 < K₂ * δ := (div_lt_iff₀ hδ).1 hK₂
  have hne : ∃ n : ℤ, a n ≤ a (n + 1) := ⟨K₁, by have := up K₁; linarith⟩
  have hbdd : ∃ b : ℤ, ∀ n : ℤ, a n ≤ a (n + 1) → b ≤ n := by
    refine ⟨-(K₂ : ℤ), fun n hn => ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨j, hj⟩ : ∃ j : ℕ, n = -(j : ℤ) := ⟨(-n).toNat, by omega⟩
    subst hj
    have hjK : (K₂ : ℝ) ≤ j := by
      have hlt' : (K₂ : ℤ) < j := by omega
      exact_mod_cast hlt'.le
    have h5 := dn j
    have h6 := mul_le_mul_of_nonneg_right hjK hδ.le
    linarith
  obtain ⟨n₀, hn₀, hleast⟩ := Int.exists_least_of_bdd hbdd hne
  refine ⟨n₀, hn₀, ?_⟩
  by_contra hlt
  push_neg at hlt
  have h' : a (n₀ - 1) ≤ a (n₀ - 1 + 1) := by
    rw [sub_add_cancel]
    exact hlt.le
  have h7 := hleast (n₀ - 1) h'
  omega

theorem partD (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    (∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2) ∧
      (∃ n₀ : ℤ, ∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1) ∧
      (∀ n₀ : ℤ,
        ((vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ + 1)).1 ∧
         (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ - 1)).1) ↔
        (∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1)) := by
  have hinv := inv_all x y z hy hz h
  have hc : ∀ n : ℤ, 2 * (vietaOrbit x y z n).1 + 2 * (x - 2) ≤
      (vietaOrbit x y z (n + 1)).1 + (vietaOrbit x y z (n - 1)).1 := by
    intro n
    rw [orbit_rec]
    nlinarith [mul_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 (hinv n).1.le)]
  have hc' : ∀ n : ℤ, 2 * (vietaOrbit x y z n).1 ≤
      (vietaOrbit x y z (n + 1)).1 + (vietaOrbit x y z (n - 1)).1 := by
    intro n
    have := hc n
    linarith
  refine ⟨hinv, ?_, ?_⟩
  · obtain ⟨n₀, h1, h2⟩ := conv_exists (fun n => (vietaOrbit x y z n).1) (2 * (x - 2))
      (by linarith) hc
    exact ⟨n₀, conv_min (fun n => (vietaOrbit x y z n).1) hc' n₀ h1 h2⟩
  · intro n₀
    exact ⟨fun hh => conv_min (fun n => (vietaOrbit x y z n).1) hc' n₀ hh.1 hh.2,
      fun hh => ⟨hh _, hh _⟩⟩

end OMA.S_mo_464723

theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨OMA.S_mo_464723.assoc_exists hv, fun w hw => OMA.S_mo_464723.assoc_prim hw,
      fun w₀ w h0 => OMA.S_mo_464723.assoc_iff hv w₀ w h0⟩
  · intro N hN v hv
    exact OMA.S_mo_464723.partB N hN v hv
  · intro x y z hx hy hz h
    refine ⟨OMA.S_mo_464723.mk_step hy h, OMA.S_mo_464723.mk_prev hz h,
      OMA.S_mo_464723.mk_inv hx hy h, ?_⟩
    intro l l' hl hl' hxl hyl
    exact OMA.S_mo_464723.mk_sinh h hl hl' hxl hyl
  · intro x y z hx hy hz h
    exact OMA.S_mo_464723.partD x y z hx hy hz h
