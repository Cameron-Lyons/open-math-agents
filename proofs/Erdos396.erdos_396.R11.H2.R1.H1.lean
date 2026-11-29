import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1

namespace OMA.P_Erdos396_erdos_396_R11_H2_R1_H1

private theorem h1_85038 :
    ∀ n p : ℕ, p.Prime → 3 ≤ p → 1 ≤ n →
      ((Nat.digits p n).filter (fun d => p / 2 < d)).length ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => Odd ((2 * n) / p ^ j))).card := by
  intro n p hp hp3 hn1
  have hp1 : 1 < p := by omega
  have hp_pos : 0 < p := by omega
  set L := Nat.digits p n
  let I : Finset ℕ := (Finset.range L.length).filter (fun i => p / 2 < L.getD i 0)
  have hlen_eq : (L.filter (fun d => p / 2 < d)).length = I.card := by
    have haux : ∀ (xs : List ℕ), (xs.filter (fun d => p / 2 < d)).length =
        ((Finset.range xs.length).filter (fun i => p / 2 < xs.getD i 0)).card := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filter_cons, List.length_cons]
        have hsplit : (Finset.range (tl.length + 1)).filter (fun i => p / 2 < (a :: tl).getD i 0) =
            (if p / 2 < a then {0} else ∅) ∪
            ((Finset.range tl.length).filter (fun i => p / 2 < tl.getD i 0)).image (· + 1) := by
          ext i
          cases i with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
              List.getD_cons_zero, Finset.mem_union, Finset.mem_image, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, exists_false, or_false]
            split_ifs with h <;> simp [h]
          | succ i =>
            simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff,
              List.getD_cons_succ, Finset.mem_union, Finset.mem_image]
            have h0 : i + 1 ∉ (if p / 2 < a then ({0} : Finset ℕ) else ∅) := by
              split_ifs <;> simp
            simp [h0]
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective, ← ih]
        · by_cases ha : p / 2 < a <;> simp [ha, add_comm]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
          split_ifs at hx1 <;> simp at hx1
    exact haux L
  rw [hlen_eq]
  have hgetD_digits : ∀ (k m : ℕ), (Nat.digits p m).getD k 0 = (m / p ^ k) % p := by
    intro k
    induction k with
    | zero =>
      intro m
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [Nat.digits_def' hp1 (Nat.pos_of_ne_zero hm0)]; simp
    | succ k ih =>
      intro m
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [Nat.digits_def' hp1 (Nat.pos_of_ne_zero hm0), List.getD_cons_succ, ih (m / p),
          Nat.div_div_eq_div_mul, ← pow_succ']
  -- Inject i ∈ I into j = i + 1 ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => Odd ((2 * n) / p ^ j))
  refine Finset.card_le_card_of_injOn (· + 1) ?_ (fun _ _ _ _ h => Nat.succ.inj h)
  intro i hi
  have hi_mem := Finset.mem_filter.mp hi
  have hdig_eq : L.getD i 0 = (n / p ^ i) % p := hgetD_digits i n
  have hdig_gt : p / 2 < (n / p ^ i) % p := hdig_eq ▸ hi_mem.2
  have hdig_ge : (p + 1) / 2 ≤ (n / p ^ i) % p := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.odd_of_ne_two (by omega) with ⟨k, hk⟩; omega
  have h2d_ge : p < 2 * ((n / p ^ i) % p) := by omega
  have h2d_lt : 2 * ((n / p ^ i) % p) < 2 * p := by
    have := Nat.mod_lt (n / p ^ i) hp_pos; omega
  -- Show p ^ (i + 1) ≤ 2 * n, so i + 1 ≤ Nat.log p (2 * n)
  have hdiv_ge : (p + 1) / 2 ≤ n / p ^ i :=
    le_trans hdig_ge (Nat.mod_le _ _)
  have hpi_pos : 0 < p ^ i := pow_pos hp_pos i
  have hpow_le_2n : p ^ (i + 1) ≤ 2 * n := by
    have h1 : ((p + 1) / 2) * p ^ i ≤ n := by
      calc ((p + 1) / 2) * p ^ i
          ≤ (n / p ^ i) * p ^ i := Nat.mul_le_mul_right _ hdiv_ge
        _ ≤ n := Nat.div_mul_le_self n (p ^ i)
    rw [pow_succ']
    have h2 : p ≤ 2 * ((p + 1) / 2) := by omega
    calc p * p ^ i ≤ (2 * ((p + 1) / 2)) * p ^ i := Nat.mul_le_mul_right _ h2
      _ = 2 * (((p + 1) / 2) * p ^ i) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 h1
  have hj_le : i + 1 ≤ Nat.log p (2 * n) :=
    Nat.le_log_of_pow_le hp1 hpow_le_2n
  -- Show Odd ((2 * n) / p ^ (i + 1))
  have hodd : Odd ((2 * n) / p ^ (i + 1)) := by
    have hrem : n = (n / p ^ (i + 1)) * p ^ (i + 1) + n % p ^ (i + 1) :=
      (Nat.div_add_mod' n (p ^ (i + 1))).symm
    have hmod_ge : ((n / p ^ i) % p) * p ^ i ≤ n % p ^ (i + 1) := by
      have hdiv_mod : (n % p ^ (i + 1)) / p ^ i = (n / p ^ i) % p := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [← hdiv_mod]
      exact Nat.div_mul_le_self _ _
    have h2mod_ge : p ^ (i + 1) ≤ 2 * (n % p ^ (i + 1)) := by
      calc p ^ (i + 1) = p * p ^ i := pow_succ' p i
        _ ≤ (2 * ((n / p ^ i) % p)) * p ^ i := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (((n / p ^ i) % p) * p ^ i) := by ring
        _ ≤ 2 * (n % p ^ (i + 1)) := Nat.mul_le_mul_left 2 hmod_ge
    have h2mod_lt : 2 * (n % p ^ (i + 1)) < 2 * p ^ (i + 1) := by
      have := Nat.mod_lt n (pow_pos hp_pos (i + 1)); omega
    have hq_eq : (2 * (n % p ^ (i + 1))) / p ^ (i + 1) = 1 := by
      have hpos := pow_pos hp_pos (i + 1)
      have hge1 : 1 ≤ (2 * (n % p ^ (i + 1))) / p ^ (i + 1) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hlt2 : (2 * (n % p ^ (i + 1))) / p ^ (i + 1) < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    have h2n_eq : 2 * n = p ^ (i + 1) * (2 * (n / p ^ (i + 1))) + 2 * (n % p ^ (i + 1)) := by
      calc 2 * n = 2 * ((n / p ^ (i + 1)) * p ^ (i + 1) + n % p ^ (i + 1)) := by rw [← hrem]
        _ = p ^ (i + 1) * (2 * (n / p ^ (i + 1))) + 2 * (n % p ^ (i + 1)) := by ring
    have hdiv_eq : (2 * n) / p ^ (i + 1) = 2 * (n / p ^ (i + 1)) + 1 := by
      rw [h2n_eq, Nat.mul_add_div (pow_pos hp_pos (i + 1)), hq_eq]
    exact ⟨n / p ^ (i + 1), hdiv_eq⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, by omega⟩, hodd⟩

end OMA.P_Erdos396_erdos_396_R11_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R1.H1 :=
  OMA.P_Erdos396_erdos_396_R11_H2_R1_H1.h1_85038
