import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

-- Credit: @Cameron-Lyons
/-! Integer multiplier bounds in @Oceanswave's reduction give the dyadic estimate for every ε > 0. -/

open Filter

private theorem real_bound {s k t m : ℕ} {ε : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hε : 1 / (m : ℝ) ≤ ε) (h : m * k * s ≤ t) :
    (s : ℝ) ≤ ε * t / k := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).2
  calc
    (s : ℝ) * k ≤ (t : ℝ) / m := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).2
      exact_mod_cast (show s * k * m ≤ t by simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
    _ ≤ ε * t := by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
        mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg t)

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK, h⟩ := h (m + 1) (Nat.succ_pos m)
  filter_upwards [eventually_ge_atTop K] with k hk
  obtain ⟨A, hA, h⟩ := h k hk
  refine ⟨A, hA, ?_⟩
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (hK.trans hk)
  have hmε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by simpa using hm.le
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using real_bound hkpos (Nat.succ_pos m) hmε h
