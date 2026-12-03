import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1

/-! Eventual integer bounds with multiplier m force the relative excess below 1/m. -/

-- Credit: @Cameron-Lyons
open Filter Topology

private theorem excess_bound {a t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (h : m * a ≤ (m + 1) * t) : ((a - t : ℕ) : ℝ) / t ≤ 1 / (m : ℝ) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_div_iff₀ ht' hm').2
  rw [one_mul]
  exact_mod_cast (show (a - t) * m ≤ t by
    rcases le_total a t with ha | ha
    · simp [Nat.sub_eq_zero_of_le ha]
    · have he := Nat.sub_add_cancel ha
      have hh := congrArg (fun n : ℕ => m * n) he
      nlinarith only [h, hh])

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1.H1 := by
  intro h a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := h a ha (n + 1) (by omega)
  refine ⟨K, ?_⟩
  intro k hk
  have hb := excess_bound (by positivity : 0 < (2 : ℕ)^k) (Nat.succ_pos n) (hK k hk)
  have hratio : (0 : ℝ) ≤ ((a (2^k) - 2^k : ℕ) : ℝ) / (2 : ℝ)^k := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio]
  push_cast at hb
  exact hb.trans_lt hn
