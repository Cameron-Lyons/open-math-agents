import OMAReductions.R_Erdos971_erdos_971_R1_H2_R1

-- Credit: @Cameron-Lyons
/-! Convert the exponential prime bound in @Oceanswave's reduction to its logarithmic form. -/

open Filter Finset
open scoped Classical

private theorem log_bound {m d p t : ℕ} (hm : 0 < m) (hd : 0 < d)
    (h : (d : ℝ) ^ ((m + 1) * t) < Real.exp ((m * p : ℕ) : ℝ)) :
    (1 + 1 / (m : ℝ)) * t * Real.log d < p := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog := Real.log_lt_log (pow_pos hd' _) h
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  calc
    (1 + 1 / (m : ℝ)) * t * Real.log d =
        (((m : ℝ) + 1) * t * Real.log d) / m := by
          field_simp
    _ < p := (div_lt_iff₀ hm').2 (by simpa [mul_comm] using hlog)

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1_H2_R1.H1 := by
  rintro ⟨m, M, N, hm, hM, h⟩
  refine ⟨m, M, hm, hM, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with d hN hd
  apply (h d hN).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, hcop, hpr⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ha, hcop, ?_⟩
  intro p hp hpa
  exact log_bound (by omega) (by omega) (hpr p hp hpa)
