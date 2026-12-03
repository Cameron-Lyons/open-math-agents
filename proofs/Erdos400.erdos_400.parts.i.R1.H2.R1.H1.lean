import OMAReductions.R_Erdos400_erdos_400_parts_i_R1_H2_R1

-- Credit: @Cameron-Lyons
/-! An eventual upper bound for each positive integer multiple of a
nonnegative loss implies the required normalized limit. -/

open Filter Finset
open scoped Topology

private theorem normalized_loss (loss : ℕ → ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, 2 ≤ X ∧ ∀ x ≥ X,
      (m : ℝ) * ((∑ n ∈ Icc 1 x, loss n : ℕ) : ℝ) ≤
        (x : ℝ) * Real.log x) :
    Tendsto (fun x : ℕ => (∑ n ∈ Icc 1 x, (loss n : ℝ)) / (x * Real.log x))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hpos : (0 : ℝ) < m := lt_trans (by positivity : 0 < 1 / ε) hm
  have hm1 : 1 ≤ m := by exact_mod_cast (show 0 < (m : ℝ) from hpos)
  obtain ⟨X, hX, h⟩ := h m hm1
  refine ⟨X, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hd : 0 < (x : ℝ) * Real.log x := mul_pos (by linarith) (Real.log_pos hx1)
  have bound := h x hx
  push_cast at bound
  have normBound : (∑ n ∈ Icc 1 x, (loss n : ℝ)) / (x * Real.log x) ≤ 1 / m := by
    apply (div_le_div_iff₀ hd hpos).2
    simpa [mul_comm] using bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hd.le)]
  exact normBound.trans_lt ((div_lt_iff₀ hpos).2 (by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hm))

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  exact normalized_loss _ (h k hk)
