import OMAReductions.R_Erdos382_erdos_382_parts_ii_R3

-- Step Erdos382.erdos_382.parts.ii.R3.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R3
-- Credit: @Cameron-Lyons
-- H1 := ∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ 0 ≤ v - u

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R3.H1 := by
  refine ⟨8, 9, ?_, by omega⟩
  have hprod : ∏ m ∈ Finset.Icc 8 9, m = 72 := by decide
  have hmax : Nat.maxPrimeFac 72 = 3 := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le 72 3 (by norm_num) (by norm_num) (by norm_num)
    have hq := Nat.prime_maxPrimeFac_of_one_lt 72 (by norm_num)
    have hqd : Nat.maxPrimeFac 72 ∣ 2 ^ 3 * 3 ^ 2 := by
      simpa [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num] using Nat.maxPrimeFac_dvd (n := 72)
    rcases hq.dvd_mul.1 hqd with h2 | h3
    · have := hq.dvd_of_dvd_pow h2
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · have := hq.dvd_of_dvd_pow h3
      exact Nat.le_of_dvd (by norm_num) this
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hprod, hmax]
  norm_num
