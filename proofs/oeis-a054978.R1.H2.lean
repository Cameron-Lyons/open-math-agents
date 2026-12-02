import OMAReductions.R_oeis_a054978_R1

-- Credit: @Cameron-Lyons. The parity observation comes from @hafidh561's parent reduction.

open OMA.S_oeis_a054978

private theorem sieve_odd (s k : ℕ) : luckySieve s k % 2 = 1 := by
  induction s generalizing k with
  | zero => simp [luckySieve]
  | succ s ih => exact ih _

private theorem even_abs_diff {x y : ℕ} (h : x % 2 = y % 2) :
    ((x : ℤ) - y).natAbs % 2 = 0 := by
  omega

private theorem row_even (s j : ℕ) : gilbreathRow (s + 1) j % 2 = 0 := by
  induction s generalizing j with
  | zero =>
    apply even_abs_diff
    exact (sieve_odd (j+1) (j+1)).trans (sieve_odd j j).symm
  | succ s ih =>
    apply even_abs_diff
    exact (ih (j+1)).trans (ih j).symm

theorem OMA.solution : OMA.R_oeis_a054978_R1.H2 := by
  intro n hn
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n-1, by omega⟩
  exact row_even s 0
