import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

/-! The only reduced fractions in the open unit interval with denominator at
most three are 1/2, 1/3 and 2/3. Their totient-ratio witnesses are 2, 6 and 3,
as identified in the parent reduction. -/

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q hpos hone hsmall
  have rep : (q : ℝ) = (q.num : ℝ) / q.den := by
    exact_mod_cast (Rat.num_div_den q).symm
  rw [rep] at hpos hone ⊢
  have hd : 0 < q.den := q.den_pos
  have dpos : (0 : ℝ) < q.den := by exact_mod_cast hd
  have hn : (0 : ℤ) < q.num := by exact_mod_cast (div_pos_iff_of_pos_right dpos).mp hpos
  have hn' : q.num < (q.den : ℤ) := by
    have := (div_lt_one dpos).mp hone
    exact_mod_cast this
  have cases : (q.num = 1 ∧ q.den = 2) ∨ (q.num = 1 ∧ q.den = 3) ∨
      (q.num = 2 ∧ q.den = 3) := by omega
  rcases cases with ⟨hn, hd⟩ | ⟨hn, hd⟩ | ⟨hn, hd⟩
  · exact ⟨2, by decide, by norm_num [hn, hd, show Nat.totient 2 = 1 by decide]⟩
  · exact ⟨6, by decide, by norm_num [hn, hd, show Nat.totient 6 = 2 by decide]⟩
  · exact ⟨3, by decide, by norm_num [hn, hd, show Nat.totient 3 = 2 by decide]⟩
