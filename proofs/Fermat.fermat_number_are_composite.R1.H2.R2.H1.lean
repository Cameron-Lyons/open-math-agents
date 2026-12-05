import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R2

/-!
# Explicit factors of Fermat numbers F_21 through F_32 (excluding F_24)

Each factor `d < 2 ^ 128` is verified via repeated modular squaring `sqMod d n 2 = d - 1`.
-/

-- Step Fermat.fermat_number_are_composite.R1.H2.R2.H1
-- Credit: @Cameron-Lyons

private def sqMod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % d
  | n + 1, x => sqMod d n ((x * x) % d)

private lemma sqMod_eq_pow_mod (d : ℕ) :
    ∀ n x : ℕ, sqMod d n x = (x ^ (2 ^ n)) % d := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [sqMod]
  | succ n ih =>
    intro x
    simp only [sqMod]
    rw [ih, pow_succ', pow_mul, ← sq, ← Nat.pow_mod]

private lemma witness_of_sqMod {n d : ℕ}
    (hlo : 2 ≤ d) (hhi : d < 2 ^ 128) (hmod : sqMod d n 2 = d - 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d < 2 ^ 128 ∧ 2 ^ (2 ^ n) % d = d - 1 :=
  ⟨d, hlo, hhi, by rw [← sqMod_eq_pow_mod d n 2]; exact hmod⟩

theorem OMA.solution : OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2.H1 := by
  intro n hlo hhi hne
  interval_cases n
  · exact witness_of_sqMod (d := 4485296422913) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 64658705994591851009055774868504577) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 167772161) (by decide) (by decide) (by decide +kernel)
  · exact absurd rfl hne
  · exact witness_of_sqMod (d := 25991531462657) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 76861124116481) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 151413703311361) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 1766730974551267606529) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 2405286912458753) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 640126220763137) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 46931635677864055013377) (by decide) (by decide) (by decide +kernel)
  · exact witness_of_sqMod (d := 25409026523137) (by decide) (by decide) (by decide +kernel)
