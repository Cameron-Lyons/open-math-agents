import OMAReductions.R_mo_301581_R1_H2_R1

/-!
The set bits of a natural number record attainable sums. Shifting by a square
or a central binomial coefficient adds that summand to each represented sum.
The computed mask includes the entire interval from 2 through 10000.
-/
-- Credit: @Cameron-Lyons

private def insertSummands (f : ℕ → ℕ) (indices : List ℕ) (mask : ℕ) : ℕ :=
  indices.foldr (fun i acc => (mask <<< f i) ||| acc) 0

private theorem extractSummand {f : ℕ → ℕ} {indices : List ℕ} {mask n : ℕ}
    (h : (insertSummands f indices mask).testBit n = true) :
    ∃ i k, n = f i + k ∧ mask.testBit k = true := by
  induction indices with
  | nil => simp [insertSummands] at h
  | cons a as ih =>
    change ((mask <<< f a) ||| insertSummands f as mask).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft] at h
      by_cases ha : f a ≤ n
      · refine ⟨a, n - f a, by omega, ?_⟩
        simpa [ha] using h
      · simp [ha] at h
    · exact ih h

private def withSquare (mask : ℕ) := insertSummands (fun a => a^2) (List.range 101) mask
private def withBinomial (mask : ℕ) := insertSummands Nat.centralBinom (List.range 8) mask
private def sums := withSquare (withSquare (withBinomial (withBinomial 1)))

private theorem covered : (sums >>> 2) &&& (2 ^ 9999 - 1) = 2 ^ 9999 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_301581_R1_H2_R1.H1 := by
  intro n hmax hmin _
  have hk : n - 2 < 9999 := by omega
  have h := congrArg (fun x : ℕ => x.testBit (n - 2)) covered
  have hbit : sums.testBit n = true := by
    simpa [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hk,
      show 2 + (n - 2) = n by omega, show n - 2 + 2 = n by omega] using h
  obtain ⟨a, k, h₁, hb₁⟩ := extractSummand (mask := withSquare (withBinomial (withBinomial 1)))
    (f := fun a => a^2) (indices := List.range 101) hbit
  obtain ⟨b, l, h₂, hb₂⟩ := extractSummand (mask := withBinomial (withBinomial 1))
    (f := fun a => a^2) (indices := List.range 101) hb₁
  obtain ⟨c, m, h₃, hb₃⟩ := extractSummand (mask := withBinomial 1)
    (f := Nat.centralBinom) (indices := List.range 8) hb₂
  obtain ⟨d, z, h₄, hz⟩ := extractSummand (mask := 1)
    (f := Nat.centralBinom) (indices := List.range 8) hb₃
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  exact ⟨a, b, c, d, by omega⟩
