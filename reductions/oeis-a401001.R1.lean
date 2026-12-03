import OMAStatements.S_oeis_a401001

/-!
A401001 asks whether every integer greater than 1650 has a prime digit sum in
some base between two and its square root. Write it as s² + r, 0 ≤ r ≤ 2s.
In base b = s − j the digits are [r+j², 2j, 1] whenever they fit, so their
sum is r+(j+1)². This identity was observed by @perturbedmuffin in desk note
691417. The proof below uses it to settle all 256 positive offsets nearest
each square, including the finite ranges where this base is too small.
Source: https://oeis.org/A401001
-/

namespace OMA.R_oeis_a401001_R1

private abbrev HasBase (n : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ b^2 ≤ n ∧ (Nat.digits b n).sum.Prime

/-- The remaining squares. -/
def H1 : Prop := ∀ s : ℕ, 1650 < s^2 → HasBase (s^2)

/-- The remaining offsets beyond the band, after the three-digit test. -/
def H2 : Prop := ∀ s r : ℕ, 256 < r → r ≤ 2*s → 1650 < s^2+r →
  (∀ j : ℕ, j+2 ≤ s → 2*j < s-j → r+j^2 < s-j → ¬ ((j+1)^2+r).Prime) →
  HasBase (s^2+r)

theorem three_digits (s r j : ℕ) (size : j+2 ≤ s)
    (middle : 2*j < s-j) (low : r+j^2 < s-j)
    (hp : ((j+1)^2+r).Prime) : HasBase (s^2+r) := by
  let b := s-j
  have hb : 1 < b := by dsimp [b]; omega
  have hs : s = b+j := by dsimp [b]; omega
  have form : s^2+r = (r+j^2)+b*(2*j+b*1) := by
    calc s^2+r = (b+j)^2+r := congrArg (fun x : ℕ => x^2+r) hs
         _ = _ := by ring
  refine ⟨b, by omega, (Nat.pow_le_pow_left (Nat.sub_le s j) 2).trans (Nat.le_add_right _ _), ?_⟩
  rw [form, Nat.digits_add b hb _ _ low (Or.inr (by positivity)),
    Nat.digits_add b hb _ _ middle (Or.inr (by decide)),
    Nat.digits_of_lt b 1 (by decide) hb]
  simpa only [List.sum_cons, List.sum_nil, Nat.add_zero,
    show r+j^2+(2*j+1) = (j+1)^2+r by ring] using hp

private def shifts : Array ℕ := #[0, 0, 0, 1, 0, 5, 0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 0, 1, 2, 3, 0, 5, 6, 1, 8, 1, 0, 11, 0, 3, 2, 1, 2, 5, 0, 1, 2, 1, 0, 23, 0, 1, 2, 3, 0, 5, 4, 1, 2, 3, 0, 5, 4, 1, 8, 1, 0, 17, 0, 5, 2, 1, 2, 5, 0, 1, 8, 1, 0, 5, 0, 3, 2, 1, 4, 5, 0, 1, 2, 3, 0, 11, 4, 1, 8, 3, 0, 11, 6, 3, 2, 1, 2, 5, 0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 11, 0, 1, 8, 3, 0, 5, 4, 3, 8, 7, 2, 11, 10, 3, 2, 1, 4, 11, 0, 1, 2, 7, 0, 5, 4, 1, 14, 1, 0, 5, 0, 9, 2, 3, 2, 5, 6, 1, 8, 1, 0, 11, 0, 3, 8, 1, 2, 5, 0, 3, 2, 1, 8, 5, 0, 1, 2, 3, 0, 11, 4, 1, 2, 9, 0, 11, 4, 1, 8, 1, 0, 17, 0, 3, 2, 3, 2, 17, 4, 1, 2, 1, 0, 5, 0, 1, 14, 1, 0, 5, 0, 7, 8, 13, 2, 5, 4, 5, 14, 1, 4, 11, 0, 3, 8, 3, 2, 5, 4, 3, 2, 1, 2, 5, 0, 1, 2, 1, 0, 5, 0, 1, 2, 9, 0, 5, 6, 1, 8, 1, 0, 11, 0, 3, 2, 7, 4, 5, 4, 1, 2, 7, 0, 23, 4, 1, 2, 3, 0]

private def cutoff (r j : ℕ) : ℕ := max (2*j) (r+j^2) + j + 1

private def testBase (n b : ℕ) : Bool :=
  decide (2 ≤ b ∧ b^2 ≤ n ∧ (Nat.digits b n).sum.Prime)

private def small (s r : ℕ) : Bool :=
  decide (s^2+r ≤ 1650 ∨ 2*s < r) ||
    (List.range 141).any (testBase (s^2+r))

private def row (r : ℕ) : Bool :=
  let j := shifts[r]!
  decide (((j+1)^2+r).Prime) && (List.range (cutoff r j + 1)).all (fun s => small s r)

private def block (i : ℕ) : Bool :=
  (List.range 8).all fun h => row (8*i+h+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem blocks (i : Fin 32) : block i.val = true := by
  fin_cases i <;> decide +kernel

theorem square_band (s r : ℕ) (hr : 1 ≤ r) (endBand : r ≤ 256)
    (offset : r ≤ 2*s) (large : 1650 < s^2+r) : HasBase (s^2+r) := by
  let i : Fin 32 := ⟨(r-1)/8, by omega⟩
  have h := List.all_eq_true.mp (blocks i) ((r-1)%8) (List.mem_range.mpr (by omega))
  have index : 8*i.val+(r-1)%8+1 = r := by dsimp [i]; omega
  change row (8*i.val+(r-1)%8+1) = true at h
  rw [index] at h
  obtain ⟨primeTest, smallTest⟩ := Bool.and_eq_true_iff.mp h
  let j := shifts[r]!
  have prime : ((j+1)^2+r).Prime := of_decide_eq_true primeTest
  by_cases short : s ≤ cutoff r j
  · have hs := List.all_eq_true.mp smallTest s (List.mem_range.mpr (by omega : s < cutoff r j+1))
    change small s r = true at hs
    have no : ¬ (s^2+r ≤ 1650 ∨ 2*s < r) := by omega
    simp only [small, decide_eq_false no, Bool.false_or] at hs
    obtain ⟨b, _, found⟩ := List.any_eq_true.mp hs
    exact ⟨b, of_decide_eq_true found⟩
  · have bound : max (2*j) (r+j^2) + j + 1 < s := Nat.lt_of_not_ge short
    have u := le_max_left (2*j) (r+j^2)
    have v := le_max_right (2*j) (r+j^2)
    exact three_digits s r j (by omega) (by omega) (by omega) prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401001.main := by
  intro squares remaining n _ misses
  by_contra! large
  let s := n.sqrt
  let r := n-s^2
  have below : s^2 ≤ n := Nat.sqrt_le' n
  have above : n < (s+1)^2 := Nat.lt_succ_sqrt' n
  have eqn : n = s^2+r := by dsimp [r]; omega
  have offset : r ≤ 2*s := by nlinarith only [eqn, above]
  rw [eqn] at large misses
  suffices HasBase (s^2+r) by
    obtain ⟨b, hb, fit, prime⟩ := this
    exact misses b hb fit prime
  by_cases zero : r=0
  · simpa [zero] using squares s (by simpa [zero] using large)
  by_cases band : r ≤ 256
  · exact square_band s r (by omega) band offset large
  apply remaining s r (by omega) offset large
  intro j h1 h2 h3 hp
  obtain ⟨b, hb, fit, prime⟩ := three_digits s r j h1 h2 h3 hp
  exact misses b hb fit prime

end OMA.R_oeis_a401001_R1
