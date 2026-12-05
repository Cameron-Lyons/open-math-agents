import OMAReductions.R_oeis_a308324_R1

-- Step oeis-a308324.R1.H1: hypothesis H1 of reduction oeis-a308324.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ p q k l : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
--   1 < k → 1 < l → p^k-p = q^l-q → p^k-p ≤ 2184 →
--   p = 13 ∧ q = 3 ∧ k = 3 ∧ l = 7

private def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma mem_smallOddPrimes {p : ℕ} (hp : p.Prime) (ho : Odd p) (hle : p ≤ 47) :
    p ∈ smallOddPrimes := by
  have hp3 : 3 ≤ p := by
    rcases ho with ⟨t, ht⟩
    have := hp.two_le
    omega
  interval_cases p <;> first | decide | (exfalso; exact (by decide : ¬ Nat.Prime _) hp)

private def checkAll : Bool :=
  smallOddPrimes.all fun p =>
    (List.range 5).all fun k =>
      if k < 2 then true
      else
        let lhs := p ^ k - p
        if lhs > 2184 then true
        else
          smallOddPrimes.all fun q =>
            if q ≥ p then true
            else
              (List.range 8).all fun l =>
                if l < 2 then true
                else
                  if q ^ l - q == lhs then
                    p == 13 && q == 3 && k == 3 && l == 7
                  else true

private lemma checkAll_true : checkAll = true := by decide

theorem OMA.solution : OMA.R_oeis_a308324_R1.H1 := by
  intro p q k l hp hq hop hoq hqp hk hl heq hle
  have hq3 : 3 ≤ q := by
    rcases hoq with ⟨t, ht⟩
    have := hq.two_le
    omega
  have hp5 : 5 ≤ p := by
    rcases hop with ⟨t, ht⟩
    omega
  have hp47 : p ≤ 47 := by
    by_contra h
    have h48 : 48 ≤ p := by omega
    have h2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have : 48 * 48 ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h48 h48
    have : p ^ 2 - p ≤ p ^ k - p := Nat.sub_le_sub_right h2 p
    have : 2256 ≤ p ^ 2 - p := by
      have : p * (p - 1) = p ^ 2 - p := by rw [Nat.mul_sub_one, pow_two]
      have : 48 * 47 ≤ p * (p - 1) := Nat.mul_le_mul h48 (by omega)
      omega
    omega
  have hk4 : k < 5 := by
    by_contra h
    have h5 : 5 ≤ k := by omega
    have h1 : 5 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp5 5
    have h2 : p ^ 5 ≤ p ^ k := Nat.pow_le_pow_right hp.pos h5
    have : 3125 ≤ p ^ k := by omega
    omega
  have hl7 : l < 8 := by
    by_contra h
    have h8 : 8 ≤ l := by omega
    have h1 : 3 ^ 8 ≤ q ^ 8 := Nat.pow_le_pow_left hq3 8
    have h2 : q ^ 8 ≤ q ^ l := Nat.pow_le_pow_right hq.pos h8
    have : 6561 ≤ q ^ l := by omega
    omega
  have hp_mem : p ∈ smallOddPrimes := mem_smallOddPrimes hp hop hp47
  have hq_mem : q ∈ smallOddPrimes := mem_smallOddPrimes hq hoq (by omega)
  have h1 := List.all_eq_true.1 checkAll_true p hp_mem
  have h2 := List.all_eq_true.1 h1 k (List.mem_range.2 hk4)
  have hk_not : ¬ k < 2 := by omega
  simp only [hk_not, ↓reduceIte] at h2
  have hle_not : ¬ p ^ k - p > 2184 := by omega
  simp only [hle_not, ↓reduceIte] at h2
  have h3 := List.all_eq_true.1 h2 q hq_mem
  have hqp_not : ¬ q ≥ p := by omega
  simp only [hqp_not, ↓reduceIte] at h3
  have h4 := List.all_eq_true.1 h3 l (List.mem_range.2 hl7)
  have hl_not : ¬ l < 2 := by omega
  simp only [hl_not, ↓reduceIte] at h4
  have heq_beq : (q ^ l - q == p ^ k - p) = true := beq_iff_eq.2 heq.symm
  simp only [heq_beq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h4
  exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩
