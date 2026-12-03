import OMAReductions.R_Erdos366_erdos_366_R3

-- Credit: @Cameron-Lyons
/-! The fullness implication in @dynamicwebpaige's reduction follows prime by prime. -/

private theorem product_valuation {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (r s p : ℕ) :
    (a ^ r * b ^ s).factorization p = r * a.factorization p + s * b.factorization p := by
  simp [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow]

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro A B X Y hA hB hX hY hfull
  constructor
  · intro p hp
    obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hprime.factorization_pos_of_dvd hn hdvd
    apply (hprime.pow_dvd_iff_le_factorization hn).mpr
    rw [product_valuation hA hX] at hpos ⊢
    omega
  · intro p hp
    obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hprime.factorization_pos_of_dvd hn hdvd
    apply (hprime.pow_dvd_iff_le_factorization hn).mpr
    rw [product_valuation hB hY] at hpos ⊢
    have hv : (B ^ 2 * Y).factorization p = 2 * B.factorization p + Y.factorization p := by
      simpa using product_valuation hB hY 2 1 p
    have hn' : B ^ 2 * Y ≠ 0 := by positivity
    have hp' : p ∣ B ^ 2 * Y := Nat.dvd_of_factorization_pos (by rw [hv]; omega)
    have htwo := (hprime.pow_dvd_iff_le_factorization hn').mp
      (hfull p (hprime.mem_primeFactors hp' hn'))
    rw [hv] at htwo
    omega
