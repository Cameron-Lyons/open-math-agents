import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1

-- Step Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R1.H2: hypothesis H2 of reduction Erdos393.erdos_393.variants.infinitely_often_one.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ a b : ℕ, a < b → a.Coprime b → (b - a).Coprime (a * b)

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H2 := by
  intro a b hab hcop
  refine Nat.Coprime.mul_right ?_ ?_
  · rw [Nat.Coprime]
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have h1 : p ∣ b - a := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have h3 : p ∣ b := by
      rw [← Nat.sub_add_cancel hab.le]
      exact dvd_add h1 h2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2 h3)
  · rw [Nat.Coprime]
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have h1 : p ∣ b - a := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ b := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have h3 : p ∣ a := by
      have ha : a = b - (b - a) := by omega
      rw [ha]
      exact Nat.dvd_sub h2 h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3 h2)
