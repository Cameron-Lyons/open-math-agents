import OMAReductions.R_oeis_a186267_R1

-- Credit: @Cameron-Lyons

open OMA.S_oeis_a186267

private lemma tested_value {t j r a : ℕ} (hj : j ≤ t) (hr : (t-j) % 3 = r)
    (ha : (r = 0 ∧ a = 0) ∨ (r = 1 ∧ a = 2) ∨ (r = 2 ∧ a = 6)) :
    (((t-j+1 : ℕ) : ℤ) + f (t-j+1)).natAbs = t+a-j := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    have hidx : (t-j+1+2) % 3 = (t-j) % 3 := by omega
    simp [f, hidx, hr] <;> omega

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht hlen tests
  have hroot : 1 ≤ Nat.sqrt (t+6) := Nat.le_sqrt.mpr (by omega)
  have exclude {m j r a : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j)
      (hmax : j ≤ 3 * Nat.sqrt (t+6)) (hdj : m ∣ j) (hda : m ∣ t+a)
      (hr : (t-j) % 3 = r)
      (ha : (r = 0 ∧ a = 0) ∨ (r = 1 ∧ a = 2) ∨ (r = 2 ∧ a = 6)) : False := by
    have hc := tests j hj hmax
    rw [tested_value (by omega) hr ha] at hc
    exact Nat.not_coprime_of_dvd_of_dvd (by omega) hdj (Nat.dvd_sub hda hdj) hc
  -- The test j = 3 rules out the first two residues of t.
  have htmod : t % 3 = 2 := by
    by_contra! h
    have cases : t % 3 = 0 ∨ t % 3 = 1 := by omega
    rcases cases with h | h
    · exact exclude (m := 3) (j := 3) (r := 0) (a := 0)
        (by decide) (by decide) (by omega) (dvd_refl _) (by omega) (by omega) (by decide)
    · exact exclude (m := 3) (j := 3) (r := 1) (a := 2)
        (by decide) (by decide) (by omega) (dvd_refl _) (by omega) (by omega) (by decide)
  have prime_at (r a : ℕ) (ha : (r = 0 ∧ a = 0) ∨ (r = 1 ∧ a = 2) ∨ (r = 2 ∧ a = 6)) :
      (t+a).Prime := by
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro m hm hsmall hd
    have hb : m ≤ Nat.sqrt (t+6) := hsmall.trans (Nat.sqrt_le_sqrt (by omega))
    have hmod : m % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ t+a := dvd_trans (Nat.dvd_of_mod_eq_zero h) hd
      omega
    -- A multiple of m occurs in each of the three phases.
    have phase : (t-m) % 3 = r ∨ (t-2*m) % 3 = r ∨ (t-3*m) % 3 = r := by
      obtain ⟨u, hu⟩ : ∃ u, t = 3*u + 2 := ⟨t/3, by omega⟩
      have hres : (∃ v, m = 3*v+1) ∨ (∃ v, m = 3*v+2) := by
        by_cases h : m % 3 = 1
        · exact Or.inl ⟨m/3, by omega⟩
        · exact Or.inr ⟨m/3, by omega⟩
      rcases hres with ⟨v, hv⟩ | ⟨v, hv⟩ <;>
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rcases phase with h | h | h
    · exact exclude hm (by omega) (by omega) (dvd_refl _) hd h ha
    · exact exclude hm (by omega) (by omega) (dvd_mul_left _ _) hd h ha
    · exact exclude hm (by omega) (by omega) (dvd_mul_left _ _) hd h ha
  exact ⟨prime_at 0 0 (by decide), prime_at 1 2 (by decide), prime_at 2 6 (by decide)⟩
