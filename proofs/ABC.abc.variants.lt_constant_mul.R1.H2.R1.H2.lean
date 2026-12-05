import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

/-!
# Ellenberg's quartic ABC map

We prove hypothesis `H2` of reduction `ABC.abc.variants.lt_constant_mul.R1.H2.R1`.
Given a pairwise coprime positive triple `a + b = c`, we set `A = a ^ 4`,
`B = b * (c + a) * (c ^ 2 + a ^ 2)`, and `C = c ^ 4`. Then `A + B = C`, `{A, B, C}` is
pairwise coprime, `16 ∣ A * B * C`, and `ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c)`.
-/

namespace OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H2

private lemma radical_le_self {n : ℕ} (hn : 0 < n) : ABC.radical n ≤ n := by
  unfold ABC.radical
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private lemma radical_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ABC.radical (m * n) ≤ ABC.radical m * ABC.radical n := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have hinter : 1 ≤ (m.primeFactors ∩ n.primeFactors).prod id := by
    apply Finset.one_le_prod'
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
  have hle : (m.primeFactors ∪ n.primeFactors).prod id * 1 ≤
      (m.primeFactors ∪ n.primeFactors).prod id * (m.primeFactors ∩ n.primeFactors).prod id :=
    Nat.mul_le_mul_left _ hinter
  rw [mul_one, h] at hle
  exact hle

private lemma radical_pow4_mul {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ABC.radical (a ^ 4 * b * c ^ 4) = ABC.radical (a * b * c) := by
  unfold ABC.radical
  congr 1
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero 4 ha) hb) (pow_ne_zero 4 hc),
    Nat.primeFactors_mul (pow_ne_zero 4 ha) hb,
    Nat.primeFactors_pow a (by decide), Nat.primeFactors_pow c (by decide),
    Nat.primeFactors_mul (mul_ne_zero ha hb) hc, Nat.primeFactors_mul ha hb]

private lemma sixteen_dvd_prod {a b c : ℕ} (habc : a + b = c) :
    16 ∣ a ^ 4 * (b * (c + a) * (c ^ 2 + a ^ 2)) * c ^ 4 := by
  by_cases ha : a % 2 = 0
  · have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
    have h16 : 16 ∣ a ^ 4 := by simpa using pow_dvd_pow_of_dvd h2 4
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h16 _) _
  · by_cases hc : c % 2 = 0
    · have h2 : 2 ∣ c := Nat.dvd_of_mod_eq_zero hc
      have h16 : 16 ∣ c ^ 4 := by simpa using pow_dvd_pow_of_dvd h2 4
      exact dvd_mul_of_dvd_right h16 _
    · have ha_odd : a % 2 = 1 := by omega
      have hc_odd : c % 2 = 1 := by omega
      have h8 : 8 ∣ b * (c + a) := by
        have hsq : b * (c + a) + a ^ 2 = c ^ 2 := by
          rw [← habc]; ring
        have ha8 : a ^ 2 % 8 = 1 := by
          have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
          rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
        have hc8 : c ^ 2 % 8 = 1 := by
          have : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
          rcases this with h | h | h | h <;> rw [Nat.pow_mod, h] <;> decide
        have hmod := congrArg (· % 8) hsq
        rw [Nat.add_mod, ha8, hc8] at hmod
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have h2 : 2 ∣ c ^ 2 + a ^ 2 := by
        have hmod : (c ^ 2 + a ^ 2) % 2 = 0 := by
          rw [Nat.add_mod, Nat.pow_mod c, Nat.pow_mod a, ha_odd, hc_odd]
        exact Nat.dvd_of_mod_eq_zero hmod
      have h16B : 16 ∣ b * (c + a) * (c ^ 2 + a ^ 2) := by
        simpa using mul_dvd_mul h8 h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h16B _) _

end OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H2

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H2 := by
  intro a b c ha hb hc hcop habc
  let A : ℕ := a ^ 4
  let B : ℕ := b * (c + a) * (c ^ 2 + a ^ 2)
  let C : ℕ := c ^ 4
  have hApos : 0 < A := pow_pos ha 4
  have hBpos : 0 < B := mul_pos (mul_pos hb (by omega)) (by positivity)
  have hCpos : 0 < C := pow_pos hc 4
  have hsum : A + B = C := by
    dsimp only [A, B, C]
    rw [← habc]
    ring
  have hac_ne : a ≠ c := by omega
  have hcop_ac : a.Coprime c :=
    hcop (Set.mem_insert a _) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) hac_ne
  have hcop_AC : A.Coprime C := (hcop_ac.pow_left 4).pow_right 4
  have hcop_AB : A.Coprime B := by
    rw [← hsum] at hcop_AC
    exact Nat.coprime_self_add_right.mp hcop_AC
  have hcop_BC : B.Coprime C := by
    rw [← hsum]
    exact Nat.coprime_add_self_right.mpr hcop_AB.symm
  have hpair : ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hcop_AB
    · exact hcop_AC
    · exact hcop_AB.symm
    · exact absurd rfl hxy
    · exact hcop_BC
    · exact hcop_AC.symm
    · exact hcop_BC.symm
    · exact absurd rfl hxy
  have h16 : 16 ∣ A * B * C :=
    OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H2.sixteen_dvd_prod habc
  have hrad : ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c) := by
    have hsplit : A * B * C = ((c + a) * (c ^ 2 + a ^ 2)) * (a ^ 4 * b * c ^ 4) := by
      dsimp only [A, B, C]
      ring
    rw [hsplit]
    have hm_pos : 0 < (c + a) * (c ^ 2 + a ^ 2) := mul_pos (by omega) (by positivity)
    have hn_ne : a ^ 4 * b * c ^ 4 ≠ 0 := by positivity
    calc
      ABC.radical (((c + a) * (c ^ 2 + a ^ 2)) * (a ^ 4 * b * c ^ 4))
          ≤ ABC.radical ((c + a) * (c ^ 2 + a ^ 2)) * ABC.radical (a ^ 4 * b * c ^ 4) :=
        OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H2.radical_mul_le hm_pos.ne' hn_ne
      _ = ABC.radical ((c + a) * (c ^ 2 + a ^ 2)) * ABC.radical (a * b * c) := by
        rw [OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H2.radical_pow4_mul
          ha.ne' hb.ne' hc.ne']
      _ ≤ ((c + a) * (c ^ 2 + a ^ 2)) * ABC.radical (a * b * c) :=
        Nat.mul_le_mul_right _
          (OMA.Proof_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H2.radical_le_self hm_pos)
      _ ≤ 4 * c ^ 3 * ABC.radical (a * b * c) := by
        apply Nat.mul_le_mul_right
        have h1 : c + a ≤ 2 * c := by omega
        have h2 : c ^ 2 + a ^ 2 ≤ 2 * c ^ 2 := by nlinarith
        nlinarith
  exact ⟨A, B, C, hApos, hBpos, hCpos, hpair, hsum, rfl, rfl, h16, hrad⟩
