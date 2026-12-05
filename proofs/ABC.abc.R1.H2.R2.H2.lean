import OMAReductions.R_ABC_abc_R1_H2_R2

/-!
# Proof of ABC.abc.R1.H2.R2.H2 (Ellenberg's quartic map)

Given a positive pairwise-coprime triple `a + b = c`, set `A = a ^ 4`, `C = c ^ 4`, and
`B = b * (c + a) * (c ^ 2 + a ^ 2)`. Then `A + B = C`, `{A, B, C}` is pairwise coprime,
`16 ∣ A * B * C` (since every odd fourth power is `1 mod 16`), and every prime factor of
`A * B * C` divides either `a * b * c` or `(c + a) * (c ^ 2 + a ^ 2) ≤ 4 * c ^ 3`.
-/

namespace OMA.P_ABC_abc_R1_H2_R2_H2

private lemma odd_pow_four_mod_16 {x : ℕ} (hx : x % 2 = 1) : x ^ 4 % 16 = 1 := by
  rw [Nat.pow_mod]
  have hlt : x % 16 < 16 := Nat.mod_lt x (by decide)
  have hodd : (x % 16) % 2 = 1 := by omega
  interval_cases h : x % 16 <;> simp_all

private lemma prod_union_le_mul (S T : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    (∏ p ∈ S ∪ T, p) ≤ (∏ p ∈ S, p) * (∏ p ∈ T, p) := by
  have hinter : 1 ≤ ∏ p ∈ S ∩ T, p :=
    Finset.one_le_prod' fun p hp => hS p (Finset.mem_inter.mp hp).1
  have h := Finset.prod_union_inter (s₁ := S) (s₂ := T) (f := fun p => p)
  calc ∏ p ∈ S ∪ T, p
      ≤ (∏ p ∈ S ∪ T, p) * (∏ p ∈ S ∩ T, p) := Nat.le_mul_of_pos_right _ (by omega)
    _ = (∏ p ∈ S, p) * (∏ p ∈ T, p) := h

private lemma radical_le_self {m : ℕ} (hm : 0 < m) : ABC.radical m ≤ m := by
  unfold ABC.radical
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

end OMA.P_ABC_abc_R1_H2_R2_H2

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R2.H2 := by
  intro a b c ha hb hc hcop hsum
  let A : ℕ := a ^ 4
  let B : ℕ := b * (c + a) * (c ^ 2 + a ^ 2)
  let C : ℕ := c ^ 4
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  have hABC_sum : A + B = C := by
    dsimp only [A, B, C]
    rw [← hsum]
    ring
  have hac : a.Coprime c :=
    hcop (by simp : a ∈ ({a, b, c} : Set ℕ)) (by simp) (by omega)
  have hAC : A.Coprime C := hac.pow 4 4
  have hAB : A.Coprime B := by
    rw [← hABC_sum] at hAC
    exact Nat.coprime_self_add_right.mp hAC
  have hABC_cop : ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
    rw [← hABC_sum]
    exact OMA.R_ABC_abc_R1_H2_R2.pairwise_coprime_triple A B hAB
  have h16 : 16 ∣ A * B * C := by
    by_cases ha2 : a % 2 = 0
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero ha2
      have h16A : 16 ∣ A := ⟨k ^ 4, by dsimp only [A]; rw [hk]; ring⟩
      exact dvd_trans h16A (dvd_trans (dvd_mul_right A B) (dvd_mul_right (A * B) C))
    · by_cases hc2 : c % 2 = 0
      · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hc2
        have h16C : 16 ∣ C := ⟨k ^ 4, by dsimp only [C]; rw [hk]; ring⟩
        exact dvd_trans h16C (dvd_mul_left C (A * B))
      · have hA16 : A % 16 = 1 := OMA.P_ABC_abc_R1_H2_R2_H2.odd_pow_four_mod_16 (by omega)
        have hC16 : C % 16 = 1 := OMA.P_ABC_abc_R1_H2_R2_H2.odd_pow_four_mod_16 (by omega)
        have hB16 : B % 16 = 0 := by omega
        have h16B : 16 ∣ B := Nat.dvd_of_mod_eq_zero hB16
        exact dvd_trans h16B (dvd_trans (dvd_mul_left B A) (dvd_mul_right (A * B) C))
  have hrad : ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c) := by
    let D : ℕ := (c + a) * (c ^ 2 + a ^ 2)
    have hDpos : 0 < D := by positivity
    have habc_ne : a * b * c ≠ 0 := by positivity
    have hD_ne : D ≠ 0 := hDpos.ne'
    have hsub : (A * B * C).primeFactors ⊆ (a * b * c).primeFactors ∪ D.primeFactors := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ A * B * C := Nat.dvd_of_mem_primeFactors hp
      have hrew : A * B * C = a ^ 4 * c ^ 4 * b * D := by
        dsimp only [A, B, C, D]; ring
      rw [hrew] at hdvd
      rw [Finset.mem_union]
      rcases hpp.dvd_mul.mp hdvd with hleft | hD
      · left
        rw [Nat.mem_primeFactors]
        refine ⟨hpp, ?_, habc_ne⟩
        rcases hpp.dvd_mul.mp hleft with hac4 | hb_d
        · rcases hpp.dvd_mul.mp hac4 with ha4 | hc4
          · exact dvd_trans (hpp.dvd_of_dvd_pow ha4)
              (dvd_trans (dvd_mul_right a b) (dvd_mul_right (a * b) c))
          · exact dvd_trans (hpp.dvd_of_dvd_pow hc4) (dvd_mul_left c (a * b))
        · exact dvd_trans hb_d (dvd_trans (dvd_mul_left b a) (dvd_mul_right (a * b) c))
      · right
        exact Nat.mem_primeFactors.mpr ⟨hpp, hD, hD_ne⟩
    have h1 : ABC.radical (A * B * C) ≤
        ∏ p ∈ (a * b * c).primeFactors ∪ D.primeFactors, p := by
      unfold ABC.radical
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
        rcases Finset.mem_union.mp hp with h | h
        · exact (Nat.prime_of_mem_primeFactors h).one_le
        · exact (Nat.prime_of_mem_primeFactors h).one_le
    have h2 : (∏ p ∈ (a * b * c).primeFactors ∪ D.primeFactors, p) ≤
        ABC.radical (a * b * c) * ABC.radical D := by
      unfold ABC.radical
      exact OMA.P_ABC_abc_R1_H2_R2_H2.prod_union_le_mul _ _ fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).one_le
    have h3 : ABC.radical D ≤ D := OMA.P_ABC_abc_R1_H2_R2_H2.radical_le_self hDpos
    have h4 : D ≤ 4 * c ^ 3 := by
      dsimp only [D]
      have hac_lt : a ≤ c := by omega
      have hca : c + a ≤ 2 * c := by omega
      have hsq : c ^ 2 + a ^ 2 ≤ 2 * c ^ 2 := by nlinarith
      calc (c + a) * (c ^ 2 + a ^ 2)
          ≤ (2 * c) * (2 * c ^ 2) := Nat.mul_le_mul hca hsq
        _ = 4 * c ^ 3 := by ring
    calc ABC.radical (A * B * C)
        ≤ ABC.radical (a * b * c) * ABC.radical D := h1.trans h2
      _ ≤ ABC.radical (a * b * c) * D := Nat.mul_le_mul_left _ h3
      _ ≤ ABC.radical (a * b * c) * (4 * c ^ 3) := Nat.mul_le_mul_left _ h4
      _ = 4 * c ^ 3 * ABC.radical (a * b * c) := Nat.mul_comm _ _
  exact ⟨A, B, C, hA, hB, hC, hABC_cop, hABC_sum, rfl, rfl, h16, hrad⟩
