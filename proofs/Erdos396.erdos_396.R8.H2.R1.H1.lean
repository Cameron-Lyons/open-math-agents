import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1

namespace OMA.P_Erdos396_erdos_396_R8_H2_R1_H1

open scoped BigOperators
open Finset

private lemma factorization_centralBinom_eq_sum (p n b : ℕ) (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p =
      ∑ k ∈ Finset.Ico 1 b, ((2 * n) / p ^ k - 2 * (n / p ^ k)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcb_ne : Nat.centralBinom n ≠ 0 := Nat.centralBinom_ne_zero n
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hmul : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose]
    linarith [h]
  have hval_add : (Nat.centralBinom n).factorization p + 2 * (n.factorial).factorization p =
      ((2 * n).factorial).factorization p := by
    have h := congrArg (fun m => m.factorization p) hmul
    simp only [Nat.factorization_mul hcb_ne (mul_ne_zero hfac_ne hfac_ne),
      Nat.factorization_mul hfac_ne hfac_ne, Finsupp.add_apply] at h
    omega
  have hv2n : ((2 * n).factorial).factorization p = ∑ k ∈ Finset.Ico 1 b, (2 * n) / p ^ k := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hb]
  have hvn : (n.factorial).factorization p = ∑ k ∈ Finset.Ico 1 b, n / p ^ k := by
    have hb' : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
    rw [Nat.factorization_def _ hp, padicValNat_factorial hb']
  have hle : ∀ k ∈ Finset.Ico 1 b, 2 * (n / p ^ k) ≤ (2 * n) / p ^ k := by
    intro k _
    have hpos : 0 < p ^ k := pow_pos hp.pos k
    exact (Nat.le_div_iff_mul_le hpos).mpr (by
      calc 2 * (n / p ^ k) * p ^ k = 2 * ((n / p ^ k) * p ^ k) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ k)))
  have hsub_sum : ∑ k ∈ Finset.Ico 1 b, ((2 * n) / p ^ k - 2 * (n / p ^ k)) +
      2 * ∑ k ∈ Finset.Ico 1 b, (n / p ^ k) = ∑ k ∈ Finset.Ico 1 b, (2 * n) / p ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := hle k hk; omega
  omega

private lemma shift_affine_invariance :
    ∀ p q i : ℕ, p.Prime → 2 * i < p →
      (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  intro p q i hp h2i
  set b := Nat.log p (2 * (p * q + i)) + 2
  have hb1 : Nat.log p (2 * (p * q + i)) < b := by omega
  have hq_le : 2 * q ≤ 2 * (p * q + i) := by
    have : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos; omega
  have hb2 : Nat.log p (2 * q) < b :=
    lt_of_le_of_lt (Nat.log_mono_right hq_le) hb1
  have hdiv1 : (p * q + i) / p = q := by
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 : (2 * (p * q + i)) / p = 2 * q := by
    have heq : 2 * (p * q + i) = p * (2 * q) + 2 * i := by ring
    rw [heq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2i, add_zero]
  rw [factorization_centralBinom_eq_sum p (p * q + i) (b + 1) hp (by omega),
      factorization_centralBinom_eq_sum p q b hp hb2]
  -- Split off k = 1 from Ico 1 (b + 1), which has value 2*q - 2*q = 0, and shift k = j + 1!
  have hsplit : Finset.Ico 1 (b + 1) = insert 1 ((Finset.Ico 1 b).image (· + 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hk : k = 1
      · exact Or.inl hk
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
  have h1_not : 1 ∉ (Finset.Ico 1 b).image (· + 1) := by
    simp only [Finset.mem_image, Finset.mem_Ico]; rintro ⟨j, ⟨hj1, _⟩, hj⟩; omega
  rw [hsplit, Finset.sum_insert h1_not, pow_one, hdiv2, hdiv1, Nat.sub_self, zero_add]
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv2, hdiv1]

private lemma prime_pow_succ_carry_bound :
    ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 →
      a ≤ (Nat.centralBinom n).factorization p := by
  intro p a n hp hdvd
  set b := max (Nat.log p (2 * n) + 1) (a + 1)
  rw [factorization_centralBinom_eq_sum p n b hp (by omega)]
  have hsub : Finset.Ico 1 (a + 1) ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (by omega)
  have h1 : ∀ k ∈ Finset.Ico 1 (a + 1), 1 ≤ (2 * n) / p ^ k - 2 * (n / p ^ k) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hpk_dvd : p ^ k ∣ n + 1 := dvd_trans (pow_dvd_pow p (by omega)) hdvd
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hpk_ge2 : 2 ≤ p ^ k := by
      have h2 := hp.two_le
      calc 2 ≤ p := h2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk.1
    rcases hpk_dvd with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm
      · omega
    have hn_eq : n = (m - 1) * p ^ k + (p ^ k - 1) := by
      have hm' : n + 1 = m * p ^ k := by rw [hm, mul_comm]
      have : m * p ^ k = (m - 1) * p ^ k + p ^ k := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.succ_mul]
      omega
    have hdiv_n : n / p ^ k = m - 1 := by
      rw [hn_eq, Nat.mul_comm (m - 1), Nat.mul_add_div hpk_pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    have h2n_eq : 2 * n = (2 * (m - 1) + 1) * p ^ k + (p ^ k - 2) := by
      have : 2 * (p ^ k - 1) = p ^ k + (p ^ k - 2) := by omega
      calc 2 * n = 2 * ((m - 1) * p ^ k + (p ^ k - 1)) := by rw [← hn_eq]
        _ = 2 * (m - 1) * p ^ k + 2 * (p ^ k - 1) := by ring
        _ = 2 * (m - 1) * p ^ k + (p ^ k + (p ^ k - 2)) := by rw [this]
        _ = (2 * (m - 1) + 1) * p ^ k + (p ^ k - 2) := by ring
    have hdiv_2n : (2 * n) / p ^ k = 2 * (m - 1) + 1 := by
      rw [h2n_eq, Nat.mul_comm (2 * (m - 1) + 1), Nat.mul_add_div hpk_pos,
        Nat.div_eq_of_lt (by omega), add_zero]
    omega
  calc a = (Finset.Ico 1 (a + 1)).card := by simp
    _ = ∑ _k ∈ Finset.Ico 1 (a + 1), 1 := by simp
    _ ≤ ∑ k ∈ Finset.Ico 1 (a + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ k ∈ Finset.Ico 1 b, ((2 * n) / p ^ k - 2 * (n / p ^ k)) :=
        Finset.sum_le_sum_of_subset hsub

private lemma legendre_digit_sum (p : ℕ) (hp : p.Prime) :
    ∀ m : ℕ, (p - 1) * (m.factorial).factorization p + (p.digits m).sum = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hp1 : 1 < p := hp.one_lt
      have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp1
      have hfac_rec : (m.factorial).factorization p = m / p + ((m / p).factorial).factorization p := by
        have : Fact p.Prime := ⟨hp⟩
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        set b := Nat.log p m + 2
        have hb1 : Nat.log p m < b := by omega
        have hb2 : Nat.log p (m / p) < b - 1 := by
          have := Nat.log_div_base p m; omega
        rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
        have hsplit : Finset.Ico 1 b = insert 1 ((Finset.Ico 1 (b - 1)).image (· + 1)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hk : k = 1
            · exact Or.inl hk
            · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
        have h1_not : 1 ∉ (Finset.Ico 1 (b - 1)).image (· + 1) := by
          simp only [Finset.mem_image, Finset.mem_Ico]; rintro ⟨j, ⟨hj1, _⟩, hj⟩; omega
        rw [hsplit, Finset.sum_insert h1_not, pow_one,
            Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdig : (p.digits m).sum = m % p + (p.digits (m / p)).sum := by
        rw [Nat.digits_def' hp1 (Nat.pos_of_ne_zero hm0), List.sum_cons]
      have hih := ih (m / p) hlt
      have hmod : p * (m / p) + m % p = m := Nat.div_add_mod m p
      have hp2 : 1 ≤ p := hp.pos
      have hmul : (p - 1) * (m / p) + m / p = p * (m / p) := by
        calc (p - 1) * (m / p) + m / p = (p - 1 + 1) * (m / p) := by ring
          _ = p * (m / p) := by rw [Nat.sub_add_cancel hp2]
      rw [hfac_rec, hdig, Nat.mul_add]
      omega

private lemma digit_sum_identity :
    ∀ p n : ℕ, p.Prime →
      (p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum := by
  intro p n hp
  have hcb_ne : Nat.centralBinom n ≠ 0 := Nat.centralBinom_ne_zero n
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hmul : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose]; linarith [h]
  have hval_add : (Nat.centralBinom n).factorization p + 2 * (n.factorial).factorization p =
      ((2 * n).factorial).factorization p := by
    have h := congrArg (fun m => m.factorization p) hmul
    simp only [Nat.factorization_mul hcb_ne (mul_ne_zero hfac_ne hfac_ne),
      Nat.factorization_mul hfac_ne hfac_ne, Finsupp.add_apply] at h
    omega
  have hleg_n := legendre_digit_sum p hp n
  have hleg_2n := legendre_digit_sum p hp (2 * n)
  have hmul_sub : (p - 1) * (Nat.centralBinom n).factorization p +
      2 * ((p - 1) * (n.factorial).factorization p) =
      (p - 1) * ((2 * n).factorial).factorization p := by
    have := congrArg ((p - 1) * ·) hval_add
    linarith [this]
  omega

private theorem h1_80340 :
    ∀ p q i : ℕ, p.Prime → 2 * i < p →
      (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p :=
  shift_affine_invariance

private theorem h1_80979 :
    (∀ p n : ℕ, p.Prime →
      (p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum) ∧
    ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 →
      a ≤ (Nat.centralBinom n).factorization p :=
  ⟨digit_sum_identity, prime_pow_succ_carry_bound⟩

private theorem h1_81906 :
    (∀ p q i : ℕ, p.Prime → 2 * i < p →
      (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p) ∧
    ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 →
      a ≤ (Nat.centralBinom n).factorization p :=
  ⟨shift_affine_invariance, prime_pow_succ_carry_bound⟩

end OMA.P_Erdos396_erdos_396_R8_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R1.H1 :=
  OMA.P_Erdos396_erdos_396_R8_H2_R1_H1.h1_81906
