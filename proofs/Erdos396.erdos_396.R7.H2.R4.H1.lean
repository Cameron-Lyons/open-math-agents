import OMAReductions.R_Erdos396_erdos_396_R7_H2_R4
import Mathlib.Tactic

/-!
# Proof of Erdos396.erdos_396.R7.H2.R4.H1

Proves:
1. Subbarao's base-`p` digit-sum identity
   `(p - 1) * (Nat.centralBinom n).factorization p + (Nat.digits p (2 * n)).sum = 2 * (Nat.digits p n).sum`;
2. Shift-affine Kummer valuation invariance `(Nat.centralBinom (p * q + i)).factorization p =
   (Nat.centralBinom q).factorization p` for `2 * i < p`;
3. Prime-power `n + 1` carry bound `p ^ a ∣ n + 1 → a ≤ (Nat.centralBinom n).factorization p`.
-/

namespace ProofErdos396R7H2R4H1

open Finset

private lemma list_sum_le_ofDigits {p : ℕ} (hp : 1 ≤ p) :
    ∀ L : List ℕ, L.sum ≤ Nat.ofDigits p L
  | [] => by simp
  | d :: ds => by
    have ih := list_sum_le_ofDigits hp ds
    simp only [List.sum_cons, Nat.ofDigits]
    exact Nat.add_le_add_left (ih.trans (Nat.le_mul_of_pos_left _ hp)) d

private lemma digits_sum_le (p m : ℕ) (hp : 1 ≤ p) : (p.digits m).sum ≤ m := by
  have h1 := list_sum_le_ofDigits hp (p.digits m)
  rwa [Nat.ofDigits_digits p m] at h1

private lemma sub_one_mul_fac_factorial_add_digits {p m : ℕ} (hp : p.Prime) :
    (p - 1) * (Nat.factorial m).factorization p + (p.digits m).sum = m := by
  have h1 := Nat.sub_one_mul_factorization_factorial (n := m) hp
  have h2 := digits_sum_le p m hp.pos
  omega

private lemma centralBinom_digit_sum_identity (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  have hchoose_mul : Nat.centralBinom n * (Nat.factorial n * Nat.factorial n) =
      Nat.factorial (2 * n) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    calc
      Nat.centralBinom n * (Nat.factorial n * Nat.factorial n)
        = (2 * n).choose n * Nat.factorial n * Nat.factorial n := by
            rw [Nat.centralBinom, mul_assoc]
      _ = Nat.factorial (2 * n) := h
  have hfac_eq :
      (Nat.centralBinom n).factorization p + 2 * (Nat.factorial n).factorization p =
        (Nat.factorial (2 * n)).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hchoose_mul
    rw [Nat.factorization_mul (Nat.centralBinom_pos n).ne'
      (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  have hfn := sub_one_mul_fac_factorial_add_digits (m := n) hp
  have hf2n := sub_one_mul_fac_factorial_add_digits (m := 2 * n) hp
  nlinarith

private lemma mod_pow_succ_affine {p q i r : ℕ} (hp : 0 < p) (hi : i < p) :
    (p * q + i) % p ^ (r + 1) = p * (q % p ^ r) + i := by
  have hpr_pos : 0 < p ^ r := pow_pos hp r
  have hmod_lt : q % p ^ r < p ^ r := Nat.mod_lt q hpr_pos
  have hdecomp : p * q + i = (p * (q % p ^ r) + i) + p ^ (r + 1) * (q / p ^ r) := by
    have hq := (Nat.div_add_mod q (p ^ r)).symm
    calc
      p * q + i = p * (p ^ r * (q / p ^ r) + q % p ^ r) + i := by rw [← hq]
      _ = (p * (q % p ^ r) + i) + (p * p ^ r) * (q / p ^ r) := by ring
      _ = (p * (q % p ^ r) + i) + p ^ (r + 1) * (q / p ^ r) := by rw [pow_succ']
  have hrem_lt : p * (q % p ^ r) + i < p ^ (r + 1) := by
    have hle1 : q % p ^ r + 1 ≤ p ^ r := hmod_lt
    calc
      p * (q % p ^ r) + i < p * (q % p ^ r) + p := by omega
      _ = p * (q % p ^ r + 1) := by ring
      _ ≤ p * p ^ r := Nat.mul_le_mul_left p hle1
      _ = p ^ (r + 1) := (pow_succ' p r).symm
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

private lemma carry_succ_iff {p q i r : ℕ} (h2i : 2 * i < p) :
    p ^ (r + 1) ≤ (p * (q % p ^ r) + i) + (p * (q % p ^ r) + i) ↔
      p ^ r ≤ q % p ^ r + q % p ^ r := by
  constructor
  · intro h
    by_contra! hlt
    have hle1 : 2 * (q % p ^ r) + 1 ≤ p ^ r := by omega
    have hmul : p * (2 * (q % p ^ r) + 1) ≤ p * p ^ r := Nat.mul_le_mul_left p hle1
    rw [← pow_succ'] at hmul
    nlinarith
  · intro h
    have hmul : p * p ^ r ≤ p * (q % p ^ r + q % p ^ r) := Nat.mul_le_mul_left p h
    rw [← pow_succ'] at hmul
    nlinarith

private lemma shift_affine_invariance (p q i : ℕ) (hp : p.Prime) (h2i : 2 * i < p) :
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  have hi_lt : i < p := by omega
  let n := p * q + i
  let b := max (Nat.log p (n + n)) (Nat.log p (q + q) + 1) + 2
  have hnb : Nat.log p (n + n) < b := by dsimp [b]; omega
  have hqb : Nat.log p (q + q) < b - 1 := by dsimp [b]; omega
  rw [show Nat.centralBinom n = Nat.choose (n + n) n by rw [Nat.centralBinom, two_mul],
      show Nat.centralBinom q = Nat.choose (q + q) q by rw [Nat.centralBinom, two_mul],
      Nat.factorization_choose' hp hnb,
      Nat.factorization_choose' hp hqb]
  let Sn := (Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)
  let Sq := (Ico 1 (b - 1)).filter (fun r => p ^ r ≤ q % p ^ r + q % p ^ r)
  change Sn.card = Sq.card
  symm
  have h2b : 2 ≤ b := by dsimp [b]; omega
  refine Finset.card_nbij (fun r => r + 1) ?_ ?_ ?_
  · intro r hr
    dsimp only
    obtain ⟨hr_Ico, hr_car⟩ := mem_filter.mp hr
    obtain ⟨hr1, hrb⟩ := mem_Ico.mp hr_Ico
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp [n]
    rw [mod_pow_succ_affine hp.pos hi_lt]
    exact (carry_succ_iff h2i).mpr hr_car
  · intro r1 _ r2 _ heq
    dsimp only at heq
    omega
  · intro j hj
    obtain ⟨hj_Ico, hj_car⟩ := mem_filter.mp hj
    obtain ⟨hj1, hjb⟩ := mem_Ico.mp hj_Ico
    have hj_ne1 : j ≠ 1 := by
      rintro rfl
      dsimp [n] at hj_car
      rw [pow_one, show p * q + i = i + p * q by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hi_lt] at hj_car
      omega
    refine ⟨j - 1, ?_, ?_⟩
    · have hj_succ : j - 1 + 1 = j := by omega
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.sub_lt_sub_right hj1 hjb⟩, ?_⟩
      dsimp [n] at hj_car
      rw [← hj_succ, mod_pow_succ_affine hp.pos hi_lt] at hj_car
      exact (carry_succ_iff h2i).mp hj_car
    · dsimp only
      omega

private lemma pow_dvd_succ_le_centralBinom (p a n : ℕ) (hp : p.Prime) (hdvd : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  let b := max (Nat.log p (n + n)) a + 2
  have hnb : Nat.log p (n + n) < b := by dsimp [b]; omega
  rw [show Nat.centralBinom n = Nat.choose (n + n) n by rw [Nat.centralBinom, two_mul],
      Nat.factorization_choose' hp hnb]
  have hsub : Finset.Ico 1 (a + 1) ⊆
      (Finset.Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Ico.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by dsimp [b]; omega⟩, ?_⟩
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hpj_ge2 : 2 ≤ p ^ j :=
      (show 2 = 2 ^ 1 by decide) ▸ (Nat.pow_le_pow_left hp.two_le j).trans'
        (Nat.pow_le_pow_right (by decide) hj1)
    have hpj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ a)).trans hdvd
    have hrem : n % p ^ j = p ^ j - 1 := by
      obtain ⟨q, hq⟩ := hpj_dvd
      have hq_pos : 1 ≤ q := by
        refine Nat.pos_of_ne_zero fun hq0 => ?_
        rw [hq0, mul_zero] at hq
        omega
      have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
        have hmul : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
          calc
            p ^ j * (q - 1) + p ^ j = p ^ j * (q - 1 + 1) := by ring
            _ = p ^ j * q := by rw [Nat.sub_add_cancel hq_pos]
        omega
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hrem]
    omega
  calc
    a = (Finset.Ico 1 (a + 1)).card := by simp
    _ ≤ ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)).card :=
        Finset.card_le_card hsub

theorem prove_h1 : OMA.R_Erdos396_erdos_396_R7_H2_R4.H1 :=
  ⟨centralBinom_digit_sum_identity, shift_affine_invariance, pow_dvd_succ_le_centralBinom⟩

end ProofErdos396R7H2R4H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R4.H1 :=
  ProofErdos396R7H2R4H1.prove_h1
