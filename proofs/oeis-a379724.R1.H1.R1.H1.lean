import OMAReductions.R_oeis_a379724_R1_H1_R1

-- Step oeis-a379724.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a379724.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ k : ℕ, 2 ≤ k → k.primeFactors.card ≤ 2 →
--   OMA.S_oeis_a379724.sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

private lemma sigma_prime_pow_mul {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) + 1 = p ^ (a + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction a with
  | zero =>
    have := hp.two_le
    simp
    omega
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hp1 : (p - 1) * p ^ (a + 1) + p ^ (a + 1) = p ^ (a + 1 + 1) := by
      have hsub : p - 1 + 1 = p := by
        have := hp.two_le
        omega
      calc
        (p - 1) * p ^ (a + 1) + p ^ (a + 1)
            = (p - 1 + 1) * p ^ (a + 1) := by ring
        _ = p * p ^ (a + 1) := by rw [hsub]
        _ = p ^ (a + 1 + 1) := (pow_succ' p (a + 1)).symm
    omega

private lemma almost_perfect_two_primes {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsig : ArithmeticFunction.sigma 1 (p ^ a * q ^ b) = 2 * (p ^ a * q ^ b) - 1) : False := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).2 (by omega)).pow a b
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hsig
  have hsp := sigma_prime_pow_mul hp a
  have hsq := sigma_prime_pow_mul hq b
  set Sp := ArithmeticFunction.sigma 1 (p ^ a)
  set Sq := ArithmeticFunction.sigma 1 (q ^ b)
  set P := p ^ a
  set Q := q ^ b
  have hPpos : p ≤ P := Nat.le_self_pow (by omega) p
  have hQpos : q ≤ Q := Nat.le_self_pow (by omega) q
  by_cases hp2 : p = 2
  · subst hp2
    have hX : Sp + 1 = 2 ^ (a + 1) := by simpa using hsp
    have h2P : 2 * P = 2 ^ (a + 1) := by
      dsimp only [P]
      rw [pow_succ']
    set X := 2 ^ (a + 1)
    have hXge : 4 ≤ X := by
      have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hSp_eq : Sp = X - 1 := by omega
    have hsig' : (X - 1) * Sq = X * Q - 1 := by
      rw [hSp_eq] at hsig
      have hmul : 2 * (P * Q) = X * Q := by rw [← mul_assoc, h2P]
      rw [hmul] at hsig
      exact hsig
    have hq3 : 3 ≤ q := by omega
    have hQge3 : 3 ≤ Q := hq3.trans hQpos
    have hqQ : q ^ (b + 1) = q * Q := by dsimp only [Q]; rw [pow_succ']
    rw [hqQ] at hsq
    have hSq_gt_Q : Q < Sq := by
      have hsub : (q - 1) * Sq + Sq = q * Sq := by
        have : q - 1 + 1 = q := by omega
        calc (q - 1) * Sq + Sq = (q - 1 + 1) * Sq := by ring
          _ = q * Sq := by rw [this]
      nlinarith
    have hXS : (X - 1) * Sq + Sq = X * Sq := by
      have : X - 1 + 1 = X := by omega
      calc (X - 1) * Sq + Sq = (X - 1 + 1) * Sq := by ring
        _ = X * Sq := by rw [this]
    have hXQ_pos : 1 ≤ X * Q := Nat.mul_pos (by omega) (by omega)
    have h1 : X * (Sq - Q) = Sq - 1 := by
      have hmul : X * (Sq - Q) + X * Q = X * Sq := by
        rw [← mul_add, Nat.sub_add_cancel hSq_gt_Q.le]
      omega
    have h2 : q * (Sq - Q) = Sq - 1 := by
      have hsub : (q - 1) * Sq + Sq = q * Sq := by
        have : q - 1 + 1 = q := by omega
        calc (q - 1) * Sq + Sq = (q - 1 + 1) * Sq := by ring
          _ = q * Sq := by rw [this]
      have hmul : q * (Sq - Q) + q * Q = q * Sq := by
        rw [← mul_add, Nat.sub_add_cancel hSq_gt_Q.le]
      omega
    have heq : X * (Sq - Q) = q * (Sq - Q) := h1.trans h2.symm
    have hXq : X = q := Nat.eq_of_mul_eq_mul_right (by omega : 0 < Sq - Q) heq
    have h2dvd : 2 ∣ q := by
      rw [← hXq]
      exact dvd_pow_self 2 (by omega)
    have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2dvd
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq5 : 5 ≤ q := by
      have hqo := hq.eq_two_or_odd'.resolve_left (by omega)
      rcases hqo with ⟨t, ht⟩
      omega
    have hpP : p ^ (a + 1) = p * P := by dsimp only [P]; rw [pow_succ']
    have hqQ : q ^ (b + 1) = q * Q := by dsimp only [Q]; rw [pow_succ']
    rw [hpP] at hsp
    rw [hqQ] at hsq
    have hSp_lt : 2 * Sp < 3 * P := by
      have h1 : 2 * ((p - 1) * Sp) < 2 * (p * P) := by omega
      have h2 : 2 * p ≤ 3 * (p - 1) := by omega
      have h3 : 2 * (p * P) ≤ 3 * (p - 1) * P := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right P h2
      have h4 : (p - 1) * (2 * Sp) < (p - 1) * (3 * P) := by
        have hl : (p - 1) * (2 * Sp) = 2 * ((p - 1) * Sp) := by ring
        have hr : (p - 1) * (3 * P) = 3 * (p - 1) * P := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    have hSq_lt : 4 * Sq < 5 * Q := by
      have h1 : 4 * ((q - 1) * Sq) < 4 * (q * Q) := by omega
      have h2 : 4 * q ≤ 5 * (q - 1) := by omega
      have h3 : 4 * (q * Q) ≤ 5 * (q - 1) * Q := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right Q h2
      have h4 : (q - 1) * (4 * Sq) < (q - 1) * (5 * Q) := by
        have hl : (q - 1) * (4 * Sq) = 4 * ((q - 1) * Sq) := by ring
        have hr : (q - 1) * (5 * Q) = 5 * (q - 1) * Q := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    have hprod_lt : 8 * (Sp * Sq) < 15 * (P * Q) := by
      have hmul : (2 * Sp) * (4 * Sq) < (3 * P) * (5 * Q) :=
        Nat.mul_lt_mul_of_lt_of_lt hSp_lt hSq_lt
      calc
        8 * (Sp * Sq) = (2 * Sp) * (4 * Sq) := by ring
        _ < (3 * P) * (5 * Q) := hmul
        _ = 15 * (P * Q) := by ring
    have hPQ15 : 15 ≤ P * Q := Nat.mul_le_mul (hp3.trans hPpos) (hq5.trans hQpos)
    omega

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1.H1 := by
  intro k hk hcard hsig
  have hk0 : k ≠ 0 := by omega
  have hsig' : ArithmeticFunction.sigma 1 k = 2 * k - 1 := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact hsig
  have hprod : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk0
  have hc0 : k.primeFactors.card ≠ 0 := by
    intro h0
    have hemp : k.primeFactors = ∅ := Finset.card_eq_zero.1 h0
    rw [hemp, Finset.prod_empty] at hprod
    omega
  have hc12 : k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 := by omega
  rcases hc12 with hc1 | hc2
  · rcases Finset.card_eq_one.1 hc1 with ⟨p, hp⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    rw [hp, Finset.prod_singleton] at hprod
    set a := k.factorization p
    by_cases hp2 : p = 2
    · exact ⟨a, by rw [← hprod, hp2]⟩
    · exfalso
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have hsp := sigma_prime_pow_mul hpp a
      rw [hprod, hsig'] at hsp
      have hp_pow : p ^ (a + 1) = p * k := by rw [pow_succ', hprod]
      rw [hp_pow] at hsp
      have hmul1 : (p - 1) * (2 * k - 1) + (p - 1) = (p - 1) * (2 * k) := by
        have h2k : 1 ≤ 2 * k := by omega
        calc (p - 1) * (2 * k - 1) + (p - 1)
            = (p - 1) * ((2 * k - 1) + 1) := by ring
          _ = (p - 1) * (2 * k) := by rw [Nat.sub_add_cancel h2k]
      have hmul2 : (p - 1) * (2 * k) + 2 * k = p * (2 * k) := by
        have : p - 1 + 1 = p := by omega
        calc (p - 1) * (2 * k) + 2 * k = (p - 1 + 1) * (2 * k) := by ring
          _ = p * (2 * k) := by rw [this]
      have hmul3 : p * (2 * k) = 2 * (p * k) := by ring
      have heq : p * k + 2 = 2 * k + p := by omega
      nlinarith
  · exfalso
    rcases Finset.card_eq_two.1 hc2 with ⟨p, q, hpq, hset⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self p {q})
    have hqp : q.Prime :=
      Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hpa : 1 ≤ k.factorization p :=
      (hpp.dvd_iff_one_le_factorization hk0).1
        (Nat.dvd_of_mem_primeFactors (hset ▸ Finset.mem_insert_self p {q}))
    have hqb : 1 ≤ k.factorization q :=
      (hqp.dvd_iff_one_le_factorization hk0).1
        (Nat.dvd_of_mem_primeFactors (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    rw [hset, Finset.prod_pair hpq] at hprod
    rw [← hprod] at hsig'
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact almost_perfect_two_primes hpp hqp hlt hpa hqb hsig'
    · rw [mul_comm] at hsig'
      exact almost_perfect_two_primes hqp hpp hgt hqb hpa hsig'
