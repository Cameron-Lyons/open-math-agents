import OMAReductions.R_oeis_a037225_R1_H4_R1

-- Step oeis-a037225.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a037225.R1.H4.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) → (2 * n + 1) % 4 = 1 →
--   (2 * n + 1).primeFactors.card ≤ 3 → (2 * n + 1).totient ≠ n

private lemma prod_primeFactors_of_squarefree {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have h1 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  conv_rhs => rw [← h1]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hge : 1 ≤ m.factorization p :=
    (hpp.dvd_iff_one_le_factorization hm0).1 (Nat.dvd_of_mem_primeFactors hp)
  have hle : m.factorization p ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ m.factorization p := by omega
    have hdvd : p * p ∣ m := by
      rw [← pow_two]
      exact (pow_dvd_pow p h2).trans (Nat.ordProj_dvd m p)
    exact (Nat.squarefree_iff_prime_squarefree.1 hsq) p hpp hdvd
  have heq : m.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma lehmer_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) :
    ¬ ((p * q).totient ∣ p * q - 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  rintro ⟨k, hk⟩
  have hq5 : 5 ≤ q := by
    have := hq.eq_two_or_odd'.resolve_left (by omega)
    rcases this with ⟨t, ht⟩
    omega
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  have hsub : (a + 1) * (b + 1) - 1 = a * b + a + b := by
    have : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
    omega
  simp only [Nat.add_sub_cancel] at hk
  rw [hsub] at hk
  have ha2 : 2 ≤ a := by omega
  have hb4 : 4 ≤ b := by omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> nlinarith
  have hlt : a * b + a + b < 2 * (a * b) := by nlinarith
  nlinarith

private lemma lehmer_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) :
    ¬ ((p * q * r).totient ∣ p * q * r - 1) := by
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  have hpr_cop : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 (by omega)
  have hqr_cop : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (by omega)
  have hpqr_cop : Nat.Coprime (p * q) r := Nat.Coprime.mul_left hpr_cop hqr_cop
  rw [Nat.totient_mul hpqr_cop, Nat.totient_mul hpq_cop,
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  rintro ⟨k, hk⟩
  have hpo : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hqo : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  have hro : Odd r := hr.eq_two_or_odd'.resolve_left (by omega)
  have hq5 : 5 ≤ q := by rcases hqo with ⟨t, ht⟩; omega
  have hr7 : 7 ≤ r := by rcases hro with ⟨t, ht⟩; omega
  obtain ⟨a, ha_eq⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, hc_eq⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  have hsub : (a + 1) * (b + 1) * (c + 1) - 1 =
      a * b * c + a * b + a * c + b * c + a + b + c := by
    have : (a + 1) * (b + 1) * (c + 1) =
        a * b * c + a * b + a * c + b * c + a + b + c + 1 := by ring
    omega
  have hk' : a * b * c + a * b + a * c + b * c + a + b + c = a * b * c * k := by
    rw [ha_eq, hb_eq, hc_eq] at hk
    simp only [Nat.add_sub_cancel] at hk
    rw [hsub] at hk
    exact hk
  have ha2 : 2 ≤ a := by omega
  have hb4 : 4 ≤ b := by omega
  have hc6 : 6 ≤ c := by omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  have hmain : 2 * (a * b * c) ≤ a * b * c + a * b + a * c + b * c + a + b + c := by
    rw [hk', mul_comm 2]
    exact Nat.mul_le_mul_left (a * b * c) hk2
  by_cases hp5 : 5 ≤ p
  · have hq7 : 7 ≤ q := by rcases hqo with ⟨t, ht⟩; omega
    have hr9 : 9 ≤ r := by rcases hro with ⟨t, ht⟩; omega
    have ha4 : 4 ≤ a := by omega
    have hb6 : 6 ≤ b := by omega
    have hc8 : 8 ≤ c := by omega
    have h1 : 8 * (a * b) ≤ a * b * c := by
      rw [mul_comm 8]; exact Nat.mul_le_mul_left (a * b) hc8
    have h2 : 6 * (a * c) ≤ a * b * c := by
      rw [show a * b * c = a * c * b by ring, mul_comm 6]; exact Nat.mul_le_mul_left (a * c) hb6
    have h3 : 4 * (b * c) ≤ a * b * c := by
      rw [show a * b * c = a * (b * c) by ring]; exact Nat.mul_le_mul_right (b * c) ha4
    have h4 : 48 * a ≤ a * b * c := by
      rw [show a * b * c = (b * c) * a by ring]
      exact Nat.mul_le_mul_right a (Nat.mul_le_mul hb6 hc8)
    have h5 : 32 * b ≤ a * b * c := by
      rw [show a * b * c = (a * c) * b by ring]
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul ha4 hc8)
    have h6 : 24 * c ≤ a * b * c := by
      rw [show a * b * c = (a * b) * c by ring]
      exact Nat.mul_le_mul_right c (Nat.mul_le_mul ha4 hb6)
    have hpos : 0 < a * b * c := by positivity
    omega
  · have hp_eq : p = 3 := by rcases hpo with ⟨t, ht⟩; omega
    have ha_eq2 : a = 2 := by omega
    by_cases hq7 : 7 ≤ q
    · have hr9 : 9 ≤ r := by rcases hro with ⟨t, ht⟩; omega
      have hb6 : 6 ≤ b := by omega
      have hc8 : 8 ≤ c := by omega
      have hbc : 6 * c ≤ b * c := Nat.mul_le_mul_right c hb6
      have hcb : 8 * b ≤ b * c := by rw [mul_comm 8]; exact Nat.mul_le_mul_left b hc8
      have hbc48 : 48 ≤ b * c := Nat.mul_le_mul hb6 hc8
      subst ha_eq2
      have h2bc : 2 * b * c = 2 * (b * c) := by ring
      rw [h2bc] at hmain
      omega
    · have hq_eq : q = 5 := by rcases hqo with ⟨t, ht⟩; omega
      have hb_eq4 : b = 4 := by omega
      subst hp_eq hq_eq ha_eq2 hb_eq4
      have hr15 : r ≤ 15 := by
        ring_nf at hmain
        omega
      interval_cases r
      · norm_num at hk; omega
      · norm_num at hr
      · norm_num at hr
      · norm_num at hr
      · norm_num at hk; omega
      · norm_num at hr
      · norm_num at hk; omega
      · norm_num at hr
      · norm_num at hr

private lemma lehmer_le_three {m : ℕ} (hm1 : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    (hnp : ¬ m.Prime) (hcard : m.primeFactors.card ≤ 3) : ¬ m.totient ∣ m - 1 := by
  have hm0 : m ≠ 0 := by omega
  have hprod : ∏ p ∈ m.primeFactors, p = m := prod_primeFactors_of_squarefree hm0 hsq
  have hc0 : m.primeFactors.card ≠ 0 := by
    intro h0
    have hemp : m.primeFactors = ∅ := Finset.card_eq_zero.1 h0
    rw [hemp, Finset.prod_empty] at hprod
    omega
  have hc1 : m.primeFactors.card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.1 h1 with ⟨p, hp⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    rw [hp, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ hpp)
  have hodd_p : ∀ p ∈ m.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have := hpp.two_le
    exact ⟨hpp, by omega⟩
  have h23 : m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 := by omega
  rcases h23 with h2 | h3
  · rcases Finset.card_eq_two.1 h2 with ⟨a, b, hab, hset⟩
    have ha := hodd_p a (hset ▸ Finset.mem_insert_self a {b})
    have hb := hodd_p b (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [hset, Finset.prod_pair hab] at hprod
    rw [← hprod]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact lehmer_two ha.1 hb.1 ha.2 hlt
    · rw [mul_comm]
      exact lehmer_two hb.1 ha.1 hb.2 hgt
  · rcases Finset.card_eq_three.1 h3 with ⟨a, b, c, hab, hac, hbc, hset⟩
    have ha := hodd_p a (hset ▸ by simp)
    have hb := hodd_p b (hset ▸ by simp)
    have hc := hodd_p c (hset ▸ by simp)
    have hprod_abc : a * b * c = m := by
      rw [hset, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc] at hprod
      linarith [hprod]
    rw [← hprod_abc]
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact lehmer_three ha.1 hb.1 hc.1 ha.2 h1 h3
    · rw [show a * b * c = a * c * b by ring]
      exact lehmer_three ha.1 hc.1 hb.1 ha.2 h2 h3
    · omega
    · rw [show a * b * c = c * a * b by ring]
      exact lehmer_three hc.1 ha.1 hb.1 hc.2 h2 h1
    · rw [show a * b * c = b * a * c by ring]
      exact lehmer_three hb.1 ha.1 hc.1 hb.2 h1 h2
    · omega
    · rw [show a * b * c = b * c * a by ring]
      exact lehmer_three hb.1 hc.1 ha.1 hb.2 h3 h2
    · rw [show a * b * c = c * b * a by ring]
      exact lehmer_three hc.1 hb.1 ha.1 hc.2 h3 h1

theorem OMA.solution : OMA.R_oeis_a037225_R1_H4_R1.H1 := by
  intro n hnsq _hmod hcard htot
  by_cases hn0 : n = 0
  · subst hn0
    norm_num at htot
  have hm1 : 1 < 2 * n + 1 := by omega
  by_cases hpr : (2 * n + 1).Prime
  · rw [Nat.totient_prime hpr] at htot
    omega
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hsq : Squarefree (2 * n + 1) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    exact hnsq ⟨p, hp, by simpa [pow_two] using hdvd⟩
  have hdvd : (2 * n + 1).totient ∣ (2 * n + 1) - 1 := by
    rw [htot]
    exact ⟨2, by omega⟩
  exact lehmer_le_three hm1 hodd hsq hpr hcard hdvd
