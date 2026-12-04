import OMAReductions.R_mo_461219_R1_H1_R1

/-!
# Local neighbor divisor-sum test for MO 461219 (step R1.H1.R1.H1)

Suppose `p` is prime, `8 * k + 4 ≤ p`, `N + 1 = 2 * k * p ∨ N = 2 * k * p + 1`,
`p ∣ σ(N)`, and `N ≠ 0`. Then `k ≥ 1`, `N` is odd, and `4 * N < p ^ 2`.
Extracting a prime-power factor `q ^ e` of `N = q ^ e * M` (`¬ q ∣ M`) with `p ∣ σ(q ^ e)`:
* When `e = 1`, `2 * p ∣ q + 1`, so `p < q`. If `M = 1`, then `N = q` is prime and
  `N = 2 * k * p + 1` is impossible mod `2 * p`, leaving `N + 1 = 2 * k * p`.
  If `M > 1`, congruence mod `2 * p` forces `p < M`, contradicting `4 * N < p ^ 2`.
* When `e ≥ 2`, `(2 * p : ℤ) ∣ q ^ (e + 1) - 1` and `p < 2 * q ^ e`; for `q < p`
  congruence mod `2 * p` with `M ≠ q` forces `p < M`, again contradicting `4 * N < p ^ 2`.
-/

namespace MO461219LocalTest

open Finset

private def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private lemma sig_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    sig (a * b) = sig a * sig b := by
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hmul := hm.map_mul_of_coprime h
  simpa [sig, ArithmeticFunction.sigma_apply] using hmul

private lemma exists_prime_pow_dvd_sig {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → p ∣ sig n →
      ∃ q e M : ℕ, q.Prime ∧ 1 ≤ e ∧ ¬ q ∣ M ∧ n = q ^ e * M ∧ p ∣ sig (q ^ e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hpsig
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : p ∣ 1 := by simpa [sig] using hpsig
      exact False.elim (hp.not_dvd_one h1)
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      let e := n.factorization q
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq hn0 (Nat.minFac_dvd n)
      let Q := q ^ e
      let M := n / Q
      have hQdvd : Q ∣ n := Nat.ordProj_dvd n q
      have hneq : n = Q * M := (Nat.mul_div_cancel' hQdvd).symm
      have hqndvd : ¬ q ∣ M := Nat.not_dvd_ordCompl hq hn0
      have hcop : Q.Coprime M := (hq.coprime_iff_not_dvd.mpr hqndvd).pow_left e
      rw [hneq, sig_mul_coprime hcop] at hpsig
      rcases hp.dvd_mul.mp hpsig with hpQ | hpM
      · exact ⟨q, e, M, hq, he, hqndvd, hneq, hpQ⟩
      · have hM0 : M ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hneq
          exact hn0 hneq
        have hQgt1 : 1 < Q := one_lt_pow₀ hq.one_lt (by omega)
        have hMlt : M < n := by
          have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
          nlinarith [hneq]
        obtain ⟨q', e', M', hq', he', hq'M', hMeq, hpQ'⟩ := ih M hMlt hM0 hpM
        have hq'ne : q' ≠ q := by
          rintro rfl
          exact hqndvd (hMeq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
        have hq'Q : ¬ q' ∣ Q := by
          intro hdvd
          exact hq'ne ((Nat.prime_dvd_prime_iff_eq hq' hq).mp (hq'.dvd_of_dvd_pow hdvd))
        have hq'QM' : ¬ q' ∣ Q * M' := by
          intro hdvd
          rcases hq'.dvd_mul.mp hdvd with h1 | h2
          · exact hq'Q h1
          · exact hq'M' h2
        refine ⟨q', e', Q * M', hq', he', hq'QM', ?_, hpQ'⟩
        rw [hneq, hMeq]
        ring

private lemma sig_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    sig (q ^ e) = ∑ i ∈ range (e + 1), q ^ i := by
  simp [sig, Nat.divisors_prime_pow hq]

private lemma geom_int_identity (q : ℤ) (e : ℕ) :
    (q - 1) * (∑ i ∈ range (e + 1), q ^ i) = q ^ (e + 1) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma geom_lt_two_mul {q : ℕ} (hq : 3 ≤ q) (e : ℕ) :
    ∑ i ∈ range (e + 1), q ^ i < 2 * q ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
    calc ∑ i ∈ range (e + 1), q ^ i + q ^ (e + 1)
        < 2 * q ^ e + q ^ (e + 1) := Nat.add_lt_add_right ih _
      _ = q ^ e * 2 + q ^ e * q := by rw [pow_succ]; ring
      _ ≤ q ^ e * q + q ^ e * q :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (q ^ e) (by omega)) _
      _ = 2 * q ^ (e + 1) := by rw [pow_succ]; ring

end MO461219LocalTest

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1.H1 := by
  intro p N k hp h8k hNform hpsig hN0
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    rcases hNform with h1 | h2
    · omega
    · simp only [mul_zero] at h2
      subst h2
      have hp1 : p ∣ 1 := by simpa using hpsig
      exact hp.not_dvd_one hp1
  have hp12 : 12 ≤ p := by omega
  have hNodd : N % 2 = 1 := by
    rcases hNform with h1 | h2
    · have h1' : N + 1 = 2 * (k * p) := by linarith
      omega
    · have h2' : N = 2 * (k * p) + 1 := by linarith
      omega
  have h4N : 4 * N < p ^ 2 := by
    have hkp : (8 * k + 4) * p ≤ p * p := Nat.mul_le_mul_right p h8k
    have hNle : N ≤ 2 * k * p + 1 := by
      rcases hNform with h1 | h2 <;> linarith
    nlinarith
  obtain ⟨q, e, M, hq, he, hqndvd, hNeq, hpQ⟩ :=
    MO461219LocalTest.exists_prime_pow_dvd_sig hp N hN0 hpsig
  have hMpos : 0 < M := by
    by_contra hM0
    have hM0' : M = 0 := by omega
    rw [hM0', mul_zero] at hNeq
    exact hN0 hNeq
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · have h2N : 2 ∣ N := hNeq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) M
      omega
    · exact hodd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  by_cases he1 : e = 1
  · subst he1
    have hsig1 : MO461219LocalTest.sig (q ^ 1) = 1 + q := by
      rw [MO461219LocalTest.sig_prime_pow hq 1, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hsig1] at hpQ
    rw [pow_one] at hNeq
    have hcop2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h2pq : 2 * p ∣ q + 1 := by
      refine hcop2p.mul_dvd_of_dvd_of_dvd ⟨(q + 1) / 2, by omega⟩ ?_
      simpa [add_comm] using hpQ
    have hp_lt_q : p < q := by
      have hle : 2 * p ≤ q + 1 := Nat.le_of_dvd (by omega) h2pq
      omega
    by_cases hM1 : M = 1
    · subst hM1
      rw [mul_one] at hNeq
      subst hNeq
      refine ⟨hq, ?_⟩
      rcases hNform with h1 | h2
      · exact h1
      · exfalso
        have hdvd2 : 2 * p ∣ 2 := by
          obtain ⟨t, ht⟩ := h2pq
          refine ⟨t - k, ?_⟩
          have htk : k ≤ t := by nlinarith
          zify [htk]
          linarith
        have := Nat.le_of_dvd (by decide : 0 < 2) hdvd2
        omega
    · exfalso
      have h2pqZ : (2 * (p : ℤ)) ∣ (q : ℤ) + 1 := by exact_mod_cast h2pq
      have h2pqMZ : (2 * (p : ℤ)) ∣ ((q : ℤ) + 1) * (M : ℤ) := dvd_mul_of_dvd_left h2pqZ _
      have hp_lt_M : p < M := by
        rcases hNform with h1 | h2
        · have h1Z : (N : ℤ) + 1 = 2 * (k : ℤ) * (p : ℤ) := by exact_mod_cast h1
          have hNZ : (2 * (p : ℤ)) ∣ (N : ℤ) + 1 := ⟨k, by linarith⟩
          have hdiff : (2 * (p : ℤ)) ∣ ((q : ℤ) + 1) * (M : ℤ) - ((N : ℤ) + 1) := dvd_sub h2pqMZ hNZ
          have heqZ : ((q : ℤ) + 1) * (M : ℤ) - ((N : ℤ) + 1) = (M : ℤ) - 1 := by
            have hNZeq : (N : ℤ) = (q : ℤ) * (M : ℤ) := by exact_mod_cast hNeq
            linarith
          rw [heqZ] at hdiff
          have hleZ := Int.le_of_dvd (by omega : (0 : ℤ) < (M : ℤ) - 1) hdiff
          omega
        · have h2Z : (N : ℤ) = 2 * (k : ℤ) * (p : ℤ) + 1 := by exact_mod_cast h2
          have hNZ : (2 * (p : ℤ)) ∣ (N : ℤ) - 1 := ⟨k, by linarith⟩
          have hdiff : (2 * (p : ℤ)) ∣ ((q : ℤ) + 1) * (M : ℤ) - ((N : ℤ) - 1) := dvd_sub h2pqMZ hNZ
          have heqZ : ((q : ℤ) + 1) * (M : ℤ) - ((N : ℤ) - 1) = (M : ℤ) + 1 := by
            have hNZeq : (N : ℤ) = (q : ℤ) * (M : ℤ) := by exact_mod_cast hNeq
            linarith
          rw [heqZ] at hdiff
          have hleZ := Int.le_of_dvd (by omega : (0 : ℤ) < (M : ℤ) + 1) hdiff
          omega
      have hbig : p * p < q * M := Nat.mul_lt_mul'' hp_lt_q hp_lt_M
      nlinarith [hNeq]
  · exfalso
    have he2 : 2 ≤ e := by omega
    by_cases hqp : p ≤ q
    · have hq2 : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
      have hp2 : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqp 2
      have hQN : q ^ e ≤ N := hNeq ▸ Nat.le_mul_of_pos_right _ hMpos
      omega
    · have hqp' : q < p := by omega
      let S := ∑ i ∈ Finset.range (e + 1), q ^ i
      have hS_eq : MO461219LocalTest.sig (q ^ e) = S := MO461219LocalTest.sig_prime_pow hq e
      rw [hS_eq] at hpQ
      have hSpos : 0 < S := by
        dsimp [S]
        rw [Finset.sum_range_succ]
        positivity
      have hp_le_S : p ≤ S := Nat.le_of_dvd hSpos hpQ
      have hS_lt : S < 2 * q ^ e := MO461219LocalTest.geom_lt_two_mul hq3 e
      have hp_lt_2Q : p < 2 * q ^ e := lt_of_le_of_lt hp_le_S hS_lt
      have hqoddZ : (q : ℤ) % 2 = 1 := by exact_mod_cast hqodd
      have h2q1 : (2 : ℤ) ∣ (q : ℤ) - 1 := ⟨((q : ℤ) - 1) / 2, by omega⟩
      have hpSZ : (p : ℤ) ∣ (S : ℤ) := by exact_mod_cast hpQ
      have h2pZ : (2 * (p : ℤ)) ∣ (q : ℤ) ^ (e + 1) - 1 := by
        have hmul := mul_dvd_mul h2q1 hpSZ
        have hid : ((q : ℤ) - 1) * (S : ℤ) = (q : ℤ) ^ (e + 1) - 1 := by
          dsimp [S]
          push_cast
          exact MO461219LocalTest.geom_int_identity (q : ℤ) e
        rwa [hid] at hmul
      have hMq : M ≠ q := by
        rintro rfl
        exact hqndvd dvd_rfl
      have hNZeq : (N : ℤ) = (q : ℤ) ^ e * (M : ℤ) := by exact_mod_cast hNeq
      have hp_lt_M : p < M := by
        rcases hNform with h1 | h2
        · have h1Z : (N : ℤ) + 1 = 2 * (k : ℤ) * (p : ℤ) := by exact_mod_cast h1
          have hNZ : (2 * (p : ℤ)) ∣ (N : ℤ) + 1 := ⟨k, by linarith⟩
          have hd1 : (2 * (p : ℤ)) ∣ (q : ℤ) * ((N : ℤ) + 1) := dvd_mul_of_dvd_right hNZ _
          have hd2 : (2 * (p : ℤ)) ∣ ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) := dvd_mul_of_dvd_left h2pZ _
          have hdiff : (2 * (p : ℤ)) ∣ (q : ℤ) * ((N : ℤ) + 1) - ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) :=
            dvd_sub hd1 hd2
          have heqZ : (q : ℤ) * ((N : ℤ) + 1) - ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) = (M : ℤ) + (q : ℤ) := by
            rw [hNZeq, pow_succ]
            ring
          rw [heqZ] at hdiff
          have hleZ := Int.le_of_dvd (by omega : (0 : ℤ) < (M : ℤ) + (q : ℤ)) hdiff
          omega
        · have h2Z : (N : ℤ) = 2 * (k : ℤ) * (p : ℤ) + 1 := by exact_mod_cast h2
          have hNZ : (2 * (p : ℤ)) ∣ (N : ℤ) - 1 := ⟨k, by linarith⟩
          have hd1 : (2 * (p : ℤ)) ∣ (q : ℤ) * ((N : ℤ) - 1) := dvd_mul_of_dvd_right hNZ _
          have hd2 : (2 * (p : ℤ)) ∣ ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) := dvd_mul_of_dvd_left h2pZ _
          rcases lt_or_gt_of_ne hMq with hlt | hgt
          · have hsub : (2 * (p : ℤ)) ∣ (q : ℤ) * ((N : ℤ) - 1) - ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) :=
              dvd_sub hd1 hd2
            have heqZ : (q : ℤ) * ((N : ℤ) - 1) - ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) = (M : ℤ) - (q : ℤ) := by
              rw [hNZeq, pow_succ]
              ring
            rw [heqZ] at hsub
            have hsub' : (2 * (p : ℤ)) ∣ (q : ℤ) - (M : ℤ) := by
              simpa using hsub.neg_right
            have hleZ := Int.le_of_dvd (by omega : (0 : ℤ) < (q : ℤ) - (M : ℤ)) hsub'
            omega
          · have hsub : (2 * (p : ℤ)) ∣ (q : ℤ) * ((N : ℤ) - 1) - ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) :=
              dvd_sub hd1 hd2
            have heqZ : (q : ℤ) * ((N : ℤ) - 1) - ((q : ℤ) ^ (e + 1) - 1) * (M : ℤ) = (M : ℤ) - (q : ℤ) := by
              rw [hNZeq, pow_succ]
              ring
            rw [heqZ] at hsub
            have hleZ := Int.le_of_dvd (by omega : (0 : ℤ) < (M : ℤ) - (q : ℤ)) hsub
            omega
      have hbig : p * p < (2 * q ^ e) * M := Nat.mul_lt_mul'' hp_lt_2Q hp_lt_M
      nlinarith [hNeq]
