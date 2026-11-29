import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1

namespace OMA.P_Erdos1052_erdos_1052_R7_H2_R1_H1

open scoped BigOperators Classical
open Finset

private lemma one_le_prod_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, (1 : ℚ) ≤ f i) :
    (1 : ℚ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℚ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : (1 : ℚ) ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_unitary_eq_two_mul {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  have hn_pos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  let U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    have hprop_eq : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hdn⟩, hdvd, hcop⟩
        exact ⟨hdn.ne, ⟨hdvd, hn0⟩, hcop⟩
      · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
        have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hdvd
        exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdne⟩, hdvd, hcop⟩
    have hn_mem : n ∈ U := by
      simp only [U, Finset.mem_filter, Nat.mem_divisors, dvd_refl, hn0, ne_eq, not_false_eq_true,
        and_self, Nat.div_self hn_pos, Nat.coprime_one_right_eq_true]
    have h1 := hup.1
    rw [hprop_eq] at h1
    have h2 := Finset.sum_erase_add U (fun d => d) hn_mem
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_dvd_compl : ∀ S ∈ n.primeFactors.powerset,
      f S * f (n.primeFactors \ S) = n := by
    intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    simp only [f]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hf_cop : ∀ S ∈ n.primeFactors.powerset,
      (f S).Coprime (f (n.primeFactors \ S)) := by
    intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  have hf_mem_U : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hmul := hf_dvd_compl S hS
    have hcop := hf_cop S hS
    have hpos : 0 < f S := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hmul, h0, zero_mul])
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      calc n / f S = (f S * f (n.primeFactors \ S)) / f S := by rw [hmul]
        _ = f (n.primeFactors \ S) := Nat.mul_div_cancel_left _ hpos
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨f (n.primeFactors \ S), hmul.symm⟩, hn0⟩, hdiv ▸ hcop⟩
  have hf_inj : Set.InjOn f (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S1 hS1 S2 hS2 hfeq
    have hsub1 : S1 ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hS1)
    have hsub2 : S2 ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hS2)
    have hp_mem : ∀ S ⊆ n.primeFactors, ∀ p ∈ n.primeFactors, p ∣ f S ↔ p ∈ S := by
      intro S hsub p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · intro hdvd
        rw [hp_prime.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨q, hqS, hq⟩ := hdvd
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub hqS)
        have hd : p ∣ q := hp_prime.dvd_of_dvd_pow hq
        have heq : p = q := (hq_prime.eq_one_or_self_of_dvd p hd).resolve_left hp_prime.ne_one
        exact heq ▸ hqS
      · intro hpS
        have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact hp))
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hpS)
    ext p
    by_cases hp : p ∈ n.primeFactors
    · rw [← hp_mem S1 hsub1 p hp, ← hp_mem S2 hsub2 p hp, hfeq]
    · exact ⟨fun h => absurd (hsub1 h) hp, fun h => absurd (hsub2 h) hp⟩
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h0 => hn0 (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
      rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply]
      have hp_nd : ¬ p ∣ n / d := by
        intro hdiv
        have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hp1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_d hdiv
        rw [hcop.gcd_eq_one] at hp1
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hp1
      have h0 : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_nd
      omega
    calc f d.primeFactors
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  rw [Finset.prod_add]
  have hterm : ∀ S ∈ n.primeFactors.powerset,
      (∏ p ∈ S, p ^ n.factorization p) * (∏ _p ∈ n.primeFactors \ S, (1 : ℕ)) = f S := by
    intro S _; simp [f]
  rw [Finset.sum_congr rfl hterm]
  have hsum_img : ∑ d ∈ n.primeFactors.powerset.image f, d = ∑ S ∈ n.primeFactors.powerset, f S :=
    Finset.sum_image (f := id) hf_inj
  have himg : n.primeFactors.powerset.image f = U := by
    ext d; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨S, hS, rfl⟩; exact hf_mem_U S hS, hf_surj d⟩
  rw [← hsum_img, himg, hU_sum]

private lemma prod_one_add_inv_eq_two {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) = 2 := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have hprod_nat := prod_unitary_eq_two_mul hup
  have hn_prod : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hQ_prod : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = 2 * (n : ℚ) := by
    exact_mod_cast hprod_nat
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have htermQ : ∀ p ∈ n.primeFactors,
      (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) * ((p ^ n.factorization p : ℕ) : ℚ) =
      ((p ^ n.factorization p : ℕ) : ℚ) + 1 := by
    intro p hp
    have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    field_simp [hp0]
  have hmul : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) * (n : ℚ) = 2 * (n : ℚ) := by
    calc (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) * (n : ℚ)
        = (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) *
            (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by rw [hn_prod]
      _ = ∏ p ∈ n.primeFactors, ((1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) *
            ((p ^ n.factorization p : ℕ) : ℚ)) := Finset.prod_mul_distrib.symm
      _ = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) :=
            Finset.prod_congr rfl htermQ
      _ = 2 * (n : ℚ) := hQ_prod
  exact mul_right_cancel₀ hnQ hmul

private lemma odd_primeFactors_card_le {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod_nat := prod_unitary_eq_two_mul hup
  have h2n_val : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
    rw [padicValNat.mul (by norm_num) hn0, padicValNat.self (by norm_num)]; omega
  have hprod_val : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ n.factorization p + 1 ≠ 0) →
      padicValNat 2 (∏ p ∈ s, (p ^ n.factorization p + 1)) =
      ∑ p ∈ s, padicValNat 2 (p ^ n.factorization p + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hne
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 := hne a (Finset.mem_insert_self a s)
      have hs0 : ∏ p ∈ s, (p ^ n.factorization p + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => hne p (Finset.mem_insert_of_mem hp)
      rw [padicValNat.mul ha0 hs0, ih (fun p hp => hne p (Finset.mem_insert_of_mem hp))]
  have hsum_eq : ∑ p ∈ n.primeFactors, padicValNat 2 (p ^ n.factorization p + 1) = padicValNat 2 n + 1 := by
    rw [← hprod_val _ (fun _ _ => Nat.succ_ne_zero _), hprod_nat, h2n_val]
  have h1_le : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ padicValNat 2 (p ^ n.factorization p + 1) := by
    intro p hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hpow_odd : Odd (p ^ n.factorization p) := (hp_prime.odd_of_ne_two hp_ne2).pow
    have heven : 2 ∣ p ^ n.factorization p + 1 := by
      rcases hpow_odd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
    exact one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) heven
  calc (n.primeFactors.erase 2).card
      = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (p ^ n.factorization p + 1) :=
        Finset.sum_le_sum h1_le
    _ ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (p ^ n.factorization p + 1) :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset 2 _)
    _ = padicValNat 2 n + 1 := hsum_eq

private lemma prod_six_add_one_le (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    ∏ x ∈ s, (1 + ((6 * x + 1 : ℕ) : ℚ)⁻¹) ≤
    ∏ j ∈ Finset.Icc 1 s.card, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) := by
  let e := s.orderEmbOfFin rfl
  have hge : ∀ i : Fin s.card, i.1 + 1 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact hs (e ⟨0, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨0, hi⟩)
    | succ i ih =>
      have hi' : i < s.card := Nat.lt_of_succ_lt hi
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by simp [Fin.lt_def])
      have hprev : i + 1 ≤ e ⟨i, hi'⟩ := ih hi'
      change i + 1 + 1 ≤ e ⟨i + 1, hi⟩
      omega
  have hlhs : ∏ x ∈ s, (1 + ((6 * x + 1 : ℕ) : ℚ)⁻¹) =
      ∏ i : Fin s.card, (1 + ((6 * e i + 1 : ℕ) : ℚ)⁻¹) := by
    symm
    refine Finset.prod_bij (fun (i : Fin s.card) _ => e i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem s rfl i
    · intro i1 _ i2 _ h; exact e.injective h
    · intro x hx
      have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ _, hi⟩
    · intro _ _; rfl
  have hrhs : ∏ j ∈ Finset.Icc 1 s.card, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) =
      ∏ i : Fin s.card, (1 + ((6 * (i.1 + 1) + 1 : ℕ) : ℚ)⁻¹) := by
    symm
    refine Finset.prod_bij (fun (i : Fin s.card) _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩
    · intro i1 _ i2 _ h; ext; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  rw [hlhs, hrhs]
  refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
  have h1 : (0 : ℚ) < ((6 * (i.1 + 1) + 1 : ℕ) : ℚ) := by positivity
  have h2 : ((6 * (i.1 + 1) + 1 : ℕ) : ℚ) ≤ ((6 * e i + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 6 * (i.1 + 1) + 1 ≤ 6 * e i + 1 by have := hge i; omega)
  linarith [inv_anti₀ h1 h2]

private lemma prod_Icc_mono {a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.Icc 1 a, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) ≤
    ∏ j ∈ Finset.Icc 1 b, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) := by
  have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right hab
  rw [← Finset.prod_sdiff hsub]
  have hge1 : (1 : ℚ) ≤ ∏ j ∈ Finset.Icc 1 b \ Finset.Icc 1 a, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) :=
    one_le_prod_rat _ _ fun j _ => by
      have : (0 : ℚ) ≤ ((6 * j + 1 : ℕ) : ℚ)⁻¹ := by positivity
      linarith
  have hnn : (0 : ℚ) ≤ ∏ j ∈ Finset.Icc 1 a, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) :=
    Finset.prod_nonneg fun j _ => by positivity
  nlinarith

private lemma prod_10_lt :
    ∏ j ∈ Finset.Icc 1 10, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) < 8 / 5 := by
  decide +kernel

private lemma prod_49_lt :
    ∏ j ∈ Finset.Icc 1 49, (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) < 2048 / 1025 := by
  decide +kernel

private lemma core_ge_50 {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n)
    (ha2 : 2 ≤ padicValNat 2 n) (ha_even : Even (padicValNat 2 n))
    (hq_mod : ∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) :
    50 ≤ padicValNat 2 n := by
  by_contra hlt50
  have ha48 : padicValNat 2 n ≤ 48 := by
    rcases ha_even with ⟨m, hm⟩; omega
  have hn0 : n ≠ 0 := hup.2.ne'
  set a := padicValNat 2 n
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact dvd_of_one_le_padicValNat (by omega)
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hfull := prod_one_add_inv_eq_two hup
  rw [← Finset.mul_prod_erase n.primeFactors _ h2_mem, hfac2] at hfull
  have hodd_prod : ∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) =
      (2 ^ (a + 1) : ℚ) / ((2 ^ a : ℚ) + 1) := by
    have h2a_pos : (0 : ℚ) < (2 ^ a : ℚ) := by positivity
    have h2a1_ne : (2 ^ a : ℚ) + 1 ≠ 0 := by positivity
    have hfac : 1 + ((2 ^ a : ℕ) : ℚ)⁻¹ = ((2 ^ a : ℚ) + 1) / (2 ^ a : ℚ) := by
      push_cast; field_simp [h2a_pos.ne']
    rw [hfac] at hfull
    have hmul : (∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹)) *
        ((2 ^ a : ℚ) + 1) = (2 ^ (a + 1) : ℚ) := by
      have h1 : (((2 ^ a : ℚ) + 1) / (2 ^ a : ℚ)) *
          (∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹)) * (2 ^ a : ℚ) =
          2 * (2 ^ a : ℚ) := by rw [hfull]
      have h2 : (((2 ^ a : ℚ) + 1) / (2 ^ a : ℚ)) *
          (∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹)) * (2 ^ a : ℚ) =
          (∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹)) *
            ((2 ^ a : ℚ) + 1) := by field_simp [h2a_pos.ne']
      rw [← h2, h1, pow_succ]; ring
    exact (eq_div_iff h2a1_ne).mpr hmul
  let g : ℕ → ℕ := fun q => (q ^ n.factorization q) / 6
  have hg_eq : ∀ q ∈ n.primeFactors.erase 2, 6 * g q + 1 = q ^ n.factorization q := by
    intro q hq; have := (hq_mod q hq).2; dsimp [g]; omega
  have hg_pos : ∀ q ∈ n.primeFactors.erase 2, 1 ≤ g q := by
    intro q hq; have := (hq_mod q hq).1; have := (hq_mod q hq).2; dsimp [g]; omega
  have hg_inj : Set.InjOn g (n.primeFactors.erase 2 : Set ℕ) := by
    intro q1 hq1 q2 hq2 hgeq
    have hq1' := Finset.mem_coe.mp hq1
    have hq2' := Finset.mem_coe.mp hq2
    have hpow_eq : q1 ^ n.factorization q1 = q2 ^ n.factorization q2 := by
      rw [← hg_eq q1 hq1', ← hg_eq q2 hq2', hgeq]
    have hp1 : q1.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq1').2
    have hp2 : q2.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq2').2
    have he1 : 1 ≤ n.factorization q1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact (Finset.mem_erase.mp hq1').2))
    have hd1 : q1 ∣ q2 ^ n.factorization q2 := hpow_eq ▸ dvd_pow_self q1 (by omega)
    have hd2 : q1 ∣ q2 := hp1.dvd_of_dvd_pow hd1
    exact (hp2.eq_one_or_self_of_dvd q1 hd2).resolve_left hp1.ne_one
  let S : Finset ℕ := (n.primeFactors.erase 2).image g
  have hS_card : S.card = (n.primeFactors.erase 2).card := Finset.card_image_of_injOn hg_inj
  have hS_le : S.card ≤ a + 1 := by rw [hS_card]; exact odd_primeFactors_card_le hup
  have hS_pos : ∀ x ∈ S, 1 ≤ x := by
    intro x hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact hg_pos q hq
  have hprod_S : ∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℚ)⁻¹) =
      ∏ x ∈ S, (1 + ((6 * x + 1 : ℕ) : ℚ)⁻¹) := by
    rw [Finset.prod_image hg_inj]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [hg_eq q hq]
  have hupper : (2 ^ (a + 1) : ℚ) / ((2 ^ a : ℚ) + 1) ≤
      ∏ j ∈ Finset.Icc 1 (a + 1), (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) := by
    rw [← hodd_prod, hprod_S]
    exact (prod_six_add_one_le S hS_pos).trans (prod_Icc_mono hS_le)
  have hpow_mono : ∀ b c : ℕ, b ≤ c →
      (2 ^ (b + 1) : ℚ) / ((2 ^ b : ℚ) + 1) ≤ (2 ^ (c + 1) : ℚ) / ((2 ^ c : ℚ) + 1) := by
    intro b c hbc
    have hpb : (0 : ℚ) < (2 ^ b : ℚ) + 1 := by positivity
    have hpc : (0 : ℚ) < (2 ^ c : ℚ) + 1 := by positivity
    rw [div_le_div_iff₀ hpb hpc]
    have hle : (2 ^ b : ℚ) ≤ (2 ^ c : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hbc
    rw [pow_succ, pow_succ]
    linarith
  by_cases ha9 : a ≤ 9
  · have hlo : (8 / 5 : ℚ) ≤ (2 ^ (a + 1) : ℚ) / ((2 ^ a : ℚ) + 1) := by
      have := hpow_mono 2 a ha2; norm_num at this; exact this
    have hhi : ∏ j ∈ Finset.Icc 1 (a + 1), (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) < 8 / 5 :=
      lt_of_le_of_lt (prod_Icc_mono (by omega)) prod_10_lt
    linarith
  · have ha10 : 10 ≤ a := by omega
    have hlo : (2048 / 1025 : ℚ) ≤ (2 ^ (a + 1) : ℚ) / ((2 ^ a : ℚ) + 1) := by
      have := hpow_mono 10 a ha10; norm_num at this; exact this
    have hhi : ∏ j ∈ Finset.Icc 1 (a + 1), (1 + ((6 * j + 1 : ℕ) : ℚ)⁻¹) < 2048 / 1025 :=
      lt_of_le_of_lt (prod_Icc_mono (by omega)) prod_49_lt
    linarith

private theorem h1_82068 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → 6 ≤ padicValNat 2 n →
      Even (padicValNat 2 n) →
      (∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) →
      50 ≤ padicValNat 2 n :=
  fun _ hup _ ha6 ha_even hq => core_ge_50 hup (by omega) ha_even hq

private theorem h1_83591 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
      50 ≤ padicValNat 2 n := by
  intro n hup h5 h3
  have hn0 : n ≠ 0 := hup.2.ne'
  have hprod := prod_unitary_eq_two_mul hup
  have hcard_odd : 4 ≤ (n.primeFactors.erase 2).card := by
    have := Finset.card_erase_le (a := 2) (s := n.primeFactors)
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem h2]; omega
    · rw [Finset.erase_eq_of_notMem h2]; omega
  have ha_ge3 : 3 ≤ padicValNat 2 n := by
    have := odd_primeFactors_card_le hup; omega
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact dvd_of_one_le_padicValNat (by omega)
  have hnot3_factor : ∀ p ∈ n.primeFactors, ¬ 3 ∣ p ^ n.factorization p + 1 := by
    intro p hp hdiv
    have h1 : p ^ n.factorization p + 1 ∣ 2 * n := hprod ▸ Finset.dvd_prod_of_mem _ hp
    have h2 : 3 ∣ 2 * n := dvd_trans hdiv h1
    exact h3 ((Nat.Prime.dvd_mul Nat.prime_three).mp h2 |>.resolve_left (by norm_num))
  have ha_even : Even (padicValNat 2 n) := by
    have hnot3 := hnot3_factor 2 h2_mem
    rw [Nat.factorization_def n Nat.prime_two] at hnot3
    set a := padicValNat 2 n
    have hmod : ∀ m : ℕ, (2 ^ m) % 3 = if Even m then 1 else 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        by_cases hm : Even m
        · have hodd : ¬ Even (m + 1) := by rcases hm with ⟨k, rfl⟩; intro ⟨j, hj⟩; omega
          simp [hm, hodd]
        · have hev : Even (m + 1) := by
            rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
            · exact absurd h hm
            · exact ⟨k + 1, by omega⟩
          simp [hm, hev]
    by_contra hodd
    have h2mod : (2 ^ a) % 3 = 2 := by rw [hmod a, if_neg hodd]
    exact hnot3 (Nat.dvd_of_mod_eq_zero (by omega))
  have hq_mod : ∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1 := by
    intro q hq
    have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
    have hq_pf : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_ne3 : q ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hq_pf)
    have hq_ge5 : 5 ≤ q := by
      have := hq_prime.two_le
      have : q ≠ 4 := fun h => by rw [h] at hq_prime; norm_num at hq_prime
      omega
    have hodd : (q ^ n.factorization q) % 2 = 1 := by
      rcases (hq_prime.odd_of_ne_two hq_ne2).pow with ⟨k, hk⟩
      rw [hk]; omega
    have hnot3_q : ¬ 3 ∣ q ^ n.factorization q := by
      intro hdiv
      have := Nat.prime_three.dvd_of_dvd_pow hdiv
      have := (hq_prime.eq_one_or_self_of_dvd 3 this).resolve_left (by norm_num)
      exact hq_ne3 this.symm
    have hnot3_q1 : ¬ 3 ∣ q ^ n.factorization q + 1 := hnot3_factor q hq_pf
    have hmod3 : (q ^ n.factorization q) % 3 = 1 := by
      have h0 : (q ^ n.factorization q) % 3 ≠ 0 := fun h => hnot3_q (Nat.dvd_of_mod_eq_zero h)
      have h2 : (q ^ n.factorization q) % 3 ≠ 2 := fun h => hnot3_q1 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    have hmod6 : (q ^ n.factorization q) % 6 = 1 := by omega
    have he1 : 1 ≤ n.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact hq_pf))
    have hpow_ge5 : 5 ≤ q ^ n.factorization q :=
      le_trans hq_ge5 (Nat.le_self_pow (by omega) q)
    exact ⟨by omega, hmod6⟩
  exact core_ge_50 hup (by omega) ha_even hq_mod

end OMA.P_Erdos1052_erdos_1052_R7_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1.H1 :=
  OMA.P_Erdos1052_erdos_1052_R7_H2_R1_H1.h1_83591
