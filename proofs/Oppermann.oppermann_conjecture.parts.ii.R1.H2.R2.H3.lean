import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2

-- Step Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2.H3: hypothesis H3 of reduction Oppermann.oppermann_conjecture.parts.ii.R1.H2.R2
-- Credit: @Cameron-Lyons
-- H3 := ∀ x : ℕ, 1000 < x →     (∑ n ∈ Ioo (x ^ 2) (x * (x + 1)) with ¬ n.Prime, (vonMangoldt n) ^ 2) ≤       (Real.log (↑(x * (x + 1)) : ℝ)) ^ 2 / 2

namespace OppermannH3Proof

open Finset ArithmeticFunction

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).minFac = p := by
  have hpk1 : p ^ k ≠ 1 := (one_lt_pow₀ hp.one_lt hk.ne').ne'
  have hmf : (p ^ k).minFac.Prime := Nat.minFac_prime hpk1
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  exact (Nat.prime_dvd_prime_iff_eq hmf hp).mp (hmf.dvd_of_dvd_pow hdvd)

private lemma factorization_prime_pow_self {p k : ℕ} (hp : p.Prime) :
    (p ^ k).factorization p = k := by
  rw [hp.factorization_pow, Finsupp.single_eq_same]

private lemma inv_sq_sum_le :
    ∀ m : ℕ, ∑ k ∈ Finset.Icc 3 (m + 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      1 / 2 - 1 / ((m + 2 : ℕ) : ℝ)
  | 0 => by
    simp
  | m + 1 => by
    have hIcc : Finset.Icc 3 (m + 1 + 2) = insert (m + 3) (Finset.Icc 3 (m + 2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 3 ∉ Finset.Icc 3 (m + 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    have ih := inv_sq_sum_le m
    have hpos1 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 3 : ℕ) : ℝ) ^ 2 ≤
        1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ hpos1.ne' hpos2.ne']
      have hnum : (1 : ℝ) * ((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) * 1 = 1 := by
        push_cast
        ring
      rw [hnum]
      apply one_div_le_one_div_of_le (mul_pos hpos1 hpos2)
      have hle : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
        exact_mod_cast (show m + 2 ≤ m + 3 by omega)
      nlinarith
    have hcast : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by
      norm_cast
    rw [hcast]
    linarith

private lemma exp_ge_three {x p k : ℕ} (hx : 1000 < x) (hp : p.Prime) (hk : 0 < k)
    (hnp : ¬ (p ^ k).Prime) (hlo : x ^ 2 < p ^ k) (hhi : p ^ k < x * (x + 1)) :
    3 ≤ k := by
  by_contra hlt
  have hk2 : k = 1 ∨ k = 2 := by omega
  rcases hk2 with rfl | rfl
  · rw [pow_one] at hnp
    exact hnp hp
  · have hxp : x < p := by nlinarith
    have hsq : (x + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

private lemma prime_pow_unique_per_exp {x p q k : ℕ} (hx : 1000 < x) (hk : 3 ≤ k)
    (hp1 : x ^ 2 < p ^ k) (hp2 : p ^ k < x * (x + 1))
    (hq1 : x ^ 2 < q ^ k) (hq2 : q ^ k < x * (x + 1)) :
    p = q := by
  have step : ∀ a b : ℕ, x ^ 2 < a ^ k → b ^ k < x * (x + 1) → a < b → False := by
    intro a b ha hb hab
    have h1 : a + 1 ≤ b := hab
    have hpow : (a + 1) ^ k ≤ b ^ k := Nat.pow_le_pow_left h1 k
    have hgap : a ^ k + a ^ (k - 1) ≤ (a + 1) ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      calc
        a ^ (m + 1) + a ^ m = (a + 1) * a ^ m := by
          rw [pow_succ']
          ring
        _ ≤ (a + 1) * (a + 1) ^ m :=
          Nat.mul_le_mul_left (a + 1) (Nat.pow_le_pow_left (Nat.le_succ a) m)
        _ = (a + 1) ^ (m + 1) := by rw [pow_succ']
    have hbig : x < a ^ (k - 1) := by
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, zero_pow (by omega : k ≠ 0)] at ha
        omega
      have hcube : x ^ 3 < (a ^ (k - 1)) ^ 3 := by
        have h1 : x ^ 3 < (x ^ 2) ^ 2 := by
          have h4 : (x ^ 2) ^ 2 = x ^ 3 * x := by ring
          rw [h4]
          exact lt_mul_of_one_lt_right (pow_pos (by omega) 3) (by omega)
        have h2 : (x ^ 2) ^ 2 < (a ^ k) ^ 2 := Nat.pow_lt_pow_left ha (by decide)
        have h3 : (a ^ k) ^ 2 ≤ (a ^ (k - 1)) ^ 3 := by
          rw [← pow_mul, ← pow_mul]
          exact Nat.pow_le_pow_right ha1 (by omega)
        exact lt_of_lt_of_le (lt_trans h1 h2) h3
      by_contra hle
      have hle' : a ^ (k - 1) ≤ x := by omega
      have := Nat.pow_le_pow_left hle' 3
      omega
    have : x * (x + 1) < b ^ k := by nlinarith
    omega
  rcases lt_trichotomy p q with hlt | heq | hgt
  · exact (step p q hp1 hq2 hlt).elim
  · exact heq
  · exact (step q p hq1 hp2 hgt).elim

end OppermannH3Proof

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2.H3 := by
  intro x hx
  open Finset ArithmeticFunction OppermannH3Proof in
  let I := Finset.Ioo (x ^ 2) (x * (x + 1))
  let S := I.filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  let M := x * (x + 1)
  have hsum_eq :
      (∑ n ∈ I with ¬ n.Prime, (vonMangoldt n) ^ 2) =
        ∑ n ∈ S, (vonMangoldt n) ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hnp : ¬ n.Prime
    · by_cases hpp : IsPrimePow n
      · simp [hnp, hpp]
      · have hv : vonMangoldt n = 0 := by
          rw [vonMangoldt_apply, if_neg hpp]
        simp [hnp, hpp, hv]
    · simp [hnp]
  rw [hsum_eq]
  let f : ℕ → ℕ := fun n => n.factorization n.minFac
  have hS_info : ∀ n ∈ S,
      n.minFac.Prime ∧ 3 ≤ f n ∧ n.minFac ^ f n = n ∧ f n ≤ M := by
    intro n hn
    obtain ⟨hI, hnp, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
    have hmf : n.minFac = p := by
      rw [← hpk]
      exact minFac_prime_pow hp hk
    have hf : f n = k := by
      dsimp only [f]
      rw [hmf, ← hpk]
      exact factorization_prime_pow_self hp
    have hk3 : 3 ≤ k := exp_ge_three hx hp hk (by rwa [hpk]) (by rwa [hpk]) (by rwa [hpk])
    have hkM : k ≤ M := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    exact ⟨hmf.symm ▸ hp, hf.symm ▸ hk3, by rw [hmf, hf, hpk], hf.symm ▸ hkM⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    have h1 := hS_info n₁ hn₁
    have h2 := hS_info n₂ hn₂
    obtain ⟨hI1, _, _⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hI2, _, _⟩ := Finset.mem_filter.mp hn₂
    obtain ⟨hlo1, hhi1⟩ := Finset.mem_Ioo.mp hI1
    obtain ⟨hlo2, hhi2⟩ := Finset.mem_Ioo.mp hI2
    have hmf_eq : n₁.minFac = n₂.minFac := by
      apply prime_pow_unique_per_exp hx h1.2.1
      · rwa [h1.2.2.1]
      · rwa [h1.2.2.1]
      · rw [hfeq, h2.2.2.1]; exact hlo2
      · rw [hfeq, h2.2.2.1]; exact hhi2
    rw [← h1.2.2.1, ← h2.2.2.1, hmf_eq, hfeq]
  have hLpos : (1 : ℝ) ≤ (M : ℝ) := by
    have : 1 ≤ M := by dsimp [M]; nlinarith
    exact_mod_cast this
  have hterm : ∀ n ∈ S,
      (vonMangoldt n) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 * ((1 : ℝ) / (f n : ℝ) ^ 2) := by
    intro n hn
    have hinfo := hS_info n hn
    obtain ⟨hI, _, hpp⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hhi⟩ := Finset.mem_Ioo.mp hI
    have hv : vonMangoldt n = Real.log (n.minFac : ℝ) := by
      rw [vonMangoldt_apply, if_pos hpp]
    rw [hv]
    have hp_pos : (0 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast hinfo.1.pos
    have hp_one : (1 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hinfo.1.one_le
    have hlogp_nonneg : 0 ≤ Real.log (n.minFac : ℝ) := Real.log_nonneg hp_one
    have hk_pos : (0 : ℝ) < (f n : ℝ) := by
      have : 0 < f n := by omega
      exact_mod_cast this
    have hmul_le : (f n : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (M : ℝ) := by
      rw [← Real.log_pow]
      have hcast : ((n.minFac : ℝ) ^ f n) = (n : ℝ) := by
        exact_mod_cast hinfo.2.2.1
      rw [hcast]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := by
          have := hinfo.2.2.1
          have := pow_pos hinfo.1.pos (f n)
          omega
        exact_mod_cast this
      exact Real.log_le_log hn_pos (by exact_mod_cast hhi.le)
    have hdiv_le : Real.log (n.minFac : ℝ) ≤ Real.log (M : ℝ) / (f n : ℝ) :=
      (le_div_iff₀ hk_pos).mpr (by linarith)
    have hsq : (Real.log (n.minFac : ℝ)) ^ 2 ≤ (Real.log (M : ℝ) / (f n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogp_nonneg hdiv_le 2
    rw [div_pow] at hsq
    calc
      (Real.log (n.minFac : ℝ)) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 / (f n : ℝ) ^ 2 := hsq
      _ = (Real.log (M : ℝ)) ^ 2 * ((1 : ℝ) / (f n : ℝ) ^ 2) := by ring
  have hsub : S.image f ⊆ Finset.Icc 3 M := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hinfo := hS_info n hn
    exact Finset.mem_Icc.mpr ⟨hinfo.2.1, hinfo.2.2.2⟩
  have hM2 : 2 ≤ M := by dsimp [M]; nlinarith
  have hsum_bound : ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 := by
    have h1 := inv_sq_sum_le (M - 2)
    rw [show M - 2 + 2 = M by omega] at h1
    have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  calc
    ∑ n ∈ S, (vonMangoldt n) ^ 2
        ≤ ∑ n ∈ S, (Real.log (M : ℝ)) ^ 2 * ((1 : ℝ) / (f n : ℝ) ^ 2) :=
      Finset.sum_le_sum hterm
    _ = (Real.log (M : ℝ)) ^ 2 * ∑ n ∈ S, (1 : ℝ) / (f n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
    _ = (Real.log (M : ℝ)) ^ 2 * ∑ k ∈ S.image f, (1 : ℝ) / (k : ℝ) ^ 2 := by
      congr 1
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ (Real.log (M : ℝ)) ^ 2 * ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (Real.log (M : ℝ)) ^ 2 * (1 / 2) := by
      exact mul_le_mul_of_nonneg_left hsum_bound (sq_nonneg _)
    _ = (Real.log (M : ℝ)) ^ 2 / 2 := by ring
