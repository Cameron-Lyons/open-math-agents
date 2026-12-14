import OMAStatements.S_mo_208549
import Mathlib

namespace OMA.S_mo_208549

theorem avg_eq {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] [IsGalois K L] (x : L) :
    x - algebraMap K L (((Module.finrank K L : K))⁻¹ * Algebra.trace K L x) =
      ((Module.finrank K L : L))⁻¹ * ∑ σ : L ≃ₐ[K] L, (x - σ x) := by
  have hL : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hd : (Module.finrank K L : L) ≠ 0 :=
    Nat.cast_ne_zero.2 (Module.finrank_pos (R := K) (M := L)).ne'
  rw [map_mul, map_inv₀, map_natCast, trace_eq_sum_automorphisms, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

theorem conj_sub {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (x : L) (r : K) :
    σ x - x = σ (x - algebraMap K L r) + (algebraMap K L r - x) := by
  rw [map_sub, σ.commutes]
  ring

theorem part1 (K L : Type*) [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ) (p : Fin n → L) :
    ∃ q : Fin n → K,
      (∀ (v : AbsoluteValue L ℝ) (ε : ℝ),
        v (Module.finrank K L : L) = (Module.finrank K L : ℝ) →
        (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
        ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε) ∧
      (∀ (v : AbsoluteValue L ℝ),
        (∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
        v (Module.finrank K L : L) = 1 →
        (∀ (ε : ℝ), 0 ≤ ε →
          (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε) →
          ∀ j : Fin n, v (p j - algebraMap K L (q j)) ≤ ε) ∧
        ((∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
          ∀ (r : Fin n → K) (j : Fin n),
            v (p j - algebraMap K L (q j)) ≤ v (p j - algebraMap K L (r j)))) ∧
      (∀ (v : AbsoluteValue L ℝ) (r : Fin n → K) (ε : ℝ),
        (∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) →
        (∀ j : Fin n, v (p j - algebraMap K L (r j)) ≤ ε) →
        (∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ 2 * ε) ∧
        ((∀ x y : L, v (x + y) ≤ max (v x) (v y)) →
          ∀ (σ : L ≃ₐ[K] L) (j : Fin n), v (σ (p j) - p j) ≤ ε)) := by
  refine ⟨fun j => ((Module.finrank K L : K))⁻¹ * Algebra.trace K L (p j), ?_, ?_, ?_⟩
  · intro v ε hv h j
    have hd : (0 : ℝ) < Module.finrank K L :=
      Nat.cast_pos.2 (Module.finrank_pos (R := K) (M := L))
    rw [avg_eq, map_mul, map_inv₀, hv, inv_mul_le_iff₀ hd]
    calc v (∑ σ : L ≃ₐ[K] L, (p j - σ (p j)))
        ≤ ∑ σ : L ≃ₐ[K] L, v (p j - σ (p j)) := v.sum_le _ _
      _ ≤ ∑ σ : L ≃ₐ[K] L, ε :=
        Finset.sum_le_sum (fun σ _ => by rw [v.map_sub]; exact h σ j)
      _ = Module.finrank K L * ε := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          IsGalois.card_aut_eq_finrank, nsmul_eq_mul]
  · intro v hna hv1
    have core : ∀ (j : Fin n) (ε : ℝ), 0 ≤ ε → (∀ σ : L ≃ₐ[K] L, v (σ (p j) - p j) ≤ ε) →
        v (p j - algebraMap K L (((Module.finrank K L : K))⁻¹ * Algebra.trace K L (p j))) ≤ ε := by
      intro j ε hε h
      rw [avg_eq, map_mul, map_inv₀, hv1, inv_one, one_mul]
      exact Finset.sum_induction _ (fun x => v x ≤ ε)
        (fun a b ha hb => (hna a b).trans (max_le ha hb))
        (by rw [v.map_zero]; exact hε)
        (fun σ _ => by rw [v.map_sub]; exact h σ)
    refine ⟨fun ε hε h j => core j ε hε (fun σ => h σ j), fun hinv r j => ?_⟩
    refine core j _ (v.nonneg _) (fun σ => ?_)
    rw [conj_sub σ (p j) (r j)]
    exact (hna _ _).trans (max_le (hinv σ _).le (v.map_sub _ _).le)
  · intro v r ε hinv h
    refine ⟨fun σ j => ?_, fun hna σ j => ?_⟩
    · rw [conj_sub σ (p j) (r j)]
      have h1 := v.add_le (σ (p j - algebraMap K L (r j))) (algebraMap K L (r j) - p j)
      rw [hinv, v.map_sub (algebraMap K L (r j)) (p j)] at h1
      linarith [h j]
    · rw [conj_sub σ (p j) (r j)]
      exact (hna _ _).trans (max_le ((hinv σ _).le.trans (h j))
        ((v.map_sub _ _).le.trans (h j)))

theorem part2 (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (v : AbsoluteValue L ℝ)
    (hna : ∀ x y : L, v (x + y) ≤ max (v x) (v y))
    (hinv : ∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) (x y : L)
    (h : ∀ σ : L ≃ₐ[K] L, σ x ≠ x → v (y - x) < v (σ x - x)) :
    x ∈ IntermediateField.adjoin K ({y} : Set L) := by
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K ({y} : Set L)),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hy : σ y = y := hσ ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  by_contra hne
  have h1 := h σ hne
  have h2 : σ x - x = σ (x - y) + (y - x) := by
    rw [map_sub, hy]
    ring
  have h3 : v (σ x - x) ≤ v (y - x) := by
    rw [h2]
    exact (hna _ _).trans (max_le ((hinv σ _).le.trans (v.map_sub _ _).le) le_rfl)
  linarith

theorem part3 (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (v : AbsoluteValue L ℝ) (x : L) :
    x ∈ Set.range (algebraMap K L) ↔
      ∀ ε : ℝ, 0 < ε → ∀ σ : L ≃ₐ[K] L, v (σ x - x) < ε := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro h ε hε σ
    rw [h σ, sub_self, v.map_zero]
    exact hε
  · intro h σ
    have h0 : v (σ x - x) = 0 := by
      apply le_antisymm _ (v.nonneg _)
      by_contra hc
      push_neg at hc
      exact lt_irrefl _ (h _ hc σ)
    exact sub_eq_zero.1 (v.eq_zero.1 h0)

theorem part4 (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (α : ℝ) (c : ℚ),
      α ^ 2 = (c : ℝ) ∧
      (∀ r : ℚ, (r : ℝ) ≠ α) ∧
      |(-α) - α| < ε ∧
      ∀ q ∈ S, ∃ a b : ℤ,
        b ≠ 0 ∧ (4 * c : ℚ) = (a : ℚ) / (b : ℚ) ∧
        (q : ℤ) ^ (2 * N) ∣ a ∧ ¬ ((q : ℤ) ∣ b) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ∏ q ∈ S, q := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    exact Finset.prod_pos (fun q hq => (hS q hq).pos)
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ, P = Q ^ N := ⟨_, rfl⟩
  have hP : 0 < P := by
    rw [hPdef]
    exact pos_of_ne_zero (pow_ne_zero _ hQpos.ne')
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (P : ℝ) / ε)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Q * m + 1 := ⟨_, rfl⟩
  have hTpos : 0 < T := by omega
  have hmT : m ≤ T := by
    rw [hT]
    nlinarith
  have hTm : (m : ℝ) ≤ T := by exact_mod_cast hmT
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨Real.sqrt 2 * (P : ℝ) / (T : ℝ), 2 * (P : ℚ) ^ 2 / (T : ℚ) ^ 2, ?_, ?_, ?_, ?_⟩
  · push_cast
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro r hr
    have hirr : Irrational (Real.sqrt 2 * (P : ℝ) / (T : ℝ)) :=
      (irrational_sqrt_two.mul_natCast hP.ne').div_natCast hTpos.ne'
    exact hirr.ne_rat r hr.symm
  · have hs : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hα : 0 ≤ Real.sqrt 2 * (P : ℝ) / (T : ℝ) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hPR.le) hTR.le
    have e : -(Real.sqrt 2 * (P : ℝ) / (T : ℝ)) - Real.sqrt 2 * (P : ℝ) / (T : ℝ) =
        -((2 * Real.sqrt 2 * (P : ℝ)) / (T : ℝ)) := by ring
    have hα' : 0 ≤ (2 * Real.sqrt 2 * (P : ℝ)) / (T : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hPR.le) hTR.le
    rw [e, abs_neg, abs_of_nonneg hα', div_lt_iff₀ hTR]
    have h1 : 3 * (P : ℝ) < m * ε := (div_lt_iff₀ hε).1 hm
    have h2 := mul_le_mul_of_nonneg_right hs hPR.le
    have h3 := mul_le_mul_of_nonneg_left hTm hε.le
    linarith
  · intro q hq
    have hqQ : q ∣ Q := by
      rw [hQ]
      exact Finset.dvd_prod_of_mem _ hq
    refine ⟨8 * (P : ℤ) ^ 2, (T : ℤ) ^ 2, ?_, ?_, ?_, ?_⟩
    · exact pow_ne_zero 2 (by exact_mod_cast hTpos.ne')
    · push_cast
      ring
    · have h1 : q ^ N ∣ P := by
        rw [hPdef]
        exact pow_dvd_pow_of_dvd hqQ N
      have h2 : ((q ^ N : ℕ) : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.2 h1
      have h3 : (q : ℤ) ^ (2 * N) = ((q ^ N : ℕ) : ℤ) ^ 2 := by
        push_cast
        ring
      rw [h3]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h2 2) 8
    · intro hdvd
      have h1 : q ∣ T ^ 2 := by exact_mod_cast hdvd
      have h2 : q ∣ T := (hS q hq).dvd_of_dvd_pow h1
      rw [hT] at h2
      have h3 : q ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right hqQ m)).1 h2
      exact (hS q hq).one_lt.ne' (Nat.dvd_one.1 h3)

end OMA.S_mo_208549

theorem OMA.solution : type_of% @OMA.S_mo_208549.main :=
  ⟨fun K L _ _ _ _ _ _ n p => OMA.S_mo_208549.part1 K L n p,
   fun K L _ _ _ _ _ v hna hinv x y h => OMA.S_mo_208549.part2 K L v hna hinv x y h,
   fun K L _ _ _ _ _ v x => OMA.S_mo_208549.part3 K L v x,
   fun S hS N ε hε => OMA.S_mo_208549.part4 S hS N ε hε⟩
