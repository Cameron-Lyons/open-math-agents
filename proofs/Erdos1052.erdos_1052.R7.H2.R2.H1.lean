import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2

namespace OMA.P_Erdos1052_erdos_1052_R7_H2_R2_H1

open scoped BigOperators
open Finset

private lemma one_le_prod_rat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (1 : ℚ) ≤ f i) :
    (1 : ℚ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_of_subset_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℚ) (hf : ∀ i ∈ t, (1 : ℚ) ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℚ) ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_rat _ _ fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  have h2 : (0 : ℚ) ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => by linarith [hf i (hst hi)]
  nlinarith

private lemma prod_sq_tail_le (m : ℕ) :
    ∏ k ∈ Finset.Ico 11 (11 + m), (1 + 1 / ((k ^ 2 : ℕ) : ℚ)) ≤ 11 / 10 := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (1 + 1 / ((k ^ 2 : ℕ) : ℚ)) ≤ (1 - 1 / ((k + 1 : ℕ) : ℚ)) / (1 - 1 / (k : ℚ)) := by
    intro k hk
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hk0 : (k : ℚ) ≠ 0 := by linarith
    have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
    have hkm1 : (k : ℚ) - 1 ≠ 0 := by linarith
    have hden : 0 < 1 - 1 / (k : ℚ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [le_div_iff₀ hden]
    push_cast
    have hdiff : (1 - 1 / ((k : ℚ) + 1)) - (1 + 1 / (k : ℚ) ^ 2) * (1 - 1 / (k : ℚ)) =
        1 / ((k : ℚ) ^ 3 * ((k : ℚ) + 1)) := by
      field_simp [hk0, hk1]; ring
    have hpos : (0 : ℚ) < 1 / ((k : ℚ) ^ 3 * ((k : ℚ) + 1)) := by positivity
    linarith
  have htele : ∀ n : ℕ,
      ∏ k ∈ Finset.Ico 11 (11 + n), ((1 - 1 / ((k + 1 : ℕ) : ℚ)) / (1 - 1 / (k : ℚ))) =
      (1 - 1 / ((11 + n : ℕ) : ℚ)) / (1 - 1 / (11 : ℚ)) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero, Finset.Ico_self, Finset.prod_empty]
      norm_num
    | succ n ih =>
      rw [show 11 + (n + 1) = (11 + n) + 1 by omega,
          Finset.prod_Ico_succ_top (by omega), ih]
      have hne : (1 - 1 / ((11 + n : ℕ) : ℚ)) ≠ 0 := by
        have h2 : (2 : ℚ) ≤ ((11 + n : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ 11 + n by omega)
        have : 1 / ((11 + n : ℕ) : ℚ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      exact div_mul_div_cancel₀' hne _ _
  calc ∏ k ∈ Finset.Ico 11 (11 + m), (1 + 1 / ((k ^ 2 : ℕ) : ℚ))
      ≤ ∏ k ∈ Finset.Ico 11 (11 + m), ((1 - 1 / ((k + 1 : ℕ) : ℚ)) / (1 - 1 / (k : ℚ))) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun k hk => hstep k (by simp at hk; omega))
    _ = (1 - 1 / ((11 + m : ℕ) : ℚ)) / (1 - 1 / (11 : ℚ)) := htele m
    _ ≤ 1 / (1 - 1 / (11 : ℚ)) := by
        have h0 : (0 : ℚ) ≤ 1 / ((11 + m : ℕ) : ℚ) := by positivity
        have hd : (0 : ℚ) < 1 - 1 / (11 : ℚ) := by norm_num
        exact div_le_div_of_nonneg_right (by linarith) hd.le
    _ = 11 / 10 := by norm_num

private lemma prod_six_add_one_le (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    ∏ x ∈ s, (1 + 1 / ((6 * x + 1 : ℕ) : ℚ)) ≤
    ∏ j ∈ Finset.Icc 1 s.card, (1 + 1 / ((6 * j + 1 : ℕ) : ℚ)) := by
  let e := s.orderEmbOfFin rfl
  have hge : ∀ i : Fin s.card, i.1 + 1 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact hs (e ⟨0, hi⟩) (Finset.orderEmbOfFin_mem s rfl ⟨0, hi⟩)
    | succ i ih =>
      have hi' : i < s.card := Nat.lt_of_succ_lt hi
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ := e.strictMono (by simp [Fin.lt_def])
      have hprev : i + 1 ≤ e ⟨i, hi'⟩ := ih hi'
      change i + 1 + 1 ≤ e ⟨i + 1, hi⟩; omega
  have hlhs : ∏ x ∈ s, (1 + 1 / ((6 * x + 1 : ℕ) : ℚ)) =
      ∏ i : Fin s.card, (1 + 1 / ((6 * e i + 1 : ℕ) : ℚ)) := by
    symm
    refine Finset.prod_bij (fun (i : Fin s.card) _ => e i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem s rfl i
    · intro i1 _ i2 _ h; exact e.injective h
    · intro x hx
      have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := hmem; exact ⟨i, Finset.mem_univ _, hi⟩
    · intro _ _; rfl
  have hrhs : ∏ j ∈ Finset.Icc 1 s.card, (1 + 1 / ((6 * j + 1 : ℕ) : ℚ)) =
      ∏ i : Fin s.card, (1 + 1 / ((6 * (i.1 + 1) + 1 : ℕ) : ℚ)) := by
    symm
    refine Finset.prod_bij (fun (i : Fin s.card) _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩
    · intro i1 _ i2 _ h; ext; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩; dsimp only; omega
    · intro _ _; rfl
  rw [hlhs, hrhs]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  have h1 : (0 : ℚ) < ((6 * (i.1 + 1) + 1 : ℕ) : ℚ) := by positivity
  have h2 : ((6 * (i.1 + 1) + 1 : ℕ) : ℚ) ≤ ((6 * e i + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 6 * (i.1 + 1) + 1 ≤ 6 * e i + 1 by have := hge i; omega)
  have hinv := one_div_le_one_div_of_le h1 h2
  linarith

private lemma prod_15_lt :
    ∏ j ∈ Finset.Icc 1 15, (1 + 1 / ((6 * j + 1 : ℕ) : ℚ)) < 7056 / 4225 := by
  decide +kernel

private theorem h1_85915 :
    (∀ (R : Finset ℕ) (e : ℕ → ℕ),
      (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
      ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441) ∧
    ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
        (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) ∧
      (∑ p ∈ S, (1 + p).factorization 2 ≤ 15 →
        ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225) := by
  constructor
  · intro R e hR
    have hpow : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ ∏ q ∈ R, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
      obtain ⟨hqp, _, hqe⟩ := hR q hq
      have hpos : (0 : ℚ) < ((q ^ 2 : ℕ) : ℚ) := by positivity
      have hle : ((q ^ 2 : ℕ) : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right hqp.pos hqe
      linarith [one_div_le_one_div_of_le hpos hle]
    let M : ℕ := R.sup id + 11
    let T : Finset ℕ := insert 5 (insert 7 (Finset.Ico 11 (11 + M)))
    have hRT : R ⊆ T := by
      intro q hq
      obtain ⟨hqp, hq5, _⟩ := hR q hq
      simp only [T, Finset.mem_insert, Finset.mem_Ico]
      by_cases h5 : q = 5
      · exact Or.inl h5
      · by_cases h7 : q = 7
        · exact Or.inr (Or.inl h7)
        · right; right
          have h11 : 11 ≤ q := by
            have : q ≠ 6 := fun h => by rw [h] at hqp; norm_num at hqp
            have : q ≠ 8 := fun h => by rw [h] at hqp; norm_num at hqp
            have : q ≠ 9 := fun h => by rw [h] at hqp; norm_num at hqp
            have : q ≠ 10 := fun h => by rw [h] at hqp; norm_num at hqp
            omega
          have hleM : q ≤ R.sup id := Finset.le_sup (f := id) hq
          omega
    have hT_ge1 : ∀ k ∈ T, (1 : ℚ) ≤ 1 + 1 / ((k ^ 2 : ℕ) : ℚ) := fun k _ => by
      have : (0 : ℚ) ≤ 1 / ((k ^ 2 : ℕ) : ℚ) := by positivity
      linarith
    have h5not : 5 ∉ insert 7 (Finset.Ico 11 (11 + M)) := by simp
    have h7not : 7 ∉ Finset.Ico 11 (11 + M) := by simp
    have hT_prod : ∏ k ∈ T, (1 + 1 / ((k ^ 2 : ℕ) : ℚ)) ≤ 520 / 441 := by
      dsimp only [T]
      rw [Finset.prod_insert h5not, Finset.prod_insert h7not]
      have htail := prod_sq_tail_le M
      have h57 : (1 + 1 / ((5 ^ 2 : ℕ) : ℚ)) * (1 + 1 / ((7 ^ 2 : ℕ) : ℚ)) = 52 / 49 := by norm_num
      have hnn : (0 : ℚ) ≤ 1 + 1 / ((5 ^ 2 : ℕ) : ℚ) := by positivity
      have hnn7 : (0 : ℚ) ≤ 1 + 1 / ((7 ^ 2 : ℕ) : ℚ) := by positivity
      calc (1 + 1 / ((5 ^ 2 : ℕ) : ℚ)) * ((1 + 1 / ((7 ^ 2 : ℕ) : ℚ)) *
            ∏ k ∈ Finset.Ico 11 (11 + M), (1 + 1 / ((k ^ 2 : ℕ) : ℚ)))
          = ((1 + 1 / ((5 ^ 2 : ℕ) : ℚ)) * (1 + 1 / ((7 ^ 2 : ℕ) : ℚ))) *
            ∏ k ∈ Finset.Ico 11 (11 + M), (1 + 1 / ((k ^ 2 : ℕ) : ℚ)) := by ring
        _ = (52 / 49 : ℚ) * ∏ k ∈ Finset.Ico 11 (11 + M), (1 + 1 / ((k ^ 2 : ℕ) : ℚ)) := by rw [h57]
        _ ≤ (52 / 49 : ℚ) * (11 / 10) := by nlinarith
        _ ≤ 520 / 441 := by norm_num
    exact hpow.trans ((prod_le_of_subset_one_le hRT _ hT_ge1).trans hT_prod)
  · intro S hS
    have hv2_ge1 : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
      intro p hp
      obtain ⟨_, _, hmod⟩ := hS p hp
      have heven : 2 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
      rw [Nat.factorization_def _ Nat.prime_two]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact one_le_padicValNat_of_dvd (by omega) heven
    constructor
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_)
      obtain ⟨_, hp7, hpmod⟩ := hS p hp
      by_cases h7 : p = 7
      · subst h7
        have hfac8 : (1 + 7).factorization 2 = 3 := by
          rw [show (1 + 7 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same]
        rw [hfac8]; norm_num
      · have hp13 : 13 ≤ p := by omega
        have hv1 := hv2_ge1 p hp
        have h1 : 1 + 1 / (p : ℚ) ≤ 14 / 13 := by
          have h13 : (13 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp13
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 13) h13
          linarith
        have h2 : (14 / 13 : ℚ) ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) := by
          have : (14 / 13 : ℚ) ^ 1 ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) :=
            pow_le_pow_right₀ (by norm_num) hv1
          simpa using this
        exact h1.trans h2
    · intro hB
      have hcard_le : S.card ≤ 15 := by
        calc S.card = ∑ _p ∈ S, 1 := by simp
          _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := Finset.sum_le_sum hv2_ge1
          _ ≤ 15 := hB
      let g : ℕ → ℕ := fun p => p / 6
      have hg_eq : ∀ p ∈ S, 6 * g p + 1 = p := fun p hp => by have := (hS p hp).2.2; dsimp [g]; omega
      have hg_inj : Set.InjOn g (S : Set ℕ) := fun p1 hp1 p2 hp2 heq => by
        rw [← hg_eq p1 (Finset.mem_coe.mp hp1), ← hg_eq p2 (Finset.mem_coe.mp hp2), heq]
      let T : Finset ℕ := S.image g
      have hT_pos : ∀ x ∈ T, 1 ≤ x := by
        intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        have := (hS p hp).2.1; have := (hS p hp).2.2; dsimp [g]; omega
      have hT_card : T.card ≤ 15 := by rw [Finset.card_image_of_injOn hg_inj]; exact hcard_le
      have hprod_eq : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = ∏ x ∈ T, (1 + 1 / ((6 * x + 1 : ℕ) : ℚ)) := by
        rw [Finset.prod_image hg_inj]
        refine Finset.prod_congr rfl fun p hp => by rw [hg_eq p hp]
      rw [hprod_eq]
      have h1 := prod_six_add_one_le T hT_pos
      have h2 : ∏ j ∈ Finset.Icc 1 T.card, (1 + 1 / ((6 * j + 1 : ℕ) : ℚ)) ≤
          ∏ j ∈ Finset.Icc 1 15, (1 + 1 / ((6 * j + 1 : ℕ) : ℚ)) :=
        prod_le_of_subset_one_le (Finset.Icc_subset_Icc_right hT_card) _ fun j _ => by
          have : (0 : ℚ) ≤ 1 / ((6 * j + 1 : ℕ) : ℚ) := by positivity
          linarith
      exact lt_of_le_of_lt (h1.trans h2) prod_15_lt

end OMA.P_Erdos1052_erdos_1052_R7_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R2.H1 :=
  OMA.P_Erdos1052_erdos_1052_R7_H2_R2_H1.h1_85915
