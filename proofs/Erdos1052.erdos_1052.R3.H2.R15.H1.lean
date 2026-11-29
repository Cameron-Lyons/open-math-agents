import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R15
import Mathlib.Tactic

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R15.H1

1. For any finite set `R` of primes `q ≥ 5` with exponents `e q ≥ 2`, splitting `R` at `{5, 7}`
   (`(26 / 25) * (50 / 49) = 52 / 49`) and telescoping odd primes `q ≥ 11` (`≤ 10 / 9`) gives
   `∏_{q ∈ R} (1 + 1 / q^{e_q}) ≤ 520 / 441`.
2. For any finite set `S` of integers `p ≥ 7` with `p % 6 = 1`, if `S.card ≤ 7`, exchanging
   `S \ T₇` (`p ≥ 49`, `1 + 1 / p ≤ 50 / 49`) into `T₇ \ S` (`T₇ = {7, 13, 19, 25, 31, 37, 43}`,
   `1 + 1 / p ≥ 44 / 43 ≥ 50 / 49`) bounds `∏_{p ∈ S} (1 + 1 / p)` by `∏_{p ∈ T₇} (1 + 1 / p) < 1764 / 1105`.
-/

namespace ProofErdos1052R3H2R15H1

open Finset

private def f (k : ℕ) : ℚ := 1 + 1 / (2 * (k : ℚ) + 1)

private lemma f_pos (k : ℕ) : 0 < f k := by
  dsimp [f]; positivity

private lemma step_telescope (j : ℕ) :
    1 + 1 / (2 * ((j + 1 : ℕ) : ℚ) + 1) ^ 2 ≤ f j / f (j + 1) := by
  dsimp [f]
  push_cast
  have hrew : (2 * ((j : ℚ) + 1) + 1 : ℚ) = 2 * (j : ℚ) + 3 := by ring
  rw [hrew]
  have h1 : (0 : ℚ) < 2 * (j : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < 2 * (j : ℚ) + 3 := by positivity
  have h3 : (0 : ℚ) < 1 + 1 / (2 * (j : ℚ) + 3) := by positivity
  rw [le_div_iff₀ h3]
  field_simp [h1.ne', h2.ne']
  nlinarith

private lemma prod_le_of_subset_one_le {s t : Finset ℕ} {h : ℕ → ℚ}
    (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ h x) :
    ∏ x ∈ s, h x ≤ ∏ x ∈ t, h x := by
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have hun : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  have hs_nn : 0 ≤ ∏ x ∈ s, h x :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (h1 x (hst hx))
  have hrem_ge1 : 1 ≤ ∏ x ∈ t \ s, h x := by
    have hone : (1 : ℚ) = ∏ _x ∈ t \ s, (1 : ℚ) := by simp
    rw [hone]
    exact Finset.prod_le_prod (fun _ _ => zero_le_one)
      (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  rw [← hun, Finset.prod_union hdisj]
  nlinarith

private lemma telescope_prod (L : ℕ) :
    ∏ i ∈ Finset.range L, (f (4 + i) / f (5 + i)) = f 4 / f (4 + L) := by
  induction L with
  | zero => simp [div_self (f_pos 4).ne']
  | succ L ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (f (4 + L) : ℚ) ≠ 0 := (f_pos (4 + L)).ne'
    have h2 : (f (5 + L) : ℚ) ≠ 0 := (f_pos (5 + L)).ne'
    have h5 : 5 + L = 4 + (L + 1) := by omega
    rw [h5]
    field_simp [h1, h2]

private lemma repeated_three_free_le (R : Finset ℕ) (e : ℕ → ℕ)
    (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
  let g : ℕ → ℚ := fun q => 1 + 1 / ((q : ℚ) ^ 2)
  have hg_ge1 : ∀ q : ℕ, 1 ≤ g q := fun q => by
    dsimp [g]
    have : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ 2) := by positivity
    linarith
  have hprod_le_sq : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ ∏ q ∈ R, g q := by
    refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
    obtain ⟨hqP, _, he2⟩ := hR q hq
    have hpow_le : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right hqP.pos he2
    have hq2_pos : (0 : ℚ) < ((q : ℚ) ^ 2) := by positivity
    have hpow_le_q : ((q : ℚ) ^ 2) ≤ ((q ^ e q : ℕ) : ℚ) := by exact_mod_cast hpow_le
    have hdiv := one_div_le_one_div_of_le hq2_pos hpow_le_q
    dsimp [g]; linarith
  let S0 : Finset ℕ := {5, 7}
  let R_small : Finset ℕ := R ∩ S0
  let R_big : Finset ℕ := R \ S0
  have hdisj : Disjoint R_small R_big := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : R_small ∪ R_big = R := by
    ext q
    simp only [R_small, R_big, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsplit : ∏ q ∈ R, g q = (∏ q ∈ R_small, g q) * (∏ q ∈ R_big, g q) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hsmall_le : ∏ q ∈ R_small, g q ≤ 52 / 49 := by
    have hle : ∏ q ∈ R_small, g q ≤ ∏ q ∈ S0, g q :=
      prod_le_of_subset_one_le Finset.inter_subset_right (fun q _ => hg_ge1 q)
    have hval : ∏ q ∈ S0, g q = 52 / 49 := by dsimp [S0, g]; norm_num
    linarith
  have hbig_le : ∏ q ∈ R_big, g q ≤ 10 / 9 := by
    let M : ℕ := R_big.sup id
    let L : ℕ := M - 4
    let φ : ℕ → ℕ := fun i => 2 * (5 + i) + 1
    have hφ_inj : Set.InjOn φ (Finset.range L : Set ℕ) := by
      intro i _ j _ hij
      dsimp [φ] at hij; omega
    have hsub_img : R_big ⊆ (Finset.range L).image φ := by
      intro q hq
      obtain ⟨hqR, hq_notS0⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqP, hq5, _⟩ := hR q hqR
      have hq2 : q ≠ 2 := by omega
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
      have hq_ge11 : 11 ≤ q := by
        by_contra! hlt
        have hcases : q = 5 ∨ q = 7 ∨ q = 9 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact hq_notS0 (by simp [S0])
        · exact hq_notS0 (by simp [S0])
        · norm_num at hqP
      have hqM : q ≤ M := Finset.le_sup (f := id) hq
      let idx : ℕ := (q - 11) / 2
      exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr (by dsimp [idx, L]; omega),
        by dsimp [φ, idx]; omega⟩
    have h1 : ∏ q ∈ R_big, g q ≤ ∏ q ∈ (Finset.range L).image φ, g q :=
      prod_le_of_subset_one_le hsub_img (fun q _ => hg_ge1 q)
    rw [Finset.prod_image hφ_inj] at h1
    have h2 : ∏ i ∈ Finset.range L, g (φ i) ≤ ∏ i ∈ Finset.range L, (f (4 + i) / f (5 + i)) := by
      refine Finset.prod_le_prod (fun i _ => by dsimp [g]; positivity) (fun i _ => ?_)
      have h_eq : g (φ i) = 1 + 1 / (2 * ((4 + i + 1 : ℕ) : ℚ) + 1) ^ 2 := by
        dsimp [g, φ]; push_cast; ring
      rw [h_eq]
      simpa only [show 4 + i + 1 = 5 + i by omega] using step_telescope (4 + i)
    rw [telescope_prod L] at h2
    have hf_ge1 : (1 : ℚ) ≤ f (4 + L) := by
      dsimp [f]
      have : (0 : ℚ) ≤ 1 / (2 * ((4 + L : ℕ) : ℚ) + 1) := by positivity
      linarith
    have hf4 : f 4 = 10 / 9 := by dsimp [f]; norm_num
    have hdiv_le : f 4 / f (4 + L) ≤ 10 / 9 := by
      rw [hf4, div_le_iff₀ (f_pos (4 + L))]
      nlinarith
    linarith
  have hsmall_nn : 0 ≤ ∏ q ∈ R_small, g q :=
    Finset.prod_nonneg fun q _ => by dsimp [g]; positivity
  have hbig_nn : 0 ≤ ∏ q ∈ R_big, g q :=
    Finset.prod_nonneg fun q _ => by dsimp [g]; positivity
  have hmul : (∏ q ∈ R_small, g q) * (∏ q ∈ R_big, g q) ≤ (52 / 49) * (10 / 9) :=
    mul_le_mul hsmall_le hbig_le hbig_nn (by norm_num)
  linarith

private lemma mod6_simple_card_ge_eight (S : Finset ℕ)
    (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1)
    (hprod : (1764 / 1105 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
    8 ≤ S.card := by
  by_contra! hlt
  have hle7 : S.card ≤ 7 := by omega
  let T7 : Finset ℕ := {7, 13, 19, 25, 31, 37, 43}
  have hT7_card : T7.card = 7 := by decide
  let h : ℕ → ℚ := fun p => 1 + 1 / (p : ℚ)
  let S_low : Finset ℕ := S ∩ T7
  let S_high : Finset ℕ := S \ T7
  let T_miss : Finset ℕ := T7 \ S_low
  have hdisj_S : Disjoint S_low S_high := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_S : S_low ∪ S_high = S := by
    ext p
    simp only [S_low, S_high, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_T : Disjoint S_low T_miss := Finset.disjoint_sdiff
  have hunion_T : S_low ∪ T_miss = T7 := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have hcard_S : S_low.card + S_high.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj_S, hunion_S]
  have hcard_T : S_low.card + T_miss.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj_T, hunion_T, hT7_card]
  have hk_le : S_high.card ≤ T_miss.card := by omega
  have hhigh_each : ∀ p ∈ S_high, h p ≤ 50 / 49 := by
    intro p hp
    obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp7, hp6⟩ := hS p hpS
    have hp49 : 49 ≤ p := by
      by_contra! hlt49
      have hc : p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 25 ∨ p = 31 ∨ p = 37 ∨ p = 43 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hp_not (by decide)
    have hp49_q : (49 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp49
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 49) hp49_q
    dsimp [h]; linarith
  have hmiss_each : ∀ p ∈ T_miss, (50 / 49 : ℚ) ≤ h p := by
    intro p hp
    have hpT7 : p ∈ T7 := (Finset.mem_sdiff.mp hp).1
    have hp_pos : 1 ≤ p ∧ p ≤ 43 := by
      fin_cases hpT7 <;> decide
    have hp_pos_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pos.1
    have hp43_q : (p : ℚ) ≤ 43 := by exact_mod_cast hp_pos.2
    have hdiv := one_div_le_one_div_of_le hp_pos_q hp43_q
    dsimp [h]; linarith
  have hprod_high : ∏ p ∈ S_high, h p ≤ (50 / 49 : ℚ) ^ S_high.card := by
    calc
      ∏ p ∈ S_high, h p ≤ ∏ _p ∈ S_high, (50 / 49 : ℚ) :=
        Finset.prod_le_prod (fun p _ => by dsimp [h]; positivity) hhigh_each
      _ = (50 / 49 : ℚ) ^ S_high.card := Finset.prod_const _
  have hpow_mono : (50 / 49 : ℚ) ^ S_high.card ≤ (50 / 49 : ℚ) ^ T_miss.card :=
    pow_le_pow_right₀ (by norm_num) hk_le
  have hprod_miss : (50 / 49 : ℚ) ^ T_miss.card ≤ ∏ p ∈ T_miss, h p := by
    calc
      (50 / 49 : ℚ) ^ T_miss.card = ∏ _p ∈ T_miss, (50 / 49 : ℚ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ T_miss, h p := Finset.prod_le_prod (fun _ _ => by norm_num) hmiss_each
  have hlow_nn : 0 ≤ ∏ p ∈ S_low, h p :=
    Finset.prod_nonneg fun p _ => by dsimp [h]; positivity
  have hS_le_T7 : ∏ p ∈ S, h p ≤ ∏ p ∈ T7, h p := by
    rw [← hunion_S, Finset.prod_union hdisj_S, ← hunion_T, Finset.prod_union hdisj_T]
    exact mul_le_mul_of_nonneg_left (hprod_high.trans (hpow_mono.trans hprod_miss)) hlow_nn
  have hT7_val : ∏ p ∈ T7, h p < 1764 / 1105 := by
    dsimp [T7, h]
    norm_num
  change (1764 / 1105 : ℚ) ≤ ∏ p ∈ S, h p at hprod
  linarith

theorem prove_h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R15.H1 :=
  ⟨repeated_three_free_le, mod6_simple_card_ge_eight⟩

end ProofErdos1052R3H2R15H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R15.H1 :=
  ProofErdos1052R3H2R15H1.prove_h1
