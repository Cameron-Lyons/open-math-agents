import OMAReductions.R_Erdos1052_erdos_1052_R16
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R16.H1`: global odd squarefull-core Euler ceiling
`≤ 5200 / 3969` (via `{3, 5, 7}` + telescoping `m² / (m² - 1)` for `m ≥ 11`), plus
the `|S| ≤ 1` (`≤ 4 / 3`) and `|S| ≤ 2, p ≥ 5` (`≤ 48 / 35`) simple-prime ceilings.
-/

namespace OMA_Erdos1052_R16_H1

open Finset

private lemma prod_subset_le_of_one_le {s t : Finset ℕ} {f : ℕ → ℚ}
    (h : s ⊆ t) (hf : ∀ x ∈ t, (1 : ℚ) ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff h]
  have hs_nn : (0 : ℚ) ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (h hx))
  have hd_ge1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := by
    refine Finset.prod_induction f (fun y => (1 : ℚ) ≤ y)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  exact le_mul_of_one_le_left hs_nn hd_ge1

private lemma prod_Ico_sq_div_sq_sub_one (a : ℕ) (ha : 2 ≤ a) (k : ℕ) :
    ∏ m ∈ Finset.Ico a (a + k), (((m : ℚ) ^ 2) / ((m : ℚ) ^ 2 - 1)) =
      ((a : ℚ) / ((a : ℚ) - 1)) * (((a : ℚ) + (k : ℚ) - 1) / ((a : ℚ) + (k : ℚ))) := by
  induction k with
  | zero =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_zero, add_zero]
    have ha0 : (a : ℚ) ≠ 0 := by positivity
    have ha1 : (a : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    field_simp
  | succ k ih =>
    have hle : a ≤ a + k := Nat.le_add_right a k
    rw [show a + (k + 1) = (a + k) + 1 by omega, Finset.prod_Ico_succ_top hle, ih]
    push_cast
    have ha1 : (a : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    have hx_ge : (2 : ℚ) ≤ (a : ℚ) + (k : ℚ) := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have : (0 : ℚ) ≤ (k : ℚ) := by positivity
      linarith
    have hx0 : (a : ℚ) + (k : ℚ) ≠ 0 := by linarith
    have hx1 : (a : ℚ) + (k : ℚ) - 1 ≠ 0 := by linarith
    have hx2 : (a : ℚ) + (k : ℚ) + 1 ≠ 0 := by linarith
    have hsq : ((a : ℚ) + (k : ℚ)) ^ 2 - 1 ≠ 0 := by
      have : ((a : ℚ) + (k : ℚ)) ^ 2 - 1 = ((a : ℚ) + (k : ℚ) - 1) * ((a : ℚ) + (k : ℚ) + 1) := by ring
      rw [this]
      exact mul_ne_zero hx1 hx2
    have h3 : (a : ℚ) + ((k : ℚ) + 1) ≠ 0 := by linarith
    field_simp [ha1, hx0, hsq, h3]
    ring

private lemma prod_pow_le_telescoping (a : ℕ) (ha : 2 ≤ a) (R : Finset ℕ) (e : ℕ → ℕ)
    (hR : ∀ q ∈ R, a ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  let M : ℕ := R.sup id + 1 + a
  let k : ℕ := M - a
  have hsub : R ⊆ Finset.Ico a (a + k) := by
    intro q hq
    have hqa : a ≤ q := (hR q hq).1
    have hqle : q ≤ R.sup id := Finset.le_sup (f := id) hq
    rw [Finset.mem_Ico]
    omega
  have h1 : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤
      ∏ q ∈ R, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) := by
    refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
    have ⟨hqa, hqe⟩ := hR q hq
    have hqpos : 0 < q := by omega
    have hpow : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right hqpos hqe
    have hpow_q : ((q ^ 2 : ℕ) : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by exact_mod_cast hpow
    have hpos_q : (0 : ℚ) < ((q ^ 2 : ℕ) : ℚ) := by positivity
    have hdiv : 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 / ((q ^ 2 : ℕ) : ℚ) :=
      one_div_le_one_div_of_le hpos_q hpow_q
    linarith
  have h2 : ∏ q ∈ R, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) ≤
      ∏ m ∈ Finset.Ico a (a + k), (1 + 1 / ((m ^ 2 : ℕ) : ℚ)) :=
    prod_subset_le_of_one_le hsub (fun m _ => by
      have : (0 : ℚ) ≤ 1 / ((m ^ 2 : ℕ) : ℚ) := by positivity
      linarith)
  have h3 : ∏ m ∈ Finset.Ico a (a + k), (1 + 1 / ((m ^ 2 : ℕ) : ℚ)) ≤
      ∏ m ∈ Finset.Ico a (a + k), (((m : ℚ) ^ 2) / ((m : ℚ) ^ 2 - 1)) := by
    refine Finset.prod_le_prod (fun m _ => by positivity) (fun m hm => ?_)
    have hma : a ≤ m := (Finset.mem_Ico.mp hm).1
    have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hm_sq_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    have hm_sub_pos : (0 : ℚ) < (m : ℚ) ^ 2 - 1 := by nlinarith
    push_cast
    rw [show (1 : ℚ) + 1 / (m : ℚ) ^ 2 = ((m : ℚ) ^ 2 + 1) / (m : ℚ) ^ 2 by field_simp]
    rw [div_le_div_iff₀ hm_sq_pos hm_sub_pos]
    nlinarith
  have h4 := prod_Ico_sq_div_sq_sub_one a ha k
  have hfac_le : (((a : ℚ) + (k : ℚ) - 1) / ((a : ℚ) + (k : ℚ))) ≤ 1 := by
    have hpos : (0 : ℚ) < (a : ℚ) + (k : ℚ) := by
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      positivity
    rw [div_le_one hpos]
    linarith
  have ha_pos : (0 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have : (0 : ℚ) < (a : ℚ) - 1 := by linarith
    positivity
  calc
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))
        ≤ ∏ m ∈ Finset.Ico a (a + k), (((m : ℚ) ^ 2) / ((m : ℚ) ^ 2 - 1)) :=
      h1.trans (h2.trans h3)
    _ = ((a : ℚ) / ((a : ℚ) - 1)) * (((a : ℚ) + (k : ℚ) - 1) / ((a : ℚ) + (k : ℚ))) := h4
    _ ≤ ((a : ℚ) / ((a : ℚ) - 1)) * 1 := mul_le_mul_of_nonneg_left hfac_le ha_pos
    _ = (a : ℚ) / ((a : ℚ) - 1) := mul_one _

theorem h1_proof : OMA.R_Erdos1052_erdos_1052_R16.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro R e hR
    let small : Finset ℕ := {3, 5, 7}
    have hsplit : R = (R ∩ small) ∪ (R \ small) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (R ∩ small) (R \ small) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    rw [hsplit, Finset.prod_union hdisj]
    have hsmall_le : ∏ q ∈ R ∩ small, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
      have h1 : ∏ q ∈ R ∩ small, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤
          ∏ q ∈ R ∩ small, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
        have hqR := (Finset.mem_inter.mp hq).1
        have ⟨_, hq3, hqe⟩ := hR q hqR
        have hpow : ((q ^ 2 : ℕ) : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) hqe
        have hdiv : 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 / ((q ^ 2 : ℕ) : ℚ) :=
          one_div_le_one_div_of_le (by positivity) hpow
        linarith
      have h2 : ∏ q ∈ R ∩ small, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) ≤
          ∏ q ∈ small, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) :=
        prod_subset_le_of_one_le Finset.inter_subset_right (fun q _ => by
          have : (0 : ℚ) ≤ 1 / ((q ^ 2 : ℕ) : ℚ) := by positivity
          linarith)
      have h3 : ∏ q ∈ small, (1 + 1 / ((q ^ 2 : ℕ) : ℚ)) = 520 / 441 := by
        norm_num [small]
      linarith
    have hbig_le : ∏ q ∈ R \ small, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 11 / 10 := by
      have hge11 : ∀ q ∈ R \ small, 11 ≤ q ∧ 2 ≤ e q := by
        intro q hq
        obtain ⟨hqR, hqnot⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨hprime, hq3, hqe⟩ := hR q hqR
        have h11 : 11 ≤ q := by
          by_contra hlt
          have hqlt : q < 11 := by omega
          have hnot357 : q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 := by
            simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
            exact hqnot
          interval_cases q <;> first
            | exact absurd hprime (by decide)
            | omega
        exact ⟨h11, hqe⟩
      have h := prod_pow_le_telescoping 11 (by omega) (R \ small) e hge11
      linarith [show (11 : ℚ) / ((11 : ℚ) - 1) = 11 / 10 by norm_num]
    have hbig_nn : (0 : ℚ) ≤ ∏ q ∈ R \ small, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc
      (∏ q ∈ R ∩ small, (1 + 1 / ((q ^ e q : ℕ) : ℚ))) *
          (∏ q ∈ R \ small, (1 + 1 / ((q ^ e q : ℕ) : ℚ)))
          ≤ (520 / 441 : ℚ) * (11 / 10) :=
        mul_le_mul hsmall_le hbig_le hbig_nn (by norm_num)
      _ ≤ 5200 / 3969 := by norm_num
  · intro S hS hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.prod_singleton]
      have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (Finset.mem_singleton_self p)).2
      have hdiv : 1 / (p : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
      linarith
  · intro S hS hcard
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.prod_singleton]
      have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (Finset.mem_singleton_self p)).2
      have hdiv : 1 / (p : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp5
      linarith
    · obtain ⟨p, q, hne, rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.prod_pair hne]
      have hp := hS p (by simp)
      have hq := hS q (by simp)
      have hstep : ∀ a b : ℕ, a.Prime → 5 ≤ a → b.Prime → 5 ≤ b → a < b →
          (1 + 1 / (a : ℚ)) * (1 + 1 / (b : ℚ)) ≤ 48 / 35 := by
        intro a b _ ha5 hb_prime _ hab
        have hb7 : 7 ≤ b := by
          by_contra hlt
          have : b = 6 := by omega
          subst this
          exact absurd hb_prime (by decide)
        have ha_q : (5 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha5
        have hb_q : (7 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb7
        have h1 : 1 + 1 / (a : ℚ) ≤ 6 / 5 := by
          have := one_div_le_one_div_of_le (by norm_num) ha_q; linarith
        have h2 : 1 + 1 / (b : ℚ) ≤ 8 / 7 := by
          have := one_div_le_one_div_of_le (by norm_num) hb_q; linarith
        calc
          (1 + 1 / (a : ℚ)) * (1 + 1 / (b : ℚ)) ≤ (6 / 5 : ℚ) * (8 / 7) :=
            mul_le_mul h1 h2 (by positivity) (by norm_num)
          _ = 48 / 35 := by norm_num
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hstep p q hp.1 hp.2 hq.1 hq.2 hlt
      · rw [mul_comm]; exact hstep q p hq.1 hq.2 hp.1 hp.2 hgt

end OMA_Erdos1052_R16_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R16.H1 :=
  OMA_Erdos1052_R16_H1.h1_proof
