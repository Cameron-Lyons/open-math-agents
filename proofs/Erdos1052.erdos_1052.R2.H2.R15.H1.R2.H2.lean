import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2
import Mathlib

/-! Finiteness of exponent `a` in scaled Egyptian unitary-product balance equations. -/

namespace OMA.P_Erdos1052_erdos_1052_R2_H2_R15_H1_R2_H2

open Finset
open scoped BigOperators

private lemma one_add_inv_pow_le_b2 (m : ℕ) (hm : 1 ≤ m) :
    ∀ r : ℕ, (1 + 1 / (m : ℚ)) ^ r ≤ 1 + ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hm_ge : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hpow_nat : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by omega
    have ha_nn : (0 : ℚ) ≤ ((2 ^ r - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    calc (1 + 1 / (m : ℚ)) ^ (r + 1)
        = (1 + 1 / (m : ℚ)) ^ r * (1 + 1 / (m : ℚ)) := pow_succ _ r
      _ ≤ (1 + ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = 1 + (((2 ^ r - 1 : ℕ) : ℚ) + 1) / (m : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) / ((m : ℚ) * (m : ℚ)) := by field_simp; ring
      _ ≤ 1 + (((2 ^ r - 1 : ℕ) : ℚ) + 1) / (m : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ) := by
          have hdiv : ((2 ^ r - 1 : ℕ) : ℚ) / ((m : ℚ) * (m : ℚ)) ≤
              ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ) :=
            div_le_div_of_nonneg_left ha_nn hm_pos (by nlinarith)
          linarith
      _ = 1 + ((2 ^ (r + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := by
          rw [hpow_nat]; push_cast; field_simp; ring

private lemma list_prod_ge_one_b2 (t : List ℕ) (ht : ∀ x ∈ t, 1 ≤ x) :
    (1 : ℚ) ≤ (t.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod := by
  induction t with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha : (1 : ℚ) ≤ 1 + 1 / (a : ℚ) := by
      have : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
      linarith
    have hl := ih (fun x hx => ht x (List.mem_cons_of_mem a hx))
    nlinarith

private lemma list_prod_le_pow_b2 (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (hle : ∀ x ∈ l, m ≤ x) :
    (l.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod ≤ (1 + 1 / (m : ℚ)) ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hma : (m : ℚ) ≤ (a : ℚ) := by exact_mod_cast hle a (List.mem_cons_self ..)
    have ha_le : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / (m : ℚ) := by
      linarith [one_div_le_one_div_of_le hm_pos hma]
    have ht_le := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
    have ht_nn : (0 : ℚ) ≤ (t.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod :=
      le_trans zero_le_one (list_prod_ge_one_b2 t (fun x hx => le_trans hm (hle x (List.mem_cons_of_mem a hx))))
    exact mul_le_mul ha_le ht_le ht_nn (by positivity)

private lemma egyptian_list_finite_b2 :
    ∀ (k : ℕ) (q : ℚ), 1 < q →
      {L : List ℕ | L.length = k ∧ L.Pairwise (· ≤ ·) ∧ (∀ x ∈ L, 1 ≤ x) ∧
        (L.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod = q}.Finite := by
  intro k
  induction k with
  | zero =>
    intro q hq
    refine Set.Finite.subset Set.finite_empty ?_
    rintro L ⟨hlen, _, _, hprod⟩
    rw [List.length_eq_zero_iff.mp hlen] at hprod
    simp at hprod; linarith
  | succ k ih =>
    intro q hq
    set M : ℕ := Nat.ceil (((2 ^ (k + 1) : ℕ) : ℚ) / (q - 1)) + 2
    have hq1 : (0 : ℚ) < q - 1 := by linarith
    let fiber : ℕ → Set (List ℕ) := fun m =>
      if h1 : 1 < q / (1 + 1 / (m : ℚ)) then
        (List.cons m) '' {t : List ℕ | t.length = k ∧ t.Pairwise (· ≤ ·) ∧
          (∀ x ∈ t, 1 ≤ x) ∧ (t.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod = q / (1 + 1 / (m : ℚ))}
      else if q / (1 + 1 / (m : ℚ)) = 1 then {[m]} else ∅
    have hfin_fiber : ∀ m ∈ (Finset.Icc 1 M : Set ℕ), (fiber m).Finite := by
      intro m _; dsimp only [fiber]
      split_ifs with h1 _
      · exact (ih _ h1).image _
      · exact Set.finite_singleton _
      · exact Set.finite_empty
    refine ((Finset.Icc 1 M).finite_toSet.biUnion hfin_fiber).subset ?_
    rintro L ⟨hlen, hpw, hge1, hprod⟩
    cases L with
    | nil => simp at hlen
    | cons m t =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hpw
      obtain ⟨hm_le_t, ht_pw⟩ := hpw
      have hm_ge1 : 1 ≤ m := hge1 m (List.mem_cons_self ..)
      have ht_ge1 : ∀ x ∈ t, 1 ≤ x := fun x hx => hge1 x (List.mem_cons_of_mem m hx)
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_ge1
      have hq_le : q ≤ (1 + 1 / (m : ℚ)) ^ (k + 1) := by
        rw [← hprod]
        have h := list_prod_le_pow_b2 m hm_ge1 (m :: t) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact le_rfl
          · exact hm_le_t x hxt)
        simpa [hlen] using h
      have hm_le_M : m ≤ M := by
        have h1 := one_add_inv_pow_le_b2 m hm_ge1 (k + 1)
        have h2 : ((2 ^ (k + 1) - 1 : ℕ) : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by
          exact_mod_cast Nat.sub_le _ 1
        have h3 : ((2 ^ (k + 1) - 1 : ℕ) : ℚ) / (m : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) / (m : ℚ) :=
          div_le_div_of_nonneg_right h2 hm_pos.le
        have h4 : (q - 1) * (m : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by
          have := (le_div_iff₀ hm_pos).mp (show q - 1 ≤ ((2 ^ (k + 1) : ℕ) : ℚ) / (m : ℚ) by linarith)
          linarith
        have h5 : (m : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) / (q - 1) := (le_div_iff₀ hq1).mpr (by linarith)
        have h6 : m ≤ Nat.ceil (((2 ^ (k + 1) : ℕ) : ℚ) / (q - 1)) := by
          exact_mod_cast h5.trans (Nat.le_ceil _)
        omega
      refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm_ge1, hm_le_M⟩)) ?_
      have hfac_pos : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
      simp only [List.map_cons, List.prod_cons] at hprod
      have ht_prod : (t.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod = q / (1 + 1 / (m : ℚ)) :=
        eq_div_of_mul_eq hfac_pos.ne' (by linarith)
      have ht_ge : 1 ≤ (t.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod := list_prod_ge_one_b2 t ht_ge1
      dsimp only [fiber]
      by_cases hgt : 1 < q / (1 + 1 / (m : ℚ))
      · rw [dif_pos hgt]
        exact ⟨t, ⟨hlen, ht_pw, ht_ge1, ht_prod⟩, rfl⟩
      · rw [dif_neg hgt]
        have heq1 : q / (1 + 1 / (m : ℚ)) = 1 := le_antisymm (not_lt.mp hgt) (ht_prod ▸ ht_ge)
        rw [if_pos heq1]
        cases t with
        | nil => exact Set.mem_singleton _
        | cons b u =>
          simp only [List.map_cons, List.prod_cons] at ht_prod
          have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast ht_ge1 b (List.mem_cons_self ..)
          have hb_gt1 : (1 : ℚ) < 1 + 1 / (b : ℚ) := by linarith [one_div_pos.mpr hb_pos]
          have hu_ge1 : (1 : ℚ) ≤ (u.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod :=
            list_prod_ge_one_b2 u (fun x hx => ht_ge1 x (List.mem_cons_of_mem b hx))
          nlinarith [ht_prod, heq1]

private lemma finite_exp_balance_b2 (C D K : ℕ) (hC : 0 < C) (_hD : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (2 ^ a + 1) * C * (∏ p ∈ S, (1 + p)) = 2 ^ a * D * ∏ p ∈ S, p}.Finite := by
  set q : ℚ := (D : ℚ) / (C : ℚ)
  by_cases hq : 1 < q
  · have hfin_L : (⋃ k ∈ (Finset.range (K + 2) : Set ℕ),
        {L : List ℕ | L.length = k ∧ L.Pairwise (· ≤ ·) ∧ (∀ x ∈ L, 1 ≤ x) ∧
          (L.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod = q}).Finite :=
      (Finset.range (K + 2)).finite_toSet.biUnion fun k _ => egyptian_list_finite_b2 k q hq
    have hfin_pow : (⋃ L ∈ (⋃ k ∈ (Finset.range (K + 2) : Set ℕ),
        {L : List ℕ | L.length = k ∧ L.Pairwise (· ≤ ·) ∧ (∀ x ∈ L, 1 ≤ x) ∧
          (L.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod = q}), {x : ℕ | x ∈ L}).Finite :=
      hfin_L.biUnion fun L _ => L.finite_toSet
    refine (hfin_pow.preimage (Nat.pow_right_injective (by decide : 1 < 2)).injOn).subset ?_
    rintro a ⟨S, hScard, hSpos, heq⟩
    set L0 : List ℕ := 2 ^ a :: S.toList
    set L : List ℕ := L0.mergeSort (· ≤ ·)
    have hperm : L.Perm L0 := List.mergeSort_perm L0 (· ≤ ·)
    have hmem2a : 2 ^ a ∈ L := hperm.mem_iff.mpr (List.mem_cons_self ..)
    have hlen : L.length = S.card + 1 := by
      rw [hperm.length_eq]; simp [L0]
    have hpw : L.Pairwise (· ≤ ·) := by
      have := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
        (by intro a b c hab hbc; simp_all; omega)
        (by intro a b; simp; omega) L0
      simpa using this
    have hge1 : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      rw [hperm.mem_iff] at hx
      rcases List.mem_cons.mp hx with rfl | hxS
      · exact Nat.one_le_pow a 2 (by decide)
      · exact hSpos x (Finset.mem_toList.mp hxS)
    have hprod_S : (S.toList.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod =
        ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ) := by
      have h1 : (S.toList.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod =
          ∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ)) := by
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList S]; rfl
      rw [h1]
      push_cast; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hSpos p hp).ne'
      field_simp; ring
    have hprod_L : (L.map (fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ))).prod = q := by
      rw [(hperm.map _).prod_eq]
      simp only [L0, List.map_cons, List.prod_cons, hprod_S]
      have h2a0 : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
      have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
      have hP0 : ((∏ p ∈ S, p : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Finset.prod_pos fun p hp => hSpos p hp).ne'
      have heqQ : (((2 ^ a + 1 : ℕ) : ℚ) * (C : ℚ) * ((∏ p ∈ S, (1 + p) : ℕ) : ℚ)) =
          ((2 ^ a : ℕ) : ℚ) * (D : ℚ) * ((∏ p ∈ S, p : ℕ) : ℚ) := by exact_mod_cast heq
      dsimp only [q]
      field_simp
      push_cast at heqQ ⊢
      linarith
    refine Set.mem_biUnion (Set.mem_biUnion (x := S.card + 1)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      ⟨hlen, hpw, hge1, hprod_L⟩) hmem2a
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro a ⟨S, _, hSpos, heq⟩
    have hPpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => hSpos p hp
    have hPle : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
      Finset.prod_le_prod' fun p _ => by omega
    have h2pos : 0 < 2 ^ a := pow_pos (by decide) a
    have hlt : 2 ^ a * C * ∏ p ∈ S, p < (2 ^ a + 1) * C * ∏ p ∈ S, (1 + p) := by
      have h1 : 2 ^ a * C < (2 ^ a + 1) * C := by nlinarith
      calc 2 ^ a * C * ∏ p ∈ S, p < (2 ^ a + 1) * C * ∏ p ∈ S, p :=
            Nat.mul_lt_mul_of_pos_right h1 hPpos
        _ ≤ (2 ^ a + 1) * C * ∏ p ∈ S, (1 + p) := Nat.mul_le_mul_left _ hPle
    rw [heq] at hlt
    have hCD : C < D := by
      by_contra h
      push Not at h
      have hle : 2 ^ a * D * ∏ p ∈ S, p ≤ 2 ^ a * C * ∏ p ∈ S, p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      omega
    have hqgt : 1 < q := by
      dsimp only [q]
      rw [one_lt_div (by exact_mod_cast hC)]
      exact_mod_cast hCD
    exact hq hqgt

theorem h2_96680 :
    ∀ c D K : ℕ, 0 < c → 0 < D →
      {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
        ((2 ^ a + 1) * D) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p}.Finite := by
  intro c D K hc hD
  refine (finite_exp_balance_b2 D (2 * c) K hD (by omega)).subset ?_
  rintro a ⟨S, hcard, hpos, heq⟩
  refine ⟨S, hcard, hpos, ?_⟩
  linarith [show (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ a * (2 * c) * ∏ p ∈ S, p by ring]

end OMA.P_Erdos1052_erdos_1052_R2_H2_R15_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2.H2 := OMA.P_Erdos1052_erdos_1052_R2_H2_R15_H1_R2_H2.h2_96680
