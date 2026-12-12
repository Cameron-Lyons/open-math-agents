import OMAStatements.S_mo_160050
import Mathlib
open OMA.S_mo_160050

open Finset in
theorem Y160050sc (key : Sheet) (i : Fin 91) (c : Fin 5) :
    score key (probe (some (i, c))) +
        (if key (question i) = 0 then 1 else 0) =
      score key (probe none) +
        (if key (question i) = c.succ then 1 else 0) := by
  unfold score probe
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (question i)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (question i))]
  have : ∑ x ∈ univ.erase (question i),
      (if Function.update (fun _ => (0 : Fin 6)) (question i) c.succ x = key x then 1 else 0) =
      ∑ x ∈ univ.erase (question i), (if (0 : Fin 6) = key x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self, @eq_comm _ c.succ, @eq_comm _ (0 : Fin 6)]
  ring

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  refine ⟨by simp [Fintype.card_option, Fintype.card_prod], fun key => ?_⟩
  have hopt : ∀ (i : Fin 91) (c : Fin 5),
      score key (probe none) <
        score key (probe (some (i, c))) ↔
      key (question i) = c.succ := by
    intro i c
    have h := Y160050sc key i c
    by_cases h1 : key (question i) = c.succ
    · have h0 : key (question i) ≠ 0 := by rw [h1]; exact Fin.succ_ne_zero c
      rw [if_pos h1, if_neg h0] at h
      simp only [h1, iff_true]; omega
    · rw [if_neg h1] at h
      simp only [h1, iff_false, not_lt]
      split_ifs at h <;> omega
  have hdec : ∀ j : Fin 100, j.val < 91 →
      decode (fun p => score key (probe p)) j = key j := by
    intro j hj
    have hq : question ⟨j.val, hj⟩ = j := Fin.ext rfl
    unfold decode
    rw [dif_pos hj]
    dsimp only
    split
    · rename_i h
      have hm := Finset.min'_mem _ h
      rw [Finset.mem_filter] at hm
      have := (hopt _ _).mp hm.2
      rw [hq] at this
      exact this.symm
    · rename_i h
      by_contra hk
      obtain ⟨c0, hc0⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hk)
      apply h
      refine ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hopt _ _).mpr ?_⟩⟩
      rw [hq, hc0]
  have hle : (∑ j : Fin 100, if j.val < 91 then 1 else 0) ≤
      score key
        (decode (fun p => score key (probe p))) := by
    unfold score
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hdec j h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have h91 : (∑ j : Fin 100, if j.val < 91 then 1 else 0) = 91 := by decide
  omega
