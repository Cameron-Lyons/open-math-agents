import OMAReductions.R_oeis_a346211_R1
import Mathlib

/-!
# Proof of `oeis-a346211.R1.H1`

We give an exact linear-time computable evaluator `kComp` for the Kempner function `K m`
on positive integers using modular factorial accumulation, prove `K m = kComp m` for all
`m ≥ 1`, and verify `kComp m ≠ kComp (m + 1)` for every `1 ≤ m ≤ 60`.
-/

namespace OMA.Proof_oeis_a346211_R1_H1

open OMA.S_oeis_a346211

private def findKAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, acc =>
    let acc' := (acc * k) % m
    if acc' = 0 then k else findKAux m fuel (k + 1) acc'

private def kComp (m : ℕ) : ℕ :=
  findKAux m m 1 (1 % m)

private lemma K_eq_of_spec {m k : ℕ} (hk : 0 < k) (hdvd : m ∣ k.factorial)
    (hmin : ∀ j, 0 < j → j < k → ¬ m ∣ j.factorial) : K m = k := by
  unfold K
  apply le_antisymm
  · exact Nat.sInf_le ⟨hk, hdvd⟩
  · apply le_csInf (⟨k, hk, hdvd⟩ : ({j | 0 < j ∧ m ∣ j.factorial} : Set ℕ).Nonempty)
    intro j hj
    by_contra hlt
    exact hmin j hj.1 (by omega) hj.2

private lemma findKAux_eq_K {m : ℕ} :
    ∀ fuel k acc, 0 < k → acc = (k - 1).factorial % m →
      (∀ j, 0 < j → j < k → ¬ m ∣ j.factorial) →
      (∃ t, t < fuel ∧ m ∣ (k + t).factorial) →
      findKAux m fuel k acc = K m
  | 0, _, _, _, _, _, ⟨_, ht, _⟩ => (Nat.not_lt_zero _ ht).elim
  | fuel + 1, k, acc, hk, hacc, hmin, ⟨t, ht, htdvd⟩ => by
    have hfac : k.factorial = (k - 1).factorial * k := by
      cases k with
      | zero => omega
      | succ n => simp [Nat.factorial_succ, Nat.mul_comm]
    have hmod : (acc * k) % m = k.factorial % m := by
      rw [hacc, Nat.mod_mul_mod, ← hfac]
    simp only [findKAux]
    by_cases hz : (acc * k) % m = 0
    · rw [if_pos hz]
      have hdvd : m ∣ k.factorial := Nat.dvd_of_mod_eq_zero (hmod.symm.trans hz)
      exact (K_eq_of_spec hk hdvd hmin).symm
    · rw [if_neg hz]
      have hndvd : ¬ m ∣ k.factorial := fun h => hz (hmod.trans (Nat.mod_eq_zero_of_dvd h))
      have hmin' : ∀ j, 0 < j → j < k + 1 → ¬ m ∣ j.factorial := by
        intro j hj hlt
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
        · exact hndvd
        · exact hmin j hj hlt'
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp only [Nat.add_zero] at htdvd
        exact hndvd htdvd
      refine findKAux_eq_K fuel (k + 1) ((acc * k) % m) (by omega) ?_ hmin' ?_
      · simpa using hmod
      · refine ⟨t - 1, by omega, ?_⟩
        have heq : k + 1 + (t - 1) = k + t := by omega
        rwa [heq]

private lemma K_eq_kComp {m : ℕ} (hm : 1 ≤ m) : K m = kComp m := by
  unfold kComp
  symm
  refine findKAux_eq_K m 1 (1 % m) (by omega) (by simp) (fun j hj hlt => by omega) ?_
  refine ⟨m - 1, by omega, ?_⟩
  have heq : 1 + (m - 1) = m := by omega
  rw [heq]
  exact Nat.dvd_factorial (by omega) le_rfl

private lemma kComp_ne_succ_fin : ∀ m : Fin 61, 1 ≤ m.val → kComp m.val ≠ kComp (m.val + 1) := by
  decide

end OMA.Proof_oeis_a346211_R1_H1

theorem OMA.solution : OMA.R_oeis_a346211_R1.H1 := by
  intro m hm1 hm60
  rw [OMA.Proof_oeis_a346211_R1_H1.K_eq_kComp hm1,
      OMA.Proof_oeis_a346211_R1_H1.K_eq_kComp (by omega)]
  exact OMA.Proof_oeis_a346211_R1_H1.kComp_ne_succ_fin ⟨m, by omega⟩ hm1
