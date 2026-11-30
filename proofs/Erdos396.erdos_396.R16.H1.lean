import OMAReductions.R_Erdos396_erdos_396_R16
import Mathlib

/-!
Proof of `Erdos396.erdos_396.R16.H1`: shifted central-binomial absorption identity,
automatic `(2k + 1)`-rough prime-power divisibility into `(2n).choose (n + k + 1)`,
and André reflection defect divisibility equivalence.
-/

namespace OMA_Erdos396_R16_H1

open Finset

private lemma descFactorial_eq_prod (m r : ℕ) :
    m.descFactorial r = ∏ i ∈ Finset.range r, (m - i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, Nat.mul_comm]

private lemma descFactorial_mono_left {a b r : ℕ} (hab : a ≤ b) :
    a.descFactorial r ≤ b.descFactorial r := by
  rw [descFactorial_eq_prod, descFactorial_eq_prod]
  exact Finset.prod_le_prod' fun i _ => Nat.sub_le_sub_right hab i

private lemma descFactorial_pos_of_le {m r : ℕ} (h : r ≤ m) : 0 < m.descFactorial r := by
  rw [descFactorial_eq_prod]
  exact Finset.prod_pos fun i hi => by
    have := Finset.mem_range.mp hi
    omega

theorem h1_proof : OMA.R_Erdos396_erdos_396_R16.H1 := by
  intro k n hkn
  have hid :
      (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) =
        n.descFactorial (k + 1) * n.centralBinom := by
    have hfac1 : (n + k + 1).descFactorial (k + 1) * n.factorial = (n + k + 1).factorial := by
      have h := Nat.factorial_mul_descFactorial (show k + 1 ≤ n + k + 1 by omega)
      have heq : n + k + 1 - (k + 1) = n := by omega
      rw [heq, Nat.mul_comm] at h
      exact h
    have hfac2 : n.descFactorial (k + 1) * (n - (k + 1)).factorial = n.factorial := by
      have h := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
      rw [Nat.mul_comm] at h
      exact h
    have hch1 : (2 * n).choose (n + k + 1) * (n + k + 1).factorial * (n - (k + 1)).factorial =
        (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n + k + 1 ≤ 2 * n by omega)
      have heq : 2 * n - (n + k + 1) = n - (k + 1) := by omega
      rw [heq] at h
      exact h
    have hch2 : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have heq : 2 * n - n = n := by omega
      rw [heq] at h
      simpa [Nat.centralBinom_eq_two_mul_choose] using h
    have hpos : 0 < n.factorial * (n - (k + 1)).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) *
          (n.factorial * (n - (k + 1)).factorial)
          = (2 * n).choose (n + k + 1) *
              ((n + k + 1).descFactorial (k + 1) * n.factorial) * (n - (k + 1)).factorial := by
            ring
      _ = (2 * n).choose (n + k + 1) * (n + k + 1).factorial * (n - (k + 1)).factorial := by
            rw [hfac1]
      _ = (2 * n).factorial := hch1
      _ = n.centralBinom * n.factorial * n.factorial := hch2.symm
      _ = n.centralBinom * (n.descFactorial (k + 1) * (n - (k + 1)).factorial) * n.factorial := by
            rw [hfac2]
      _ = n.descFactorial (k + 1) * n.centralBinom *
          (n.factorial * (n - (k + 1)).factorial) := by ring
  refine ⟨hid, ?_⟩
  have hle : (2 * n).choose (n + k + 1) ≤ n.centralBinom := by
    have hpos_df : 0 < (n + k + 1).descFactorial (k + 1) := descFactorial_pos_of_le (by omega)
    have hmono : n.descFactorial (k + 1) ≤ (n + k + 1).descFactorial (k + 1) :=
      descFactorial_mono_left (by omega)
    nlinarith
  intro p e hp h2k hpe
  have hdvd_choose : p ^ e ∣ (2 * n).choose (n + k + 1) := by
    cases e with
    | zero => simp
    | succ e =>
      have hp_dvd : p ∣ n.descFactorial (k + 1) := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) hpe
      rw [descFactorial_eq_prod] at hp_dvd
      obtain ⟨i, hi_mem, hi_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_dvd
      have hi : i < k + 1 := Finset.mem_range.mp hi_mem
      have hnot : ¬ p ∣ (n + k + 1).descFactorial (k + 1) := by
        intro hbad
        rw [descFactorial_eq_prod] at hbad
        obtain ⟨j, hj_mem, hj_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hbad
        have hj : j < k + 1 := Finset.mem_range.mp hj_mem
        have hdiff_dvd : p ∣ (n + k + 1 - j) - (n - i) := Nat.dvd_sub hj_dvd hi_dvd
        have hdiff_pos : 0 < (n + k + 1 - j) - (n - i) := by omega
        have hdiff_lt : (n + k + 1 - j) - (n - i) < p := by omega
        have hple := Nat.le_of_dvd hdiff_pos hdiff_dvd
        omega
      have hcop : Nat.Coprime (p ^ (e + 1)) ((n + k + 1).descFactorial (k + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hnot).pow_left _
      have hmul_dvd : p ^ (e + 1) ∣ (n + k + 1).descFactorial (k + 1) * (2 * n).choose (n + k + 1) := by
        rw [hid]
        exact dvd_mul_of_dvd_left hpe _
      exact hcop.dvd_of_dvd_mul_left hmul_dvd
  refine ⟨hdvd_choose, ?_⟩
  constructor
  · intro hc
    exact Nat.dvd_sub hc hdvd_choose
  · intro hsub
    have hadd := Nat.dvd_add hsub hdvd_choose
    rwa [Nat.sub_add_cancel hle] at hadd

end OMA_Erdos396_R16_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R16.H1 :=
  OMA_Erdos396_R16_H1.h1_proof
