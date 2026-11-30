import ShellDenominator
import Mathlib.NumberTheory.Bertrand

/-! Retain the product of large primes in the central-binomial proof of
Bertrand's postulate (Mathlib.NumberTheory.Bertrand). -/
namespace OddZetaEuler
open Finset Nat

theorem central_binomial_shell (n : ℕ) (hn : 2<n) :
    centralBinom n ≤ ((2*n)^sqrt (2*n) * 4^(2*n/3)) * shellProduct n := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f (p : ℕ) := p^(centralBinom n).factorization p
  have pos : 0 < 2*n := by omega
  have hd : centralBinom n = ∏ p ∈ S, f p := by
    rw [←prod_pow_factorization_centralBinom n]
    symm
    apply prod_filter_of_ne
    intro p _ h
    by_contra np
    exact h (by simp [f,factorization_eq_zero_of_not_prime _ np])
  let A := S.filter (· ≤ sqrt (2*n))
  let B := S.filter (fun p => ¬p ≤ sqrt (2*n))
  have factor : centralBinom n = (∏ p ∈ A, f p) * ∏ p ∈ B, f p :=
    hd.trans (prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n)) f).symm
  have small : ∏ p ∈ A, f p ≤ (2*n)^sqrt (2*n) := by
    refine (prod_le_prod' fun p _ => (show f p ≤ 2*n from pow_factorization_choose_le pos)).trans ?_
    rw [prod_const]
    apply pow_right_mono₀ pos
    have hcard : (Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by simp
    refine (card_le_card (s := A) (t := Icc 1 (sqrt (2*n))) ?_).trans hcard.le
    intro p h
    obtain ⟨hp,hb⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos,hb⟩
  have bound (p : ℕ) (hp : p∈B) : f p ≤ p := by
    obtain ⟨hS,hb⟩ := mem_filter.mp hp
    apply (pow_right_mono₀ (mem_filter.mp hS).2.pos ?_).trans (pow_one p).le
    exact factorization_choose_le_one (sqrt_lt'.mp (lt_of_not_ge hb))
  let M := B.filter (· ≤ n)
  let L := B.filter (fun p => ¬p ≤ n)
  have medium : ∏ p ∈ M, f p ≤ 4^(2*n/3) := by
    let C := M.filter (· ≤ 2*n/3)
    have trunc : ∏ p ∈ C, f p = ∏ p ∈ M, f p := by
      apply prod_filter_of_ne
      intro p hp h
      by_contra! hcut
      have hpn := (mem_filter.mp hp).2
      have vanish := factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn
        (by omega : 2*n < 3*p)
      exact h (by simp [f,vanish])
    rw [←trunc]
    refine (prod_le_prod' fun p hp => bound p (mem_filter.mp (mem_filter.mp hp).1).1).trans ?_
    apply le_trans _ (primorial_le_four_pow (2*n/3))
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hM,hcut⟩ := mem_filter.mp hp
      have pr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hM).1).1).2
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩
    · intro p hp _
      exact (mem_filter.mp hp).2.pos
  have large : ∏ p ∈ L, f p ≤ shellProduct n := by
    refine (prod_le_prod' fun p hp => bound p (mem_filter.mp hp).1).trans ?_
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hb,hpn⟩ := mem_filter.mp hp
      obtain ⟨hr,pr⟩ := mem_filter.mp (mem_filter.mp hb).1
      exact mem_filter.mpr ⟨hr,pr,lt_of_not_ge hpn⟩
    · intro p hp _
      exact (mem_filter.mp hp).2.1.pos
  rw [factor,←prod_filter_mul_prod_filter_not B (· ≤ n),mul_assoc]
  exact Nat.mul_le_mul small (Nat.mul_le_mul medium large)

#print axioms central_binomial_shell
end OddZetaEuler
