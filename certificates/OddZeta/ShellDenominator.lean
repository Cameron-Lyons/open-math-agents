import PrimeShell
import Mathlib.Data.Nat.GCD.BigOperators

namespace OddZetaEuler
open Finset

def largePrimes (n : ℕ) := (range (2*n+1)).filter (fun p => p.Prime ∧ n<p)
def shellProduct (n : ℕ) := ∏ p ∈ largePrimes n, p

theorem shell_prime_power_dvd (s N p : ℕ) (hs : 0<s) (hp : p.Prime) (odd : 2<p)
    (lo : p≤N) (hi : N<2*p) : p^s ∣ (eulerQ s N).den := by
  let : Fact p.Prime := ⟨hp⟩
  let a := eulerQ s N
  have h := prime_shell_norm s N p hs hp odd lo hi
  have den0 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have eq : a*(a.den : ℚ) = a.num := (eq_div_iff den0).mp a.num_div_den.symm
  have abs := congrArg (padicNorm p) eq
  rw [padicNorm.mul,h] at abs
  have bound := padicNorm.of_int (p:=p) a.num
  have pd : padicNorm p (a.den : ℚ) ≤ (p:ℚ)^(-(s:ℤ)) := by
    rw [zpow_neg,zpow_natCast,inv_eq_one_div,le_div_iff₀ (by positivity : 0 < (p:ℚ)^s),mul_comm,abs]
    exact bound
  have D : ((p^s : ℕ):ℤ) ∣ (a.den:ℤ) := (padicNorm.dvd_iff_norm_le (p:=p)).mpr pd
  exact_mod_cast D

private theorem product_prime_powers_dvd {s d : ℕ} (t : Finset ℕ)
    (pr : ∀ p ∈ t, p.Prime) (dv : ∀ p ∈ t, p^s ∣ d) : (∏ p ∈ t, p^s) ∣ d := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t h ih =>
    rw [prod_insert h]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (dv a (mem_insert_self _ _))
      (ih (fun p hp => pr p (mem_insert_of_mem hp)) (fun p hp => dv p (mem_insert_of_mem hp)))
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.coprime_primes (pr _ (mem_insert_self _ _)) (pr _ (mem_insert_of_mem hp))).mpr
      (fun e => h (e ▸ hp))).pow _ _

theorem shell_dvd_reduced_denominator (s N : ℕ) (hs : 0<s) (hN : 4 ≤ N) :
    (shellProduct (N/2))^s ∣ (eulerQ s N).den := by
  unfold shellProduct
  rw [←Finset.prod_pow]
  apply product_prime_powers_dvd
  · exact fun p hp => (mem_filter.mp hp).2.1
  · intro p hp
    obtain ⟨hr,hp,hl⟩ := mem_filter.mp hp
    obtain hb := mem_range.mp hr
    exact shell_prime_power_dvd s N p hs hp (by omega) (by omega) (by omega)

#print axioms shell_prime_power_dvd
#print axioms shell_dvd_reduced_denominator
end OddZetaEuler
