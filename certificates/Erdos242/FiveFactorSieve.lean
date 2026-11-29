import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

namespace SchinzelFiveFactors

/-- The proper-divisor exclusion in the registered numerator-five step. -/
def Avoid (p : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ (5 ∣ q + 1)

private lemma residues {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (hm : (i*j) % 5 = 1) (hi2 : i ≠ 2) (hi4 : i ≠ 4) (hj2 : j ≠ 2) :
    i = 1 := by
  interval_cases i <;> interval_cases j <;> norm_num at *

private lemma all_divisors {p N : ℕ} (hN : p+1 = 2*N) (hp : p % 5 = 1)
    (avoid : Avoid p) : ∀ d : ℕ, d ∣ N → d % 5 = 1 := by
  have hmod : N % 5 = 1 := by omega
  have no4 (q : ℕ) (hq : q ∣ 2*N) : q % 5 ≠ 4 := by
    intro hr
    rw [← hN] at hq
    have := Nat.le_of_dvd (by omega : 0 < p+1) hq
    exact avoid q (by omega) (by omega) hq (by omega)
  have no2 (q : ℕ) (hq : q ∣ N) : q % 5 ≠ 2 := by
    have := no4 (2*q) (Nat.mul_dvd_mul_left 2 hq)
    omega
  intro d hd
  obtain ⟨e, he⟩ := hd
  have hd : d ∣ N := ⟨e, he⟩
  have he' : e ∣ N := ⟨d, he.trans (Nat.mul_comm _ _)⟩
  have hm : ((d % 5)*(e % 5)) % 5 = 1 := by
    rw [← Nat.mul_mod, ← he, hmod]
  exact residues (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hm
    (no2 _ hd) (no4 _ (hd.trans (dvd_mul_left _ _))) (no2 _ he')

private lemma mod_one_of_prime_factors (d : ℕ) (hd : d ≠ 0)
    (hf : ∀ r, r.Prime → r ∣ d → r % 5 = 1) : d % 5 = 1 := by
  induction d using Nat.recOnMul with
  | zero => contradiction
  | one => decide
  | prime p hp => exact hf p hp (dvd_refl _)
  | mul a b ia ib =>
    have ha := ia (left_ne_zero_of_mul hd)
      (fun r hr h => hf r hr (h.trans (dvd_mul_right a b)))
    have hb := ib (right_ne_zero_of_mul hd)
      (fun r hr h => hf r hr (h.trans (dvd_mul_left b a)))
    rw [Nat.mul_mod, ha, hb]

/-- In the remaining classes, the sieve is exactly a restriction on the prime factors
of the half-successor. No primality assumption on p is needed. -/
theorem avoid_iff {p N : ℕ} (hN : p+1 = 2*N) (hp : p % 5 = 1) :
    Avoid p ↔ ∀ r : ℕ, r.Prime → r ∣ N → r % 5 = 1 := by
  constructor
  · intro h r _ hr
    exact all_divisors hN hp h r hr
  · intro h q hq _ hd hbad
    rw [hN] at hd
    have hdiv (d : ℕ) (hd' : d ∣ N) : d % 5 = 1 :=
      mod_one_of_prime_factors d (fun hz => by subst d; simp_all)
        (fun r hr hrd => h r hr (hrd.trans hd'))
    by_cases he : 2 ∣ q
    · obtain ⟨d, rfl⟩ := he
      have hmod := hdiv d (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
      omega
    · have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm
      have hmod := hdiv q (hc.dvd_of_dvd_mul_left hd)
      omega

/-- The class 181 modulo 420 in the merged four-class reduction is impossible. -/
theorem exclude_181 {p : ℕ} (hr : p % 420 = 181) : ¬ Avoid p := by
  intro h
  exact h 14 (by decide) (by omega) (by omega) (by decide)

end SchinzelFiveFactors
#print axioms SchinzelFiveFactors.avoid_iff
#print axioms SchinzelFiveFactors.exclude_181
