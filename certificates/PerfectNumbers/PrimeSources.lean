import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Divisor sums of prime-power components of a perfect number

Writing σ for the sum of divisors, the complementary divisor sum has valuation
vₚ(σ(N / p^vₚ(N))) = vₚ(2N). For odd perfect N and p ≡ 1 mod 4, every prime
component whose divisor sum is divisible by p has a nonzero square as its base modulo p.
-/

namespace PerfectCofactor
open ArithmeticFunction

/-- Removing the p-part of a perfect number leaves a divisor sum with the same
p-adic valuation as 2N, including the extra factor when p = 2. -/
theorem valuation {N p : ℕ} (hN : Nat.Perfect N) (hp : p.Prime) :
    (sigma 1 (N / p ^ N.factorization p)).factorization p =
      (2 : ℕ).factorization p + N.factorization p := by
  let e := N.factorization p
  let M := N / p ^ e
  have hcop : p.Coprime M := Nat.coprime_ordCompl hp hN.2.ne'
  have hdecomp : p ^ e * M = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hsplit : sigma 1 (p ^ e) * sigma 1 M = 2 * N := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e), hdecomp,
      sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN
  have hunit : p.Coprime (sigma 1 (p ^ e)) := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_succ]
    simp
  have hnonzero : sigma 1 (p ^ e) * sigma 1 M ≠ 0 := by
    rw [hsplit]
    exact mul_ne_zero (by decide) hN.2.ne'
  have h := congrArg (fun n : ℕ => n.factorization p) hsplit
  simp only [Nat.factorization_mul (left_ne_zero_of_mul hnonzero)
      (right_ne_zero_of_mul hnonzero), Nat.factorization_mul (by decide : 2 ≠ 0) hN.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hunit),
    zero_add] at h
  exact h

/-- In particular a factor 101^e of N occurs to exactly exponent e in the divisor sum
of the complementary factor. -/
theorem valuation_101 {N : ℕ} (hN : Nat.Perfect N) :
    (sigma 1 (N / 101 ^ N.factorization 101)).factorization 101 = N.factorization 101 := by
  simpa [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 101 ∣ 2)] using
    valuation hN (by decide : Nat.Prime 101)

private theorem four_term_blocks (x : ZMod 4) (hx : x = 1 ∨ x = 3) (t : ℕ) :
    ∑ i ∈ Finset.range (4 * t), x ^ i = 0 := by
  have block : ∑ i ∈ Finset.range 4, x ^ i = 0 := by
    rcases hx with rfl | rfl <;> decide
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, block, mul_zero]

private theorem four_dvd_sigma {r a : ℕ} (hr : r.Prime) (ho : Odd r)
    (h : 4 ∣ a + 1) : 4 ∣ sigma 1 (r ^ a) := by
  obtain ⟨t, ht⟩ := h
  apply (ZMod.natCast_eq_zero_iff _ 4).mp
  rw [sigma_one_apply_prime_pow hr, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [ht]
  apply four_term_blocks
  have hres : r % 4 = 1 ∨ r % 4 = 3 := by obtain ⟨s, hs⟩ := ho; omega
  rw [← ZMod.natCast_mod r 4]
  rcases hres with h | h <;> simp [h]

private theorem dvd_twice_of_dvd_four_times {d b : ℕ} (hd : d ∣ 4 * b)
    (hfour : ¬ 4 ∣ d) : d ∣ 2 * b := by
  have h : d ∣ 2 * (2 * b) := by simpa [← Nat.mul_assoc] using hd
  by_cases he : 2 ∣ d
  · obtain ⟨e, rfl⟩ := he
    have heodd : ¬ 2 ∣ e := by omega
    have hecop := (Nat.prime_two.coprime_iff_not_dvd.mpr heodd).symm
    exact Nat.mul_dvd_mul_left 2
      (hecop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h))
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left h

private theorem product_of_components {N : ℕ} (hN : Nat.Perfect N) :
    (∏ r ∈ N.primeFactors, sigma 1 (r ^ N.factorization r)) = 2 * N := by
  calc
    _ = sigma 1 N := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ hN.2.ne']
      simp [Finsupp.prod]
    _ = _ := (sigma_one_apply N).trans ((Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).mp hN)

/-- If p is 1 modulo 4, every prime component whose divisor sum supplies a factor p
in an odd perfect number has a nonzero quadratic-residue base modulo p. -/
theorem square_of_prime_source {N p r : ℕ} (ho : Odd N) (hN : Nat.Perfect N)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hmem : r ∈ N.primeFactors)
    (hsource : p ∣ sigma 1 (r ^ N.factorization r)) :
    r ≠ p ∧ IsSquare (r : ZMod p) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hr := Nat.prime_of_mem_primeFactors hmem
  have hrne : r ≠ p := by
    intro heq
    subst r
    have hu : Nat.Coprime p (sigma 1 (p ^ N.factorization p)) := by
      rw [sigma_one_apply_prime_pow hp, geom_sum_succ]
      simp
    exact (hp.coprime_iff_not_dvd.mp hu) hsource
  refine ⟨hrne, ?_⟩
  have hnz : (r : ZMod p) ≠ 0 := by
    intro h
    exact hrne ((Nat.prime_dvd_prime_iff_eq hp hr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  have horder : orderOf (r : ZMod p) ∣ N.factorization r + 1 := by
    apply orderOf_dvd_of_pow_eq_one
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hsource
    rw [sigma_one_apply_prime_pow hr, Nat.cast_sum] at hz
    simp only [Nat.cast_pow] at hz
    have hgeom := geom_sum_mul (r : ZMod p) (N.factorization r + 1)
    rw [hz, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hmod : ¬ 4 ∣ N.factorization r + 1 := by
    intro h
    have h4 := four_dvd_sigma hr (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)) h
    have hprodD := Finset.dvd_prod_of_mem (fun s => sigma 1 (s ^ N.factorization s)) hmem
    rw [product_of_components hN] at hprodD
    have hbad := h4.trans hprodD
    obtain ⟨t, ht⟩ := ho
    omega
  have hperiod := ZMod.orderOf_dvd_card_sub_one hnz
  have heq : p - 1 = 4 * (p / 4) := by omega
  rw [heq] at hperiod
  have hhalf : p / 2 = 2 * (p / 4) := by omega
  apply (ZMod.euler_criterion p hnz).mpr
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hhalf]
  exact dvd_twice_of_dvd_four_times hperiod (fun h => hmod (h.trans horder))

/-- Every prime divisor p congruent to 1 modulo 4 of an odd perfect N
has a distinct prime divisor r of N that supplies p and is a square modulo p. -/
theorem exists_square_prime_source {N p : ℕ} (ho : Odd N) (hN : Nat.Perfect N)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hd : p ∣ N) :
    ∃ r ∈ N.primeFactors, r ≠ p ∧ p ∣ sigma 1 (r ^ N.factorization r) ∧
      IsSquare (r : ZMod p) := by
  have hdiv : p ∣ ∏ r ∈ N.primeFactors, sigma 1 (r ^ N.factorization r) := by
    rw [product_of_components hN]
    exact hd.trans (dvd_mul_left N 2)
  obtain ⟨r, hmem, hs⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  obtain ⟨hr, hsq⟩ := square_of_prime_source ho hN hp hp4 hmem hs
  exact ⟨r, hmem, hr, hs, hsq⟩

theorem square_prime_source_101 {N : ℕ} (ho : Odd N) (hN : Nat.Perfect N) (hd : 101 ∣ N) :
    ∃ r ∈ N.primeFactors, r ≠ 101 ∧ 101 ∣ sigma 1 (r ^ N.factorization r) ∧
      IsSquare (r : ZMod 101) :=
  exists_square_prime_source ho hN (by decide) (by decide) hd

end PerfectCofactor
#print axioms PerfectCofactor.valuation
#print axioms PerfectCofactor.valuation_101
#print axioms PerfectCofactor.square_of_prime_source
#print axioms PerfectCofactor.exists_square_prime_source
#print axioms PerfectCofactor.square_prime_source_101
