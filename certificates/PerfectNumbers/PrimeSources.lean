import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Squarefree

/-!
# Divisor sums of prime-power components of a perfect number

Writing σ for the sum of divisors, the complementary divisor sum has valuation
vₚ(σ(N / p^vₚ(N))) = vₚ(2N). For odd perfect N and p ≡ 1 mod 4, every prime
component whose divisor sum is divisible by p has a nonzero square as its base modulo p.

For the exclusions involving 3, 5 and 11, compare Joshua Zelinsky, On the small prime
factors of a non-deficient number, Integers 23 (2023), Lemma 16.
https://math.colgate.edu/~integers/x13/x13.pdf
The proofs below use explicit abundant divisors.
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

private theorem sum_blocks {n : ℕ} {x : ZMod n} {b : ℕ}
    (block : ∑ i ∈ Finset.range b, x ^ i = 0) (t : ℕ) :
    ∑ i ∈ Finset.range (b * t), x ^ i = 0 := by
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
  apply sum_blocks
  have hres : r % 4 = 1 ∨ r % 4 = 3 := by obtain ⟨s, hs⟩ := ho; omega
  rw [← ZMod.natCast_mod r 4]
  rcases hres with h | h <;> rw [h] <;> decide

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

private theorem order_dvd_exponent_succ {p r a : ℕ} (hr : r.Prime)
    (hs : p ∣ sigma 1 (r ^ a)) : orderOf (r : ZMod p) ∣ a + 1 := by
  apply orderOf_dvd_of_pow_eq_one
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hs
  rw [sigma_one_apply_prime_pow hr, Nat.cast_sum] at hz
  simp only [Nat.cast_pow] at hz
  have hgeom := geom_sum_mul (r : ZMod p) (a + 1)
  rw [hz, zero_mul] at hgeom
  exact sub_eq_zero.mp hgeom.symm

private theorem four_not_dvd_component_sum {N r : ℕ} (ho : Odd N) (hN : Nat.Perfect N)
    (hmem : r ∈ N.primeFactors) : ¬ 4 ∣ sigma 1 (r ^ N.factorization r) := by
  have hd := Finset.dvd_prod_of_mem (fun s => sigma 1 (s ^ N.factorization s)) hmem
  rw [product_of_components hN] at hd
  intro h
  have hbad := h.trans hd
  obtain ⟨t, ht⟩ := ho
  omega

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
  have horder := order_dvd_exponent_succ hr hsource
  have hmod : ¬ 4 ∣ N.factorization r + 1 := fun h =>
    four_not_dvd_component_sum ho hN hmem
      (four_dvd_sigma hr (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)) h)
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

set_option maxRecDepth 8192 in
/-- The only possible prime sources less than 101. For primes congruent to 3
modulo 4, the component exponent must be even, giving a sharper filter. -/
theorem small_sources_101 {N r : ℕ} (ho : Odd N) (hN : Nat.Perfect N)
    (hmem : r ∈ N.primeFactors) (hs : 101 ∣ sigma 1 (r ^ N.factorization r)) (hlt : r < 101) :
    r ∈ ([5, 13, 17, 19, 31, 37, 71, 79, 97] : List ℕ) := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hp : Nat.Prime 101 := Fact.out
  have hr := Nat.prime_of_mem_primeFactors hmem
  have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
  obtain ⟨hne, hsq⟩ := square_of_prime_source ho hN hp (by decide) hmem hs
  have hnz : (r : ZMod 101) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  have h50 : (r : ZMod 101)^50 = 1 := (ZMod.euler_criterion 101 hnz).mp hsq
  have h25 : r % 4 = 3 → (r : ZMod 101)^25 = 1 := by
    intro hmod
    have hlen : ¬ 2 ∣ N.factorization r + 1 := by
      rintro ⟨t, ht⟩
      apply four_not_dvd_component_sum ho hN hmem
      apply (ZMod.natCast_eq_zero_iff _ 4).mp
      rw [sigma_one_apply_prime_pow hr, Nat.cast_sum]
      simp only [Nat.cast_pow]
      rw [ht, ← ZMod.natCast_mod r 4, hmod]
      exact sum_blocks (by decide) t
    have hd := order_dvd_exponent_succ hr hs
    have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hlen (h.trans hd))).symm
    exact orderOf_dvd_iff_pow_eq_one.mp
      (hcop.dvd_of_dvd_mul_left (show orderOf (r : ZMod 101) ∣ 2 * 25 from
        orderOf_dvd_of_pow_eq_one h50))
  have finite_check : ∀ s ∈ Finset.range 101, s.Prime → s % 2 = 1 →
      (s : ZMod 101)^50 = 1 → (s % 4 = 3 → (s : ZMod 101)^25 = 1) →
      s ∈ ([5, 13, 17, 19, 31, 37, 71, 79, 97] : List ℕ) := by decide +kernel
  exact finite_check _ (Finset.mem_range.mpr hlt) hr (Nat.odd_iff.mp hodd) h50 h25


private theorem order_eq_from_divisors {x : ZMod 101} {d : ℕ} (hd : 0 < d)
    (hx : x ^ d = 1)
    (hmin : ∀ j ∈ Finset.range d, j ∣ d → 0 < j → x ^ j ≠ 1) : orderOf x = d := by
  have hdiv := orderOf_dvd_of_pow_eq_one hx
  have hle := Nat.le_of_dvd hd hdiv
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdiv hd
  by_contra hne
  have hlt : orderOf x < d := by omega
  exact hmin _ (Finset.mem_range.mpr hlt) hdiv hpos (pow_orderOf_eq_one x)

/-- The seven possible sources below 101 in a square component all have order 25. -/
private theorem order_25_of_list {r : ℕ}
    (hr : r ∈ ([5, 19, 31, 37, 71, 79, 97] : List ℕ)) :
    orderOf (r : ZMod 101) = 25 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact order_eq_from_divisors (by decide) (by decide +kernel) (by decide +kernel)

/-- For any of the seven small square-part sources the exponent is 24 modulo 50. -/
theorem square_source_exponent_101 {r a : ℕ} (hr : r.Prime)
    (hsmall : r ∈ ([5, 19, 31, 37, 71, 79, 97] : List ℕ))
    (heven : a % 2 = 0) (hs : 101 ∣ sigma 1 (r ^ a)) : a % 50 = 24 := by
  have h := order_dvd_exponent_succ hr hs
  rw [order_25_of_list hsmall] at h
  omega

/-- The Euler component requires exponent 9 modulo 20 at 17, and 49 modulo 100
for each of the four other possible sources below 101. -/
theorem euler_source_exponent_101 {r a : ℕ} (hr : r.Prime)
    (hsmall : r ∈ ([5, 13, 17, 37, 97] : List ℕ))
    (heuler : a % 4 = 1) (hs : 101 ∣ sigma 1 (r ^ a)) :
    (r = 17 ∧ a % 20 = 9) ∨ (r ≠ 17 ∧ a % 100 = 49) := by
  have h := order_dvd_exponent_succ hr hs
  by_cases h17 : r = 17
  · subst r
    have horder : orderOf ((17 : ℕ) : ZMod 101) = 10 :=
      order_eq_from_divisors (by decide) (by decide +kernel) (by decide +kernel)
    rw [horder] at h
    exact Or.inl ⟨rfl, by omega⟩
  · refine Or.inr ⟨h17, ?_⟩
    by_cases h13 : r = 13
    · subst r
      have horder : orderOf ((13 : ℕ) : ZMod 101) = 50 :=
        order_eq_from_divisors (by decide) (by decide +kernel) (by decide +kernel)
      rw [horder] at h
      omega
    · have h25 : orderOf (r : ZMod 101) = 25 := by
        apply order_25_of_list
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hsmall ⊢
        tauto
      rw [h25] at h
      omega

private theorem abundant_forced_divisor : Nat.Abundant (5 ^ 3 * 3333 ^ 2) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply]
  rw [show (3333 : ℕ)^2 = 3^2 * (11^2 * 101^2) by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (5^3).Coprime (3^2 * (11^2 * 101^2))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^2).Coprime (11^2 * 101^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (11^2).Coprime (101^2)),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 101)]
  decide

/-- The Euler prime 5 cannot supply a factor 101: a divisor forced by its component
would already be abundant. This permits 5 dividing a square component. -/
theorem five_not_euler_source {k m : ℕ} (hk : k % 4 = 1) (hcop : Nat.Coprime 5 m)
    (hn : Nat.Perfect (5 ^ k * m ^ 2)) : ¬ 101 ∣ sigma 1 (5 ^ k) := by
  intro hs
  have hk100 : k % 100 = 49 := by
    have h := euler_source_exponent_101 (r := 5) (by decide) (by decide) hk hs
    rcases h with h | h
    · omega
    · exact h.2
  have hk50 : 50 ∣ k + 1 := by omega
  have hforced : 3333 ∣ sigma 1 (5 ^ k) := by
    apply (ZMod.natCast_eq_zero_iff _ 3333).mp
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5), Nat.cast_sum]
    simp only [Nat.cast_pow]
    obtain ⟨t, ht⟩ := hk50
    rw [ht]
    exact sum_blocks (by decide +kernel) t
  have hprod : sigma 1 (5 ^ k) * sigma 1 (m ^ 2) = 2 * (5 ^ k * m ^ 2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left k).pow_right 2), sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hdiv : 3333 ∣ 2 * (5 ^ k * m ^ 2) :=
    hprod ▸ hforced.trans (dvd_mul_right _ _)
  have hm2 := ((by decide : Nat.Coprime 3333 5).pow_right k).dvd_of_dvd_mul_left
    ((by decide : Nat.Coprime 3333 2).dvd_of_dvd_mul_left hdiv)
  have hsfree : Squarefree (3333 : ℕ) := by
    rw [show (3333 : ℕ) = 3 * (11 * 101) by decide,
      Nat.squarefree_mul (by decide : Nat.Coprime 3 (11 * 101)),
      Nat.squarefree_mul (by decide : Nat.Coprime 11 101)]
    exact ⟨(by decide : Nat.Prime 3).prime.squarefree,
      (by decide : Nat.Prime 11).prime.squarefree, (by decide : Nat.Prime 101).prime.squarefree⟩
  have hm := (hsfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hm2
  have hd : 5 ^ 3 * 3333 ^ 2 ∣ 5 ^ k * m ^ 2 :=
    Nat.mul_dvd_mul (pow_dvd_pow 5 (by omega)) (pow_dvd_pow_of_dvd hm 2)
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient hn.2.ne).mp hn).1
    (abundant_forced_divisor.of_dvd hd hn.2.ne')

private theorem square_dvd_of_three_mod_four {N r : ℕ} (ho : Odd N) (hn : N.Perfect)
    (hr : r.Prime) (hmod : r % 4 = 3) (hd : r ∣ N) : r^2 ∣ N := by
  have he := hr.factorization_pos_of_dvd hn.2.ne' hd
  apply (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr
  by_contra! hsmall
  have h1 : N.factorization r = 1 := by omega
  apply four_not_dvd_component_sum ho hn (Nat.mem_primeFactors.mpr ⟨hr, hd, hn.2.ne'⟩)
  rw [h1, sigma_one_apply_prime_pow hr]
  simp [Finset.sum_range_succ]
  omega

private theorem abundant_three_five_eleven_seventyone :
    Nat.Abundant (5^3 * (3^2 * (11^2 * 71))) := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (5^3).Coprime (3^2 * (11^2 * 71))),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^2).Coprime (11^2 * 71)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (11^2).Coprime 71),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    show sigma 1 71 = 72 by rw [sigma_one_apply]; decide]
  decide

/-- In an odd perfect multiple of 3, the exponent of 5 cannot be 4 modulo 5.
The divisor sum would force 11 and 71 into the number, producing an abundant divisor. -/
theorem five_exponent_restriction {N : ℕ} (ho : Odd N) (hn : N.Perfect) (h3 : 3 ∣ N) :
    ¬ 5 ∣ N.factorization 5 + 1 := by
  intro he
  have hp : Nat.Prime 5 := by decide
  have h5pow : 5^3 ∣ N := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
  have h5 : 5 ∣ N := (dvd_pow_self 5 (by decide : 3 ≠ 0)).trans h5pow
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, h5, hn.2.ne'⟩
  have hforced : 781 ∣ sigma 1 (5 ^ N.factorization 5) := by
    apply (ZMod.natCast_eq_zero_iff _ 781).mp
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp only [Nat.cast_pow]
    obtain ⟨t, ht⟩ := he
    rw [ht]
    exact sum_blocks (by decide +kernel) t
  have hd := Finset.dvd_prod_of_mem (fun r => sigma 1 (r ^ N.factorization r)) hmem
  rw [product_of_components hn] at hd
  have h781 := (by decide : Nat.Coprime 781 2).dvd_of_dvd_mul_left (hforced.trans hd)
  have h11 := (by decide : 11 ∣ 781).trans h781
  have h71 := (by decide : 71 ∣ 781).trans h781
  have h9 := square_dvd_of_three_mod_four ho hn (by decide : Nat.Prime 3) (by decide) h3
  have h121 := square_dvd_of_three_mod_four ho hn (by decide : Nat.Prime 11) (by decide) h11
  have hbad := (by decide : Nat.Coprime (5^3) (3^2 * (11^2 * 71))).mul_dvd_of_dvd_of_dvd h5pow
    ((by decide : Nat.Coprime (3^2) (11^2 * 71)).mul_dvd_of_dvd_of_dvd h9
      ((by decide : Nat.Coprime (11^2) 71).mul_dvd_of_dvd_of_dvd h121 h71))
  exact ((Nat.perfect_iff_not_abundant_and_not_deficient hn.2.ne).mp hn).1
    (abundant_three_five_eleven_seventyone.of_dvd hbad hn.2.ne')

theorem five_source_requires_three_absent {N : ℕ} (ho : Odd N) (hn : N.Perfect)
    (hs : 101 ∣ sigma 1 (5 ^ N.factorization 5)) : ¬ 3 ∣ N := by
  intro h3
  have h := order_dvd_exponent_succ (by decide : Nat.Prime 5) hs
  rw [order_25_of_list (r := 5) (by decide)] at h
  exact five_exponent_restriction ho hn h3 ((by decide : 5 ∣ 25).trans h)

end PerfectCofactor
#print axioms PerfectCofactor.valuation
#print axioms PerfectCofactor.valuation_101
#print axioms PerfectCofactor.square_of_prime_source
#print axioms PerfectCofactor.exists_square_prime_source
#print axioms PerfectCofactor.square_prime_source_101
#print axioms PerfectCofactor.small_sources_101
#print axioms PerfectCofactor.square_source_exponent_101
#print axioms PerfectCofactor.euler_source_exponent_101
#print axioms PerfectCofactor.five_not_euler_source
#print axioms PerfectCofactor.five_exponent_restriction
#print axioms PerfectCofactor.five_source_requires_three_absent
