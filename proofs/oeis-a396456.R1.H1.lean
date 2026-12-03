import OMAReductions.R_oeis_a396456_R1
import Mathlib

/-!
# The Mersenne case of the prime-complete pair classification

Source: OEIS A396456, https://oeis.org/A396456 .

A prime-complete integer has an initial segment of the primes as its prime
support. We show that its odd part can be a Mersenne number 2^m-1 only for
m = 1, 2, or 4. This is H1 in @minimumnz's reduction. Their written
classification and primitive-divisor/primorial approach are recorded in
project desk notes 621667 and 623584.

The base-two Bang–Zsigmondy lemma is reproduced from the upstream proof
proofs/Erdos1052.erdos_1052.R1.H2.R6.H3.R1.H2.R1.H1.lean, which credits
@zzzfu411 (PR #89454). The argument after that lemma specializes it to these
Mersenne numbers. Small multiplicative orders force 8 | m and a large lower
bound on m. The supplement to quadratic reciprocity then puts the primitive
prime above 2m. Mathlib's explicit Chebyshev bound gives the contradiction.
-/

open Polynomial

namespace MersenneBang

def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors (Nat.nonempty_primeFactors.2 h) id
  rwa [maxPF, hx']

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma dvd_sub_one_of_orderOf {q d : ℕ} [Fact q.Prime] (h : orderOf (2 : ZMod q) = d)
    (hd : 0 < d) : d ∣ q - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := by rw [← h]; exact pow_orderOf_eq_one 2
  rw [← h]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0, zero_pow hd.ne'] at h1
  exact zero_ne_one h1

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hm'0)
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by have := hq.pos; positivity
    obtain ⟨c, hc⟩ : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2 : ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le; nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1 : ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by simpa using dvd_sub (hsq.trans hS) key
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := fun {d} hd hdN =>
    le_antisymm (hqmax _ hd (h d hd hdN).1) ((h d hd hdN).2.1 _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]; simp [hq.factorization_pow]
  rw [hNe, ← hf]
  exact (Nat.pow_le_pow_right hq.pos hqe).trans (Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e)

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne'), eval_prod,
    norm_prod, ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun μ hμ => ?_
  rw [mem_primitiveRoots hm] at hμ
  simpa [eval_sub, eval_X, eval_C, hμ.norm'_eq_one hm.ne'] using norm_sub_le Y μ

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne'), eval_prod,
    norm_prod, ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY) fun μ hμ => ?_
  rw [mem_primitiveRoots hm] at hμ
  simpa [eval_sub, eval_X, eval_C, hμ.norm'_eq_one hm.ne'] using norm_sub_norm_le Y μ

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, _ => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs; simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow, hy]; exact one_le_pow₀ (one_le_pow₀ hz))
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3; rw [hy] at h4; rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ (c * (u + 1)) ^ φ := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast; nlinarith
  | succ r hr ih =>
    have h1 := mul_lt_mul_of_pos_left ih (by linarith : (0 : ℝ) < u)
    push_cast; rw [pow_succ]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0 : ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r _ ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  obtain ⟨t, ht⟩ := Nat.totient_even (by omega : 2 < m)
  have : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  omega

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2 : ℂ) (cyclotomic n ℂ)‖ = ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs := by
    simpa using sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
  have hodd : ¬ (2 : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2 : ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2; have := dvd_sub h2 h; norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf; push Not at hf; apply h2
    exact Int.natCast_dvd.2 (by exact_mod_cast (hq.pow_dvd_iff_le_factorization (by omega)).2 hf)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (maxPF n).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ maxPF n := by
    have := le_maxPF (by omega) hq0 hq0n; have := hq0.two_le; omega
  set r := maxPF n with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hnm; omega
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso; have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2 : ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex, show ‖(2 : ℂ)‖ = 2 by norm_num] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r : ℝ) < ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ LB) (pow_pos (by positivity) _).le
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1; simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num) (by rw [hr3']; norm_num)
        rw [hr3']
        exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (totient_ge_two m hm3))
      · refine pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity) ?_ (le_self_pow₀ (by linarith) hφ)
        have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast grow3 r hr4
        push_cast at this; linarith
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) :=
        le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num)
          (le_trans hr3 (Nat.le_self_pow (by omega) r)))
      exact pow_ineq _ _ r _ _ hφ (by positivity) (by positivity) (grow _ hu r hr3)
        (le_self_pow₀ (by linarith) hφ)
  have : ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith


end MersenneBang

namespace PrimeCompleteMersenne

open OMA.S_oeis_a396456

open Real in
private theorem primorial_growth (m : ℕ) (hm : 16777216 ≤ m) :
    2^(m+1) < primorial (2*m) := by
  let x : ℝ := 2*(m : ℝ)
  let z : ℝ := √(√x)
  have mx : (16777216 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 < x := by dsimp [x]; linarith
  have hz : 0 < z := sqrt_pos.mpr (sqrt_pos.mpr (by linarith))
  have hzz : z^2 = √x := sq_sqrt (sqrt_nonneg x)
  have hxx : (√x)^2 = x := sq_sqrt (by linarith)
  have h4 : z^4 = x := by rw [show z^4=(z^2)^2 by ring,hzz,hxx]
  have z64 : 64 ≤ z := by
    by_contra! h
    have h' : z^4 < (64:ℝ)^4 := by gcongr
    dsimp [x] at h4
    linarith
  have logx : log x ≤ 4*z := by
    rw [← h4, log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos hz]
  have logplus : log (x+1) ≤ 1+4*z := by
    have upper : x+1 ≤ 2*x := by linarith
    have le := log_le_log (by linarith : 0 < x+1) upper
    rw [log_mul (by norm_num) (by linarith)] at le
    linarith [log_two_lt_d9]
  have sub : 2*√x*log x ≤ 8*z^3 := by
    rw [← hzz]
    nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr logx)]
  have spare : 1+4*z+8*z^3 < x/4-1 := by
    rw [← h4]
    nlinarith [mul_nonneg (sub_nonneg.mpr z64) (show 0 ≤ z^3 by positivity),
      mul_nonneg (sub_nonneg.mpr z64) (sq_nonneg z),
      mul_nonneg (sub_nonneg.mpr z64) hz.le]
  have half : (x/2-1)/2 ≤ (x/2-1)*log 2 := by
    nlinarith [mul_nonneg (show 0 ≤ x/2-1 by dsimp [x]; linarith) (show 0 ≤ log 2-1/2 by linarith [log_two_gt_d9])]
  have ch := Chebyshev.theta_ge (2*m)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at ch
  push_cast at ch
  change x*log 2 - log (x+1) - 2*√x*log x ≤ log ↑(primorial (2*m)) at ch
  have key : log ((2:ℝ)^(m+1)) < log ↑(primorial (2*m)) := by
    rw [log_pow]; push_cast
    have e : x/2 = (m:ℝ) := by dsimp [x]; ring
    nlinarith [show (x/2-1)*log 2 = x*log 2 - (m+1)*log 2 by rw [← e]; ring]
  have le := lt_of_not_ge (fun contra : (primorial (2*m):ℝ) ≤ 2^(m+1) =>
    key.not_ge (log_le_log (by exact_mod_cast primorial_pos _) contra))
  exact_mod_cast le

-- For an odd p, initial prime support transfers from 2^b*(2^m-1) to its odd part.
private theorem support {b m q p : ℕ} (complete : PrimeComplete (2^b*(2^m-1)))
    (hq : q.Prime) (du : q ∣ 2^m-1) (hp : p.Prime) (hp2 : 2 < p) (pq : p ≤ q) :
    p ∣ 2^m-1 := by
  have h := complete.2 p q hp hq (dvd_mul_of_dvd_right du _) pq
  exact (hp.dvd_mul.mp h).resolve_left fun l => by
    have d := hp.dvd_of_dvd_pow l
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega

/-- A fully checked period table for powers of two modulo a small prime. -/
private theorem force_period (p d m : ℕ) (hd : 0 < d) (period : 2^d ≡ 1 [MOD p])
    (tab : (List.range d).all (fun r => decide (2^r % p = 1 % p → r=0)) = true)
    (dv : p ∣ 2^m-1) : d ∣ m := by
  have one : 2^m ≡ 1 [MOD p] := (Nat.modEq_iff_dvd' (show 1 ≤ 2^m by exact Nat.one_le_two_pow)).mpr dv |>.symm
  have reduce : 2^m ≡ 2^(m%d) [MOD p] := calc
    2^m = 2^(m%d)*(2^d)^(m/d) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(m%d)*1^(m/d) [MOD p] := (period.pow (m/d)).mul_left _
    _ = _ := by simp
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true
    (List.all_eq_true.mp tab (m%d) (List.mem_range.mpr (Nat.mod_lt _ hd))) (reduce.symm.trans one))

private theorem period_5 {m : ℕ} (h : 5 ∣ 2^m-1) : 4 ∣ m :=
  force_period 5 4 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_7 {m : ℕ} (h : 7 ∣ 2^m-1) : 3 ∣ m :=
  force_period 7 3 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_11 {m : ℕ} (h : 11 ∣ 2^m-1) : 10 ∣ m :=
  force_period 11 10 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_17 {m : ℕ} (h : 17 ∣ 2^m-1) : 8 ∣ m :=
  force_period 17 8 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_23 {m : ℕ} (h : 23 ∣ 2^m-1) : 11 ∣ m :=
  force_period 23 11 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_47 {m : ℕ} (h : 47 ∣ 2^m-1) : 23 ∣ m :=
  force_period 47 23 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_59 {m : ℕ} (h : 59 ∣ 2^m-1) : 58 ∣ m :=
  force_period 59 58 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_53 {m : ℕ} (h : 53 ∣ 2^m-1) : 52 ∣ m :=
  force_period 53 52 m (by decide) (by decide +kernel) (by decide +kernel) h

private theorem period_37 {m : ℕ} (h : 37 ∣ 2^m-1) : 36 ∣ m :=
  force_period 37 36 m (by decide) (by decide +kernel) (by decide +kernel) h

/-- The primitive prime cannot be m+1 for these exponents: 2 is a quadratic residue modulo it. -/
private theorem primitive_large {m q : ℕ} (hm : 0 < m) (hm8 : 8 ∣ m) (hq : q.Prime)
    (order : orderOf (2 : ZMod q) = m) (hd : m ∣ q-1) : 2*m ≤ q := by
  let : Fact q.Prime := ⟨hq⟩
  have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) hd
  have ne : q ≠ m+1 := by
    rintro rfl
    have sq := (ZMod.exists_sq_eq_two_iff (p := m+1) (by omega)).mpr (Or.inl (by omega))
    obtain ⟨z, hz⟩ := sq
    have hnz : z≠0 := by
      intro eq
      rw [eq,zero_mul] at hz
      have d : m+1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using hz)
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    have e : (2 : ZMod (m+1))^(m/2) = 1 := by
      rw [hz,←pow_two]
      rw [←pow_mul,show 2*(m/2)=m by omega]
      simpa using ZMod.pow_card_sub_one_eq_one hnz
    have d := orderOf_dvd_of_pow_eq_one e
    rw [order] at d
    have := Nat.le_of_dvd (by omega : 0 < m/2) d
    omega
  obtain ⟨v,hv⟩ := hd
  have v2 : 2 ≤ v := by by_contra! small; interval_cases v <;> (simp_all <;> omega)
  have := Nat.mul_le_mul_left m v2
  omega

private theorem initial_primorial {b m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (complete : PrimeComplete (2^b*(2^m-1))) (du : q ∣ 2^m-1) (large : 2*m ≤ q) :
    primorial (2*m) ∣ 2*(2^m-1) := by
  have pos : 0 < 2^m-1 := by have := Nat.one_lt_two_pow hm.ne'; omega
  unfold primorial
  refine (Finset.prod_dvd_prod_of_subset _ (2*(2^m-1)).primeFactors (fun i => i) ?_).trans
    (Nat.prod_primeFactors_dvd _)
  intro p mem
  obtain ⟨range, hp⟩ := Finset.mem_filter.mp mem
  have bound := Finset.mem_range.mp range
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, by positivity⟩
  by_cases p2 : p=2
  · subst p; exact dvd_mul_right ..
  · exact dvd_mul_of_dvd_right (support complete hq du hp (by have := hp.two_le; omega) (by omega)) _

private theorem incompatible_bounds (x y : ℕ) (lo : y ≤ 2*(x-1)) (hi : x*2 < y) : False := by omega

set_option maxHeartbeats 1000000 in
private theorem classify (bang : ∀ n : ℕ, 7 ≤ n → ∃ q, q.Prime ∧ orderOf (2 : ZMod q)=n)
    {m b : ℕ} (complete : PrimeComplete (2^b*(2^m-1))) : m=1 ∨ m=2 ∨ m=4 := by
  by_cases small : m<7
  · interval_cases m
    · simpa [PrimeComplete] using complete.1
    · decide
    · decide
    · exact False.elim ((by decide : ¬3 ∣ 2^3-1)
        (support complete (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)))
    · decide
    · exact False.elim ((by decide : ¬3 ∣ 2^5-1)
        (support complete (by decide : Nat.Prime 31) (by decide) (by decide) (by decide) (by decide)))
    · exact False.elim ((by decide : ¬5 ∣ 2^6-1)
        (support complete (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide)))
  have hm : 0 < m := by omega
  obtain ⟨q,hq,order⟩ := bang m (by omega)
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q)^m=1 := order ▸ pow_orderOf_eq_one _
  have nz : (2 : ZMod q) ≠ 0 := by
    intro h; rw [h,zero_pow (by omega : m ≠ 0)] at hpow; exact zero_ne_one hpow
  have dm : m ∣ q-1 := order ▸ ZMod.orderOf_dvd_card_sub_one nz
  have le := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) dm
  have du : q ∣ 2^m-1 := (Nat.modEq_iff_dvd' (show 1 ≤ 2^m by exact Nat.one_le_two_pow)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hpow.symm))
  have lo7 : 7 ≤ q := by omega
  have d4 : 4 ∣ m := period_5 (support complete hq du (by decide) (by decide) ((by decide : 5 ≤ 7).trans lo7))
  have d3 : 3 ∣ m := period_7 (support complete hq du (by decide) (by decide) ((by decide : 7 ≤ 7).trans lo7))
  have d12 : 12 ∣ m := Nat.lcm_dvd d4 d3
  have m12 := Nat.le_of_dvd hm d12
  have lo13 : 13 ≤ q := by omega
  have d10 : 10 ∣ m := period_11 (support complete hq du (by decide) (by decide) ((by decide : 11 ≤ 13).trans lo13))
  have d60 : 60 ∣ m := Nat.lcm_dvd d12 d10
  have m60 := Nat.le_of_dvd hm d60
  have lo61 : 61 ≤ q := by omega
  have d8 : 8 ∣ m := period_17 (support complete hq du (by decide) (by decide) ((by decide : 17 ≤ 61).trans lo61))
  have d11 : 11 ∣ m := period_23 (support complete hq du (by decide) (by decide) ((by decide : 23 ≤ 61).trans lo61))
  have d23 : 23 ∣ m := period_47 (support complete hq du (by decide) (by decide) ((by decide : 47 ≤ 61).trans lo61))
  have d58 : 58 ∣ m := period_59 (support complete hq du (by decide) (by decide) ((by decide : 59 ≤ 61).trans lo61))
  have d52 : 52 ∣ m := period_53 (support complete hq du (by decide) (by decide) ((by decide : 53 ≤ 61).trans lo61))
  have d36 : 36 ∣ m := period_37 (support complete hq du (by decide) (by decide) ((by decide : 37 ≤ 61).trans lo61))
  have full := Nat.lcm_dvd d60 (Nat.lcm_dvd d8 (Nat.lcm_dvd d11
    (Nat.lcm_dvd d23 (Nat.lcm_dvd d58 (Nat.lcm_dvd d52 d36)))))
  change 34337160 ∣ m at full
  have lower := Nat.le_of_dvd hm full
  have bound := initial_primorial hm hq complete du (primitive_large hm d8 hq order dm)
  have limit := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm.ne'))) bound
  have bad := primorial_growth m ((by decide : 16777216 ≤ 34337160).trans lower)
  exact (incompatible_bounds _ _ limit (by simpa [pow_succ] using bad)).elim

/-- Increasing the positive power of two preserves the prime support. -/
private theorem add_twos {b z : ℕ} (hb : 0 < b) (small : PrimeComplete (2*z)) :
    PrimeComplete (2^b*z) := by
  have dv : 2*z ∣ 2^b*z := Nat.mul_dvd_mul (dvd_pow_self 2 hb.ne') (dvd_refl z)
  have hz : 0 < z := by have := small.1; omega
  refine ⟨small.1.trans (Nat.le_of_dvd (by positivity) dv), ?_⟩
  intro p q hp hq divides le
  have dq : q ∣ 2*z := by
    rcases hq.dvd_mul.mp divides with a | a
    · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow a) _
    · exact dvd_mul_of_dvd_right a _
  exact (small.2 p q hp hq dq le).trans dv

private theorem check_support {x : ℕ} (large : 2 ≤ x)
    (h : ∀ q ∈ x.primeFactors, ∀ p ∈ Finset.Icc 2 q, p.Prime → p ∣ x) :
    PrimeComplete x := by
  refine ⟨large, fun p q hp hq hd pq => ?_⟩
  exact h q (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩) p
    (Finset.mem_Icc.mpr ⟨hp.two_le, pq⟩) hp

/-- Exactly three Mersenne odd parts occur for a prime-complete integer
with positive two-adic valuation: 1, 3, and 15. -/
theorem primeComplete_mersenne_iff {b m : ℕ} (hb : 0 < b) :
    PrimeComplete (2^b*(2^m-1)) ↔ m=1 ∨ m=2 ∨ m=4 := by
  constructor
  · exact classify MersenneBang.zsigmondy
  · rintro (rfl | rfl | rfl) <;>
      exact add_twos hb (check_support (by decide +kernel) (by decide +kernel))

end PrimeCompleteMersenne

theorem OMA.solution : OMA.R_oeis_a396456_R1.H1 := by
  intro b m hb complete
  exact (PrimeCompleteMersenne.primeComplete_mersenne_iff hb).mp complete
