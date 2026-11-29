import OMAStatements.S_oeis_a174490
import Mathlib

/-!
# Proof of OEIS A174490

For `n ≥ 1`, the denominator of `[x^n] exp(∑_{m ≥ 1} x^m / (m * 2^(m^2)))` equals
`2^(n^2) * 2^(padicValNat 2 n)`.

Proof outline:
1. For any odd prime `p`, Dwork's integrality criterion shows `expSeries` has `p`-integral
   coefficients: `F^p = F(X^p) * exp(p * L(X) - L(X^p))`, where `p * L(X) - L(X^p)` has all
   coefficients in `p * ℤ_(p)` (using elementary lifting `p^(r+1) ∣ a^(p^r) - 1`), hence
   `exp(p * L(X) - L(X^p)) ≡ 1 (mod p * ℤ_(p)[[X]])`, and strong induction with Freshman's
   Dream gives `p ∤ (coeff n expSeries).den`.
2. For `p = 2`, differentiating `expSeries` gives the recurrence
   `n * a_n = ∑_{k=1}^n a_{n-k} / 2^(k^2)`. Strong induction shows that
   `2^(n^2 + v_2(n)) * a_n` is a `2`-adic unit for all `n ≥ 0`.
3. Combining (1) and (2) determines `(coeff n expSeries).den` exactly.
-/

namespace OMA.P_oeis_a174490

open PowerSeries OMA.S_oeis_a174490

/-! ## Section 1: `p`-integrality and `p`-divisibility in `ℚ` -/

private def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

private def IsPMul (p : ℕ) (q : ℚ) : Prop := IsPInt p (q / (p : ℚ))

private lemma den_dvd_of_eq_div {q : ℚ} {z : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : q = (z : ℚ) / (d : ℚ)) : q.den ∣ d := by
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (d : ℚ) := by
    rw [Rat.num_div_den]; exact h
  have h2 : (q.num : ℚ) * (d : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    rwa [div_eq_div_iff hqd hdq] at h1
  have h3 : q.num * (d : ℤ) = z * (q.den : ℤ) := by exact_mod_cast h2
  have h4 : (q.den : ℤ) ∣ q.num * (d : ℤ) := ⟨z, by linarith⟩
  have h5 : q.den ∣ q.num.natAbs * d := by
    have := Int.natCast_dvd.mp h4
    simpa [Int.natAbs_mul] using this
  exact q.reduced.symm.dvd_of_dvd_mul_left h5

private lemma isPInt_of_eq_div {p : ℕ} {q : ℚ} {z : ℤ} {d : ℕ} (hd : ¬ (p ∣ d))
    (h : q = (z : ℚ) / (d : ℚ)) : IsPInt p q := by
  have hd0 : d ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero p)
  exact fun hdiv => hd (dvd_trans hdiv (den_dvd_of_eq_div hd0 h))

private lemma isPInt_zero (p : ℕ) (hp : p.Prime) : IsPInt p 0 := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_one (p : ℕ) (hp : p.Prime) : IsPInt p 1 := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_intCast (p : ℕ) (hp : p.Prime) (z : ℤ) : IsPInt p (z : ℚ) := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_natCast (p : ℕ) (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) := by
  unfold IsPInt; simp [hp.not_dvd_one]

private lemma isPInt_neg {p : ℕ} {q : ℚ} (h : IsPInt p q) : IsPInt p (-q) := by
  unfold IsPInt at *; simpa using h

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x + y) := by
  apply isPInt_of_eq_div (z := x.num * y.den + y.num * x.den) (d := x.den * y.den)
  · exact hp.not_dvd_mul hx hy
  · have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x - y) := by
  rw [sub_eq_add_neg]; exact isPInt_add hp hx (isPInt_neg hy)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x * y) := by
  apply isPInt_of_eq_div (z := x.num * y.num) (d := x.den * y.den)
  · exact hp.not_dvd_mul hx hy
  · conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring

private lemma isPInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) (k : ℕ) :
    IsPInt p (x ^ k) := by
  induction k with
  | zero => simpa using isPInt_one p hp
  | succ k ih => rw [pow_succ]; exact isPInt_mul hp ih hx

private lemma isPInt_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPInt_zero p hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPInt_div_nat {p : ℕ} (hp : p.Prime) {x : ℚ} {d : ℕ}
    (hx : IsPInt p x) (hd : ¬ (p ∣ d)) : IsPInt p (x / (d : ℚ)) := by
  apply isPInt_of_eq_div (z := x.num) (d := x.den * d)
  · exact hp.not_dvd_mul hx hd
  · conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    rw [div_div]

private lemma isPMul_zero (p : ℕ) (hp : p.Prime) : IsPMul p 0 := by
  unfold IsPMul; rw [zero_div]; exact isPInt_zero p hp

private lemma isPMul_to_isPInt {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPMul p x) :
    IsPInt p x := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : x = (x / (p : ℚ)) * (p : ℚ) := by field_simp
  rw [this]
  exact isPInt_mul hp hx (isPInt_natCast p hp p)

private lemma isPMul_of_mul_left {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : IsPInt p x) :
    IsPMul p ((p : ℚ) * x) := by
  unfold IsPMul
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rwa [mul_div_cancel_left₀ x hp0]

private lemma isPMul_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPMul p x) (hy : IsPMul p y) : IsPMul p (x + y) := by
  unfold IsPMul at *; rw [add_div]; exact isPInt_add hp hx hy

private lemma isPMul_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPMul p x) (hy : IsPMul p y) : IsPMul p (x - y) := by
  unfold IsPMul at *; rw [sub_div]; exact isPInt_sub hp hx hy

private lemma isPMul_mul_right {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPMul p x) (hy : IsPInt p y) : IsPMul p (x * y) := by
  unfold IsPMul at *; rw [mul_div_right_comm]; exact isPInt_mul hp hx hy

private lemma isPMul_mul_left {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPMul p y) : IsPMul p (x * y) := by
  rw [mul_comm]; exact isPMul_mul_right hp hy hx

private lemma isPMul_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPMul p (f i)) : IsPMul p (∑ i ∈ s, f i) := by
  unfold IsPMul at *
  rw [Finset.sum_div]
  exact isPInt_sum hp s _ hf

private lemma isPInt_of_isPMul_mul {p : ℕ} (hp : p.Prime) {x : ℚ}
    (h : IsPMul p ((p : ℚ) * x)) : IsPInt p x := by
  unfold IsPMul at h
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rwa [mul_div_cancel_left₀ x hp0] at h

private lemma not_isPMul_one {p : ℕ} (hp : p.Prime) : ¬ IsPMul p 1 := by
  unfold IsPMul IsPInt
  have hden : (1 / (p : ℚ)).den = p := by
    have hp0 : p ≠ 0 := hp.ne_zero
    have h1 : (1 / (p : ℚ)).den ∣ p :=
      den_dvd_of_eq_div (z := 1) hp0 (by norm_num)
    have h2 : p ∣ (1 / (p : ℚ)).den := by
      have hmul : (1 / (p : ℚ)).num * (p : ℤ) = (1 / (p : ℚ)).den := by
        have hq : ((1 / (p : ℚ)).num : ℚ) / ((1 / (p : ℚ)).den : ℚ) = 1 / (p : ℚ) :=
          Rat.num_div_den (1 / (p : ℚ))
        have hdn : ((1 / (p : ℚ)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (1 / (p : ℚ)).den_nz
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
        have := (div_eq_div_iff hdn hpq).mp hq
        exact_mod_cast (by linarith : ((1 / (p : ℚ)).num : ℚ) * (p : ℚ) = ((1 / (p : ℚ)).den : ℚ))
      have : (p : ℤ) ∣ ((1 / (p : ℚ)).den : ℤ) := ⟨(1 / (p : ℚ)).num, by linarith⟩
      exact Int.natCast_dvd_natCast.mp this
    exact Nat.dvd_antisymm h1 h2
  rw [hden]
  exact not_not.mpr dvd_rfl

private lemma isPMul_pow_sub_self {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsPInt p q) :
    IsPMul p (q ^ p - q) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnum : (p : ℤ) ∣ q.num ^ p - q.num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card]
    simp
  have hden_cop : (q.den : ZMod p) ≠ 0 := by
    intro h0
    exact hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hden_flt : (p : ℤ) ∣ (q.den : ℤ) ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hden_cop]
    simp
  obtain ⟨c1, hc1⟩ := hnum
  obtain ⟨c2, hc2⟩ := hden_flt
  have hdiv : (p : ℤ) ∣ q.num ^ p - q.num * (q.den : ℤ) ^ (p - 1) := by
    refine ⟨c1 - q.num * c2, ?_⟩
    have : q.num ^ p - q.num * (q.den : ℤ) ^ (p - 1) =
        (q.num ^ p - q.num) - q.num * ((q.den : ℤ) ^ (p - 1) - 1) := by ring
    rw [this, hc1, hc2]
    ring
  obtain ⟨w, hw⟩ := hdiv
  unfold IsPMul
  apply isPInt_of_eq_div (z := w) (d := q.den ^ p)
  · intro hdivp
    exact hq (hp.dvd_of_dvd_pow hdivp)
  · have hdn : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1 : 1 ≤ p := hp.one_le
    have hpow : (q.den : ℚ) ^ p = (q.den : ℚ) * (q.den : ℚ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hp1, pow_add, pow_one]
    have hwq : (q.num : ℚ) ^ p - (q.num : ℚ) * (q.den : ℚ) ^ (p - 1) = (p : ℚ) * (w : ℚ) := by
      exact_mod_cast hw
    conv_lhs => rw [← Rat.num_div_den q]
    rw [div_pow, div_sub_div _ _ (pow_ne_zero p hdn) hdn]
    have hnum_eq : (q.num : ℚ) ^ p * (q.den : ℚ) - (q.den : ℚ) ^ p * (q.num : ℚ) =
        (q.den : ℚ) * ((q.num : ℚ) ^ p - (q.num : ℚ) * (q.den : ℚ) ^ (p - 1)) := by
      rw [hpow]; ring
    rw [hnum_eq, hwq]
    push_cast
    field_simp

/-! ## Section 2: Elementary number-theoretic lemmas -/

private lemma pow_prime_pow_sub_one_dvd_int {p : ℕ} {a : ℤ}
    (h : (p : ℤ) ∣ a - 1) (r : ℕ) : (p : ℤ) ^ (r + 1) ∣ a ^ (p ^ r) - 1 := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    have hb : a ^ (p ^ r) = (p : ℤ) ^ (r + 1) * c + 1 := by linarith
    have hexp_eq : a ^ (p ^ (r + 1)) - 1 =
        ∑ j ∈ Finset.range p,
          ((p : ℤ) ^ (r + 1) * c) ^ (j + 1) * 1 ^ (p - (j + 1)) * (p.choose (j + 1) : ℤ) := by
      rw [pow_succ, pow_mul, hb, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
    rw [hexp_eq]
    apply Finset.dvd_sum
    intro j _
    by_cases hj : j = 0
    · subst hj
      simp only [zero_add, pow_one, one_pow, mul_one, Nat.choose_one_right]
      refine ⟨c, ?_⟩
      rw [pow_succ]
      ring
    · have hj2 : 2 ≤ j + 1 := by omega
      have hexp : r + 2 ≤ (r + 1) * (j + 1) := by nlinarith
      have hdvd : (p : ℤ) ^ (r + 2) ∣ ((p : ℤ) ^ (r + 1)) ^ (j + 1) := by
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) hexp
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _) _

private lemma two_pow_lifting {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (_hk : 1 ≤ k) :
    (p : ℤ) ^ (padicValNat p k + 1) ∣ (2 : ℤ) ^ (k ^ 2 * (p ^ 2 - 1)) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv
    exact hp2 this
  have hflt : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one h2nz]
    simp
  have hp1 : 1 ≤ p := hp.one_le
  have hsub_mul : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
    ring
  have ha : (p : ℤ) ∣ (2 : ℤ) ^ (p ^ 2 - 1) - 1 := by
    rw [hsub_mul, pow_mul]
    exact dvd_trans hflt (sub_one_dvd_pow_sub_one _ _)
  have hlift := pow_prime_pow_sub_one_dvd_int ha (padicValNat p k)
  have hvdvd : p ^ padicValNat p k ∣ k ^ 2 := by
    have h1 : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
    exact dvd_trans h1 (dvd_pow_self k (by decide : 2 ≠ 0))
  obtain ⟨m, hm⟩ := hvdvd
  have hpow_eq : (2 : ℤ) ^ (k ^ 2 * (p ^ 2 - 1)) =
      (((2 : ℤ) ^ (p ^ 2 - 1)) ^ (p ^ padicValNat p k)) ^ m := by
    rw [← pow_mul, ← pow_mul, hm]
    ring_nf
  rw [hpow_eq]
  exact dvd_trans hlift (sub_one_dvd_pow_sub_one _ _)

private lemma geom_sum_inv_lt {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ((p : ℚ) - 1) * ∑ j ∈ Finset.range m, ((1 : ℚ) / (p : ℚ)) ^ (j + 1) =
      1 - ((1 : ℚ) / (p : ℚ)) ^ m := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    field_simp
    ring

private lemma padicValNat_factorial_lt {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 1 ≤ r) :
    padicValNat p r.factorial < r := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let b := Nat.log p r + 1
  have hval : padicValNat p r.factorial = ∑ i ∈ Finset.Ico 1 b, r / p ^ i :=
    padicValNat_factorial (Nat.lt_succ_self _)
  have hq : ((p : ℚ) - 1) * (padicValNat p r.factorial : ℚ) < (r : ℚ) := by
    rw [hval, Nat.cast_sum]
    have hle : ∑ i ∈ Finset.Ico 1 b, ((r / p ^ i : ℕ) : ℚ) ≤
        ∑ i ∈ Finset.Ico 1 b, (r : ℚ) * ((1 : ℚ) / (p : ℚ)) ^ i := by
      apply Finset.sum_le_sum
      intro i _
      have hdiv : ((r / p ^ i : ℕ) : ℚ) ≤ (r : ℚ) / ((p ^ i : ℕ) : ℚ) :=
        Nat.cast_div_le
      simpa [one_div, inv_pow, div_eq_mul_inv] using hdiv
    have hshift : ∑ i ∈ Finset.Ico 1 b, (r : ℚ) * ((1 : ℚ) / (p : ℚ)) ^ i =
        (r : ℚ) * ∑ j ∈ Finset.range (b - 1), ((1 : ℚ) / (p : ℚ)) ^ (j + 1) := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        simp only [Finset.mem_range]
        omega
      · intro i1 hi1 i2 hi2 h12
        simp only [Finset.mem_coe, Finset.mem_Ico] at hi1 hi2
        dsimp only at h12
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        congr 1
        omega
    have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
      linarith
    have hstep1 : ((p : ℚ) - 1) * ∑ i ∈ Finset.Ico 1 b, ((r / p ^ i : ℕ) : ℚ) ≤
        ((p : ℚ) - 1) * ((r : ℚ) * ∑ j ∈ Finset.range (b - 1), ((1 : ℚ) / (p : ℚ)) ^ (j + 1)) := by
      rw [← hshift]
      exact mul_le_mul_of_nonneg_left hle (le_of_lt hpm1)
    have hstep2 : ((p : ℚ) - 1) * ((r : ℚ) * ∑ j ∈ Finset.range (b - 1), ((1 : ℚ) / (p : ℚ)) ^ (j + 1)) =
        (r : ℚ) * (1 - ((1 : ℚ) / (p : ℚ)) ^ (b - 1)) := by
      rw [mul_left_comm, geom_sum_inv_lt hp2]
    have hpos : (0 : ℚ) < ((1 : ℚ) / (p : ℚ)) ^ (b - 1) := by positivity
    have hrpos : (0 : ℚ) < (r : ℚ) := by positivity
    nlinarith
  have hp1 : (1 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
    linarith
  have hlt : (padicValNat p r.factorial : ℚ) < (r : ℚ) := by
    nlinarith
  exact_mod_cast hlt

private lemma padicValNat_two_lt {m : ℕ} (hm : 1 ≤ m) : padicValNat 2 m < m := by
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  have hle : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd (by omega) hdvd
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) hle

/-! ## Section 3: Power series properties of `logSeries` and `expSeries` -/

private lemma constantCoeff_logSeries : constantCoeff logSeries = 0 := by
  simp [logSeries]

private lemma hasSubst_logSeries : HasSubst logSeries :=
  HasSubst.of_constantCoeff_zero' constantCoeff_logSeries

private lemma hasSubst_X_pow {p : ℕ} (hp : 1 ≤ p) : HasSubst ((X : PowerSeries ℚ) ^ p) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [map_pow, constantCoeff_X, zero_pow (by omega)]

private lemma constantCoeff_exp_subst {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    constantCoeff ((PowerSeries.exp ℚ).subst g) = 1 := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst g) = 1
  rw [PowerSeries.constantCoeff_subst hsub]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro d hd
    rw [map_pow]
    have : MvPowerSeries.constantCoeff g = 0 := hg
    rw [this, zero_pow hd, smul_zero]

private lemma constantCoeff_expSeries : constantCoeff expSeries = 1 :=
  constantCoeff_exp_subst constantCoeff_logSeries

private lemma coeff_zero_expSeries : coeff 0 expSeries = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact constantCoeff_expSeries

private lemma ode_unique {Y1 Y2 g : PowerSeries ℚ}
    (h0 : constantCoeff Y1 = constantCoeff Y2)
    (h1 : derivative ℚ Y1 = Y1 * g)
    (h2 : derivative ℚ Y2 = Y2 * g) : Y1 = Y2 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      exact h0
    | succ m =>
      have hc1 : coeff (m + 1) Y1 * ((m : ℚ) + 1) = coeff m (Y1 * g) := by
        rw [← PowerSeries.coeff_derivative, h1]
      have hc2 : coeff (m + 1) Y2 * ((m : ℚ) + 1) = coeff m (Y2 * g) := by
        rw [← PowerSeries.coeff_derivative, h2]
      have hmul : coeff m (Y1 * g) = coeff m (Y2 * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro x hx
        have hlt : x.1 < m + 1 := by
          have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx).symm
          omega
        rw [ih x.1 hlt]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hm1 (hc1.trans (hmul.trans hc2.symm))

private lemma derivative_pow_ps (F : PowerSeries ℚ) (n : ℕ) :
    derivative ℚ (F ^ n) = (n : ℚ) • (F ^ (n - 1) * derivative ℚ F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ, Derivation.leibniz, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, smul_eq_mul]
      rw [add_smul, one_smul]
      have h1 : F * ((k : ℚ) • (F ^ k * derivative ℚ F) + F ^ k * derivative ℚ F) +
          F ^ (k + 1) * derivative ℚ F =
          ((k : ℚ) + 1 + 1) • (F ^ (k + 1) * derivative ℚ F) := by
        rw [mul_add, mul_smul_comm]
        have hmul1 : F * (F ^ k * derivative ℚ F) = F ^ (k + 1) * derivative ℚ F := by
          rw [← mul_assoc, ← pow_succ']
        rw [hmul1]
        rw [add_smul, add_smul, one_smul]
      simpa [add_comm, mul_comm] using h1

private lemma exp_subst_pow_eq_mul {p : ℕ} (hp : 1 ≤ p) :
    expSeries ^ p =
      expSeries.subst ((X : PowerSeries ℚ) ^ p) *
        (PowerSeries.exp ℚ).subst ((p : ℚ) • logSeries - logSeries.subst ((X : PowerSeries ℚ) ^ p)) := by
  set Xp : PowerSeries ℚ := X ^ p
  have hXp : HasSubst Xp := hasSubst_X_pow hp
  have hL : HasSubst logSeries := hasSubst_logSeries
  set Lp : PowerSeries ℚ := logSeries.subst Xp
  have hLp0 : constantCoeff Lp = 0 := by
    change MvPowerSeries.constantCoeff (logSeries.subst Xp) = 0
    rw [PowerSeries.constantCoeff_subst hXp]
    rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    cases d with
    | zero => simp [constantCoeff_logSeries]
    | succ d =>
      rw [map_pow]
      have : MvPowerSeries.constantCoeff Xp = 0 := by
        change constantCoeff ((X : PowerSeries ℚ) ^ p) = 0
        rw [map_pow, constantCoeff_X, zero_pow (by omega)]
      rw [this, zero_pow (Nat.succ_ne_zero d), smul_zero]
  have hLp : HasSubst Lp := HasSubst.of_constantCoeff_zero' hLp0
  set h : PowerSeries ℚ := (p : ℚ) • logSeries - Lp
  have hh0 : constantCoeff h = 0 := by
    simp [h, constantCoeff_logSeries, hLp0]
  have hh : HasSubst h := HasSubst.of_constantCoeff_zero' hh0
  have hFp_eq : expSeries.subst Xp = (PowerSeries.exp ℚ).subst Lp := by
    have hcomp := PowerSeries.subst_comp_subst (R := ℚ) hL hXp
    exact congrFun hcomp (PowerSeries.exp ℚ)
  rw [hFp_eq]
  apply ode_unique (g := (p : ℚ) • derivative ℚ logSeries)
  · rw [map_pow, constantCoeff_expSeries, one_pow, map_mul,
      constantCoeff_exp_subst hLp0, constantCoeff_exp_subst hh0, mul_one]
  · rw [derivative_pow_ps]
    have hdF : derivative ℚ expSeries = expSeries * derivative ℚ logSeries := by
      unfold expSeries
      rw [PowerSeries.derivative_subst hL, PowerSeries.derivative_exp]
    rw [hdF]
    have hpow : expSeries ^ (p - 1) * expSeries = expSeries ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [← mul_assoc, hpow, mul_smul_comm]
  · rw [Derivation.leibniz, PowerSeries.derivative_subst hLp, PowerSeries.derivative_subst hh,
      PowerSeries.derivative_exp]
    have hsum : derivative ℚ Lp + derivative ℚ h = (p : ℚ) • derivative ℚ logSeries := by
      rw [← map_add]
      have : Lp + h = (p : ℚ) • logSeries := by simp [h]
      rw [this]
      exact (derivative ℚ).map_smul (p : ℚ) logSeries
    calc
      (PowerSeries.exp ℚ).subst Lp • ((PowerSeries.exp ℚ).subst h * derivative ℚ h) +
          (PowerSeries.exp ℚ).subst h • ((PowerSeries.exp ℚ).subst Lp * derivative ℚ Lp)
          = (PowerSeries.exp ℚ).subst Lp * (PowerSeries.exp ℚ).subst h *
              (derivative ℚ Lp + derivative ℚ h) := by
            simp only [smul_eq_mul]; ring
      _ = (PowerSeries.exp ℚ).subst Lp * (PowerSeries.exp ℚ).subst h *
            ((p : ℚ) • derivative ℚ logSeries) := by rw [hsum]

private lemma coeff_subst_X_pow (f : PowerSeries ℚ) {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    coeff m (f.subst ((X : PowerSeries ℚ) ^ p)) =
      if p ∣ m then coeff (m / p) f else 0 := by
  have hXp : HasSubst ((X : PowerSeries ℚ) ^ p) := hasSubst_X_pow hp
  rw [PowerSeries.coeff_subst' hXp]
  by_cases hdiv : p ∣ m
  · rw [if_pos hdiv]
    obtain ⟨k, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left k (by omega)]
    rw [finsum_eq_single _ k]
    · rw [← pow_mul, PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one]
    · intro d hd
      rw [← pow_mul, PowerSeries.coeff_X_pow]
      have hne : p * k ≠ p * d := fun h => hd (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
      rw [if_neg hne, smul_zero]
  · rw [if_neg hdiv]
    rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [← pow_mul, PowerSeries.coeff_X_pow]
    have hne : m ≠ p * d := fun h => hdiv ⟨d, h⟩
    rw [if_neg hne, smul_zero]

/-! ## Section 4: Odd prime `p`-integrality (Dwork's criterion) -/

private lemma coeff_h_isPMul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    IsPMul p (coeff m ((p : ℚ) • logSeries - logSeries.subst ((X : PowerSeries ℚ) ^ p))) := by
  rw [map_sub, map_smul, coeff_subst_X_pow _ hp.one_le]
  cases m with
  | zero =>
    simp [logSeries, isPMul_zero p hp]
  | succ m' =>
    have hm0 : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
    by_cases hdiv : p ∣ m' + 1
    · rw [if_pos hdiv]
      obtain ⟨k, hmk⟩ := hdiv
      have hk0 : k ≠ 0 := fun h0 => hm0 (by simp [hmk, h0])
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [hmk, Nat.mul_div_cancel_left k hp.pos]
      have hpk0 : p * k ≠ 0 := by rw [← hmk]; exact hm0
      simp only [logSeries, coeff_mk, if_neg hpk0, if_neg hk0, smul_eq_mul]
      have hlift := two_pow_lifting hp hp2 hk1
      obtain ⟨w, hw⟩ := hlift
      set v := padicValNat p k
      have hv_dvd : p ^ v ∣ k := pow_padicValNat_dvd
      set u := k / p ^ v
      have hku : p ^ v * u = k := Nat.mul_div_cancel' hv_dvd
      have hu_ndvd : ¬ (p ∣ u) := by
        have hfac : k.factorization p = v := Nat.factorization_def k hp
        simpa [u, hfac] using Nat.not_dvd_ordCompl hp hk0
      have h2_ndvd : ¬ (p ∣ 2 ^ ((p * k) ^ 2)) := by
        intro h
        have := hp.dvd_of_dvd_pow h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      unfold IsPMul
      apply isPInt_of_eq_div (z := -w) (d := u * 2 ^ ((p * k) ^ 2))
      · exact hp.not_dvd_mul hu_ndvd h2_ndvd
      · have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hu_ndvd (h0 ▸ dvd_zero p))
        have h2a : (2 : ℚ) ^ ((p * k) ^ 2) ≠ 0 := by positivity
        have h2b : (2 : ℚ) ^ (k ^ 2) ≠ 0 := by positivity
        have hexp : (p * k) ^ 2 = k ^ 2 + k ^ 2 * (p ^ 2 - 1) := by
          have hp1 : 1 ≤ p ^ 2 := by nlinarith [hp.one_le]
          zify [hp1]
          ring
        have hwq : (2 : ℚ) ^ (k ^ 2 * (p ^ 2 - 1)) - 1 = (p : ℚ) ^ (v + 1) * (w : ℚ) := by
          exact_mod_cast hw
        have hkuq : (k : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hku.symm
        have hpow_split : (2 : ℚ) ^ ((p * k) ^ 2) =
            (2 : ℚ) ^ (k ^ 2) * (2 : ℚ) ^ (k ^ 2 * (p ^ 2 - 1)) := by
          rw [hexp, pow_add]
        have hnum : (1 : ℚ) - (2 : ℚ) ^ (k ^ 2 * (p ^ 2 - 1)) =
            -((p : ℚ) ^ (v + 1) * (w : ℚ)) := by linarith
        push_cast
        have hsimp1 : (p : ℚ) * (1 / ((p : ℚ) * (k : ℚ) * (2 : ℚ) ^ ((p * k) ^ 2))) -
            1 / ((k : ℚ) * (2 : ℚ) ^ (k ^ 2)) =
            (1 - (2 : ℚ) ^ (k ^ 2 * (p ^ 2 - 1))) / ((k : ℚ) * (2 : ℚ) ^ ((p * k) ^ 2)) := by
          rw [hpow_split]
          field_simp
        rw [hsimp1, hnum, hkuq, pow_succ]
        field_simp
    · rw [if_neg hdiv, sub_zero]
      simp only [logSeries, coeff_mk, if_neg hm0, smul_eq_mul]
      have h2_ndvd : ¬ (p ∣ 2 ^ ((m' + 1) ^ 2)) := by
        intro h
        have := hp.dvd_of_dvd_pow h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      unfold IsPMul
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [mul_div_cancel_left₀ _ hpq]
      apply isPInt_of_eq_div (z := 1) (d := (m' + 1) * 2 ^ ((m' + 1) ^ 2))
      · exact hp.not_dvd_mul hdiv h2_ndvd
      · push_cast; rfl

private lemma coeff_pow_div_pow_isPInt {p : ℕ} (hp : p.Prime) {h : PowerSeries ℚ}
    (hh : ∀ m, IsPMul p (coeff m h)) (r : ℕ) :
    ∀ n, IsPInt p (coeff n (h ^ r) / (p : ℚ) ^ r) := by
  induction r with
  | zero =>
    intro n
    simp only [pow_zero, div_one]
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact isPInt_one p hp
    · exact isPInt_zero p hp
  | succ r ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_div]
    apply isPInt_sum hp
    intro x _
    have hsplit : coeff x.1 (h ^ r) * coeff x.2 h / (p : ℚ) ^ (r + 1) =
        (coeff x.1 (h ^ r) / (p : ℚ) ^ r) * (coeff x.2 h / (p : ℚ)) := by
      rw [pow_succ]; ring
    rw [hsplit]
    exact isPInt_mul hp (ih x.1) (hh x.2)

private lemma coeff_pow_zero_of_lt {h : PowerSeries ℚ} (hh0 : constantCoeff h = 0)
    (r n : ℕ) (hlt : n < r) : coeff n (h ^ r) = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hh0, mul_zero]
    · have : x.1 < r := by omega
      rw [ih x.1 this, zero_mul]

private lemma coeff_exp_subst_isPMul {p : ℕ} (hp : p.Prime) {h : PowerSeries ℚ}
    (hh0 : constantCoeff h = 0) (hh : ∀ m, IsPMul p (coeff m h)) {j : ℕ} (hj : 1 ≤ j) :
    IsPMul p (coeff j ((PowerSeries.exp ℚ).subst h)) := by
  have hsub : HasSubst h := HasSubst.of_constantCoeff_zero' hh0
  rw [PowerSeries.coeff_subst' hsub]
  have hfin : ∑ᶠ (r : ℕ), coeff r (PowerSeries.exp ℚ) • coeff j (h ^ r) =
      ∑ r ∈ Finset.range (j + 1), coeff r (PowerSeries.exp ℚ) * coeff j (h ^ r) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1))]
    · apply Finset.sum_congr rfl; intro r _; simp
    · intro r hr
      simp only [Function.mem_support, ne_eq] at hr
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hlt : j < r := by omega
      have := coeff_pow_zero_of_lt hh0 r j hlt
      rw [this, smul_zero] at hr
      exact hr rfl
  rw [hfin]
  apply isPMul_sum hp
  intro r _
  cases r with
  | zero =>
    have h1 : coeff j (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one, if_neg (by omega)]
    simp [h1, isPMul_zero p hp]
  | succ r' =>
    set r := r' + 1
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le r')
    rw [PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hv_lt : padicValNat p r.factorial < r := padicValNat_factorial_lt hp hr1
    set v := padicValNat p r.factorial
    set u := r.factorial / p ^ v
    have hrf : p ^ v * u = r.factorial := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hu_ndvd : ¬ (p ∣ u) := by
      have hfac : r.factorial.factorization p = v := Nat.factorization_def r.factorial hp
      simpa [u, hfac] using Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero r)
    unfold IsPMul
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hrfq : (r.factorial : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hrf.symm
    have hpow_r : (p : ℚ) ^ r = (p : ℚ) ^ (r - 1 - v) * (p : ℚ) ^ v * (p : ℚ) := by
      have : r = (r - 1 - v) + v + 1 := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    have heq : 1 / (r.factorial : ℚ) * coeff j (h ^ r) / (p : ℚ) =
        ((coeff j (h ^ r) / (p : ℚ) ^ r) * (p : ℚ) ^ (r - 1 - v)) / (u : ℚ) := by
      rw [hrfq, hpow_r]
      have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hu_ndvd (h0 ▸ dvd_zero p))
      field_simp
    rw [heq]
    apply isPInt_div_nat hp _ hu_ndvd
    exact isPInt_mul hp (coeff_pow_div_pow_isPInt hp hh r j)
      (isPInt_pow hp (isPInt_natCast p hp p) _)

private lemma coeff_mul_isPInt {p : ℕ} (hp : p.Prime) {A B : PowerSeries ℚ}
    (hA : ∀ n, IsPInt p (coeff n A)) (hB : ∀ n, IsPInt p (coeff n B)) (n : ℕ) :
    IsPInt p (coeff n (A * B)) := by
  rw [PowerSeries.coeff_mul]
  exact isPInt_sum hp _ _ fun x _ => isPInt_mul hp (hA x.1) (hB x.2)

private lemma coeff_pow_isPInt {p : ℕ} (hp : p.Prime) {A : PowerSeries ℚ}
    (hA : ∀ n, IsPInt p (coeff n A)) (k : ℕ) : ∀ n, IsPInt p (coeff n (A ^ k)) := by
  induction k with
  | zero =>
    intro n; rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact isPInt_one p hp
    · exact isPInt_zero p hp
  | succ k ih =>
    intro n; rw [pow_succ]; exact coeff_mul_isPInt hp ih hA n

private lemma coeff_add_pow_sub_isPMul {p : ℕ} (hp : p.Prime) {A B : PowerSeries ℚ}
    (hA : ∀ n, IsPInt p (coeff n A)) (hB : ∀ n, IsPInt p (coeff n B)) (n : ℕ) :
    IsPMul p (coeff n ((A + B) ^ p - (A ^ p + B ^ p))) := by
  have hexpand : (A + B) ^ p - (A ^ p + B ^ p) =
      ∑ j ∈ Finset.Ico 1 p, A ^ j * B ^ (p - j) * ((p.choose j : ℕ) : PowerSeries ℚ) := by
    rw [add_pow]
    have hp1 : 1 ≤ p := hp.one_le
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp1]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self]
    ring
  rw [hexpand, map_sum]
  apply isPMul_sum hp
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjp : j < p := (Finset.mem_Ico.mp hj).2
  have hdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjp
  obtain ⟨c, hc⟩ := hdvd
  have hcoeff : coeff n (A ^ j * B ^ (p - j) * ((p.choose j : ℕ) : PowerSeries ℚ)) =
      (p : ℚ) * (coeff n (A ^ j * B ^ (p - j)) * (c : ℚ)) := by
    have hnat : ((p.choose j : ℕ) : PowerSeries ℚ) = C ((p.choose j : ℕ) : ℚ) := by simp
    rw [hnat, PowerSeries.coeff_mul_C]
    have hcq : (p.choose j : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
    rw [hcq]; ring
  rw [hcoeff]
  apply isPMul_of_mul_left hp
  exact isPInt_mul hp (coeff_mul_isPInt hp (coeff_pow_isPInt hp hA j)
    (coeff_pow_isPInt hp hB (p - j)) n) (isPInt_natCast p hp c)

private lemma coeff_trunc_pow_sub_isPMul {p : ℕ} (hp : p.Prime) (a : ℕ → ℚ) :
    ∀ m : ℕ, (∀ k < m, IsPInt p (a k)) → ∀ n : ℕ,
      IsPMul p (coeff n
        ((∑ k ∈ Finset.range m, C (a k) * (X : PowerSeries ℚ) ^ k) ^ p -
          ∑ k ∈ Finset.range m, C (a k) * (X : PowerSeries ℚ) ^ (p * k))) := by
  intro m
  induction m with
  | zero =>
    intro _ n
    simp [zero_pow hp.ne_zero, isPMul_zero p hp]
  | succ m ih =>
    intro ha n
    set S := ∑ k ∈ Finset.range m, C (a k) * (X : PowerSeries ℚ) ^ k
    set T := C (a m) * (X : PowerSeries ℚ) ^ m
    set Sp := ∑ k ∈ Finset.range m, C (a k) * (X : PowerSeries ℚ) ^ (p * k)
    set Tp := C (a m) * (X : PowerSeries ℚ) ^ (p * m)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hS_int : ∀ r, IsPInt p (coeff r S) := by
      intro r
      rw [map_sum]
      apply isPInt_sum hp
      intro k hk
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · simpa using ha k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
      · simpa using isPInt_zero p hp
    have hT_int : ∀ r, IsPInt p (coeff r T) := by
      intro r
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · simpa using ha m (Nat.lt_succ_self m)
      · simpa using isPInt_zero p hp
    have h1 := coeff_add_pow_sub_isPMul hp hS_int hT_int n
    have h2 := ih (fun k hk => ha k (Nat.lt_succ_of_lt hk)) n
    have h3 : IsPMul p (coeff n (T ^ p - Tp)) := by
      have hTp : T ^ p = C (a m ^ p) * (X : PowerSeries ℚ) ^ (p * m) := by
        simp only [T, mul_pow, ← map_pow, ← pow_mul, mul_comm m p]
      rw [hTp, ← sub_mul, ← map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · simpa using isPMul_pow_sub_self hp (ha m (Nat.lt_succ_self m))
      · simpa using isPMul_zero p hp
    have hident : coeff n ((S + T) ^ p - (Sp + Tp)) =
        coeff n ((S + T) ^ p - (S ^ p + T ^ p)) + coeff n (S ^ p - Sp) + coeff n (T ^ p - Tp) := by
      have : (S + T) ^ p - (Sp + Tp) =
          ((S + T) ^ p - (S ^ p + T ^ p)) + (S ^ p - Sp) + (T ^ p - Tp) := by ring
      rw [this, map_add, map_add]
    rw [hident]
    exact isPMul_add hp (isPMul_add hp h1 h2) h3

private lemma coeff_vanish_mul_right {A B : PowerSeries ℚ} {d : ℕ}
    (hB : ∀ m < d, coeff m B = 0) : ∀ m < d, coeff m (A * B) = 0 := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx2 : x.2 < d := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega
  rw [hB x.2 hx2, mul_zero]

private lemma coeff_vanish_pow {T : PowerSeries ℚ} {d : ℕ}
    (hT : ∀ m < d, coeff m T = 0) (j : ℕ) : ∀ m < j * d, coeff m (T ^ j) = 0 := by
  induction j with
  | zero => intro m hm; omega
  | succ j ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 < d
    · rw [hT x.2 hx2, mul_zero]
    · have hx1 : x.1 < j * d := by nlinarith
      rw [ih x.1 hx1, zero_mul]

private lemma coeff_F_pow_eq_trunc {F : PowerSeries ℚ} (hF0 : coeff 0 F = 1)
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    coeff n (F ^ p) =
      coeff n ((∑ k ∈ Finset.range n, C (coeff k F) * (X : PowerSeries ℚ) ^ k) ^ p) +
        (p : ℚ) * coeff n F := by
  set S := ∑ k ∈ Finset.range n, C (coeff k F) * (X : PowerSeries ℚ) ^ k
  set T := F - S
  have hFS : F = T + S := by simp [T]
  have hS_coeff : ∀ m < n, coeff m S = coeff m F := by
    intro m hm
    rw [map_sum, Finset.sum_eq_single m]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro k _ hkm
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hkm), mul_zero]
    · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
  have hS_zero : coeff n S = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : n ≠ k := by have := Finset.mem_range.mp hk; omega
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hkn, mul_zero]
  have hT_lt : ∀ m < n, coeff m T = 0 := by
    intro m hm
    rw [map_sub, hS_coeff m hm, sub_self]
  have hT_n : coeff n T = coeff n F := by
    rw [map_sub, hS_zero, sub_zero]
  have hS0 : coeff 0 S = 1 := by rw [hS_coeff 0 (by omega), hF0]
  rw [hFS, add_pow, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_comm]
  congr 1
  cases p with
  | zero => omega
  | succ p' =>
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one, Nat.add_sub_cancel_right, Nat.choose_one_right]
    have hrest : ∑ x ∈ Finset.range p',
        coeff n (T ^ (x + 1 + 1) * S ^ (p' + 1 - (x + 1 + 1)) *
          (((p' + 1).choose (x + 1 + 1) : ℕ) : PowerSeries ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [show (((p' + 1).choose (x + 1 + 1) : ℕ) : PowerSeries ℚ) =
          C (((p' + 1).choose (x + 1 + 1) : ℕ) : ℚ) by simp]
      rw [PowerSeries.coeff_mul_C, mul_comm (T ^ (x + 1 + 1))]
      have hzero : coeff n (S ^ (p' + 1 - (x + 1 + 1)) * T ^ (x + 1 + 1)) = 0 := by
        apply coeff_vanish_mul_right (d := (x + 1 + 1) * n)
        · exact coeff_vanish_pow hT_lt (x + 1 + 1)
        · nlinarith
      rw [hzero, zero_mul]
    rw [hrest, zero_add]
    rw [show ((p' + 1 : ℕ) : PowerSeries ℚ) = C ((p' + 1 : ℕ) : ℚ) by simp]
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (n, 0)]
    · have hSp0 : coeff 0 (S ^ p') = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
          hS0, one_pow]
      rw [hT_n, hSp0, mul_one, mul_comm, ← hFS]
    · intro x hx hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1 : x.1 < n := by
        by_contra hge
        have h1 : x.1 = n := by omega
        have h2 : x.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [hT_lt x.1 hx1, zero_mul]
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hmem

private lemma expSeries_isPInt_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ n : ℕ, IsPInt p (coeff n expSeries) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_expSeries]
      exact isPInt_one p hp
    | succ m =>
      set n := m + 1
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
      set Xp : PowerSeries ℚ := X ^ p
      set h : PowerSeries ℚ := (p : ℚ) • logSeries - logSeries.subst Xp
      set H : PowerSeries ℚ := (PowerSeries.exp ℚ).subst h
      set Fp : PowerSeries ℚ := expSeries.subst Xp
      have hh0 : constantCoeff h = 0 := by
        have hLp0 : constantCoeff (logSeries.subst Xp) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_subst_X_pow _ hp.one_le,
            if_pos (dvd_zero p)]
          simp [logSeries]
        simp [h, constantCoeff_logSeries, hLp0]
      have hH0 : coeff 0 H = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact constantCoeff_exp_subst hh0
      have hH_mul : ∀ j, 1 ≤ j → IsPMul p (coeff j H) := fun j hj =>
        coeff_exp_subst_isPMul hp hh0 (coeff_h_isPMul hp hp2) hj
      have hFp_eq : expSeries ^ p = Fp * H := exp_subst_pow_eq_mul hp.one_le
      have hlhs := coeff_F_pow_eq_trunc coeff_zero_expSeries hp.one_le hn1
      set S := ∑ k ∈ Finset.range n, C (coeff k expSeries) * (X : PowerSeries ℚ) ^ k
      set Sp := ∑ k ∈ Finset.range n, C (coeff k expSeries) * (X : PowerSeries ℚ) ^ (p * k)
      have hSp_eq : coeff n Sp = coeff n Fp := by
        rw [coeff_subst_X_pow _ hp.one_le, map_sum]
        by_cases hdiv : p ∣ n
        · rw [if_pos hdiv]
          obtain ⟨k, hk⟩ := hdiv
          have hklt : k < n := by
            have hp2' : 2 ≤ p := hp.two_le
            nlinarith
          rw [hk, Nat.mul_div_cancel_left k hp.pos]
          rw [Finset.sum_eq_single k]
          · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
          · intro j _ hjk
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
            have hne : p * k ≠ p * j := fun e => hjk (Nat.eq_of_mul_eq_mul_left hp.pos e).symm
            rw [if_neg hne, mul_zero]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [if_neg hdiv]
          apply Finset.sum_eq_zero
          intro k _
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          have hne : n ≠ p * k := fun e => hdiv ⟨k, e⟩
          rw [if_neg hne, mul_zero]
      have hS_mod : IsPMul p (coeff n (S ^ p) - coeff n Fp) := by
        rw [← hSp_eq, ← map_sub]
        exact coeff_trunc_pow_sub_isPMul hp (fun k => coeff k expSeries) n ih n
      have hRHS_mod : IsPMul p (coeff n (Fp * H) - coeff n Fp) := by
        rw [PowerSeries.coeff_mul]
        have hmem : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)
        have hsplit := (Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal n)
          (fun x => coeff x.1 Fp * coeff x.2 H) hmem).symm
        rw [hsplit, hH0, mul_one, add_sub_cancel_left]
        apply isPMul_sum hp
        intro x hx
        have hne : x ≠ (n, 0) := (Finset.mem_erase.mp hx).1
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx2 : 1 ≤ x.2 := by
          by_contra h0
          have hx20 : x.2 = 0 := by omega
          have hx1n : x.1 = n := by omega
          exact hne (Prod.ext hx1n hx20)
        have hx1 : x.1 < n := by omega
        have hFp_int : IsPInt p (coeff x.1 Fp) := by
          rw [coeff_subst_X_pow _ hp.one_le]
          split_ifs
          · exact ih (x.1 / p) (lt_of_le_of_lt (Nat.div_le_self x.1 p) hx1)
          · exact isPInt_zero p hp
        exact isPMul_mul_left hp hFp_int (hH_mul x.2 hx2)
      have hpan : (p : ℚ) * coeff n expSeries =
          (coeff n (Fp * H) - coeff n Fp) - (coeff n (S ^ p) - coeff n Fp) := by
        have hfeq : coeff n (expSeries ^ p) = coeff n (Fp * H) := by rw [hFp_eq]
        linarith
      apply isPInt_of_isPMul_mul hp
      rw [hpan]
      exact isPMul_sub hp hRHS_mod hS_mod

/-! ## Section 5: Exact 2-adic valuation via differential recurrence -/

private lemma expSeries_recurrence (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * coeff n expSeries =
      ∑ k ∈ Finset.Icc 1 n, coeff (n - k) expSeries / (2 : ℚ) ^ (k ^ 2) := by
  have hd : derivative ℚ expSeries = expSeries * derivative ℚ logSeries := by
    unfold expSeries
    rw [PowerSeries.derivative_subst hasSubst_logSeries, PowerSeries.derivative_exp]
  have hc := congrArg (coeff (n - 1)) hd
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hc
  have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    have : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast this
  rw [Nat.sub_add_cancel hn, hcast, mul_comm] at hc
  rw [hc]
  have hbij : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n - 1),
        coeff x.1 expSeries * coeff x.2 (derivative ℚ logSeries) =
      ∑ k ∈ Finset.Icc 1 n, coeff (n - k) expSeries / (2 : ℚ) ^ (k ^ 2) := by
    refine Finset.sum_nbij (fun x => x.2 + 1) ?_ ?_ ?_ ?_
    · intro x hx
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      simp only [Finset.mem_Icc]
      omega
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
      dsimp only at hxy
      exact Prod.ext (by omega) (by omega)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨(n - k, k - 1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), by dsimp only; omega⟩
    · intro x hx
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1 : x.1 = n - (x.2 + 1) := by omega
      rw [hx1, PowerSeries.coeff_derivative]
      simp only [logSeries, coeff_mk, Nat.succ_ne_zero, if_false]
      have hx2p : ((x.2 : ℚ) + 1) ≠ 0 := by positivity
      have hcast2 : ((x.2 + 1 : ℕ) : ℚ) = (x.2 : ℚ) + 1 := by push_cast; ring
      rw [hcast2]
      field_simp
  exact hbij

private lemma two_adic_unit_scaled :
    ∀ n : ℕ, IsPInt 2 ((2 : ℚ) ^ (n ^ 2 + padicValNat 2 n) * coeff n expSeries) ∧
      ¬ IsPMul 2 ((2 : ℚ) ^ (n ^ 2 + padicValNat 2 n) * coeff n expSeries) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, padicValNat_zero_right,
        add_zero, pow_zero, coeff_zero_expSeries, mul_one]
      exact ⟨isPInt_one 2 Nat.prime_two, not_isPMul_one Nat.prime_two⟩
    | succ m =>
      set n := m + 1
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
      have hn0 : n ≠ 0 := Nat.succ_ne_zero m
      set y : ℕ → ℚ := fun k => (2 : ℚ) ^ (k ^ 2 + padicValNat 2 k) * coeff k expSeries
      set v := padicValNat 2 n
      set u := n / 2 ^ v
      have hnu : 2 ^ v * u = n := Nat.mul_div_cancel' pow_padicValNat_dvd
      have hu_odd : ¬ (2 ∣ u) := by
        have hfac : n.factorization 2 = v := Nat.factorization_def n Nat.prime_two
        simpa [u, hfac] using Nat.not_dvd_ordCompl Nat.prime_two hn0
      have hrec := expSeries_recurrence n hn1
      have hsplit : ∑ k ∈ Finset.Icc 1 n, coeff (n - k) expSeries / (2 : ℚ) ^ (k ^ 2) =
          1 / (2 : ℚ) ^ (n ^ 2) +
            ∑ k ∈ Finset.Ico 1 n, coeff (n - k) expSeries / (2 : ℚ) ^ (k ^ 2) := by
        have hico : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hico, Finset.sum_insert (by simp), Nat.sub_self, coeff_zero_expSeries]
      have hmul : (u : ℚ) * y n = 1 +
          ∑ k ∈ Finset.Ico 1 n,
            (2 : ℚ) ^ (n ^ 2) * (coeff (n - k) expSeries / (2 : ℚ) ^ (k ^ 2)) := by
        have hnuq : (n : ℚ) = (2 : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hnu.symm
        have h1 : (u : ℚ) * y n = (2 : ℚ) ^ (n ^ 2) * ((n : ℚ) * coeff n expSeries) := by
          simp only [y, hnuq, pow_add]
          ring
        rw [h1, hrec, hsplit, mul_add, Finset.mul_sum]
        have h2nz : (2 : ℚ) ^ (n ^ 2) ≠ 0 := by positivity
        field_simp
      set S := ∑ k ∈ Finset.Ico 1 n,
        (2 : ℚ) ^ (n ^ 2) * (coeff (n - k) expSeries / (2 : ℚ) ^ (k ^ 2))
      have hS_even : IsPMul 2 S := by
        apply isPMul_sum Nat.prime_two
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkn : k < n := (Finset.mem_Ico.mp hk).2
        set r := n - k
        have hr1 : 1 ≤ r := by omega
        have hrn : r < n := by omega
        have hv_lt : padicValNat 2 r < r := padicValNat_two_lt hr1
        have hE : r ^ 2 + padicValNat 2 r + k ^ 2 + 1 ≤ n ^ 2 := by
          have hnr : n = r + k := by omega
          rw [hnr]
          nlinarith
        set E := n ^ 2 - (r ^ 2 + padicValNat 2 r + k ^ 2)
        have hE1 : 1 ≤ E := by omega
        have hterm : (2 : ℚ) ^ (n ^ 2) * (coeff r expSeries / (2 : ℚ) ^ (k ^ 2)) =
            (2 : ℚ) * ((2 : ℚ) ^ (E - 1) * y r) := by
          simp only [y]
          have hpow : (2 : ℚ) ^ (n ^ 2) =
              (2 : ℚ) * (2 : ℚ) ^ (E - 1) * (2 : ℚ) ^ (r ^ 2 + padicValNat 2 r) *
                (2 : ℚ) ^ (k ^ 2) := by
            have : n ^ 2 = 1 + (E - 1) + (r ^ 2 + padicValNat 2 r) + k ^ 2 := by omega
            conv_lhs => rw [this, pow_add, pow_add, pow_add, pow_one]
          rw [hpow]
          have h2k : (2 : ℚ) ^ (k ^ 2) ≠ 0 := by positivity
          field_simp
        rw [hterm]
        apply isPMul_of_mul_left Nat.prime_two
        exact isPInt_mul Nat.prime_two
          (isPInt_pow Nat.prime_two (isPInt_natCast 2 Nat.prime_two 2) _) (ih r hrn).1
      have huy_int : IsPInt 2 ((u : ℚ) * y n) := by
        rw [hmul]
        exact isPInt_add Nat.prime_two (isPInt_one 2 Nat.prime_two)
          (isPMul_to_isPInt Nat.prime_two hS_even)
      have huy_nodd : ¬ IsPMul 2 ((u : ℚ) * y n) := by
        intro hmul2
        rw [hmul] at hmul2
        have h1mul : IsPMul 2 1 := by
          have := isPMul_sub Nat.prime_two hmul2 hS_even
          simpa using this
        exact not_isPMul_one Nat.prime_two h1mul
      constructor
      · change IsPInt 2 (y n)
        have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hu_odd (h0 ▸ dvd_zero 2))
        have hy_eq : y n = ((u : ℚ) * y n) / (u : ℚ) := by field_simp
        rw [hy_eq]
        exact isPInt_div_nat Nat.prime_two huy_int hu_odd
      · intro hy_mul
        exact huy_nodd (isPMul_mul_left Nat.prime_two (isPInt_natCast 2 Nat.prime_two u) hy_mul)

/-! ## Section 6: Combining both parts to determine `(coeff n expSeries).den` -/

private lemma eq_pow_two_of_no_odd_prime {d : ℕ} (hd : d ≠ 0)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ d)) : ∃ e : ℕ, d = 2 ^ e := by
  refine ⟨padicValNat 2 d, ?_⟩
  set e := padicValNat 2 d
  set u := d / 2 ^ e
  have hdu : 2 ^ e * u = d := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hu_odd : ¬ (2 ∣ u) := by
    have hfac : d.factorization 2 = e := Nat.factorization_def d Nat.prime_two
    simpa [u, hfac] using Nat.not_dvd_ordCompl Nat.prime_two hd
  have hu1 : u = 1 := by
    by_contra hne
    have hp := Nat.exists_prime_and_dvd hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := hp
    by_cases hp2 : p = 2
    · exact hu_odd (hp2 ▸ hp_dvd)
    · exact hodd p hp_prime hp2 (dvd_trans hp_dvd ⟨2 ^ e, by linarith⟩)
  rw [← hdu, hu1, mul_one]

end OMA.P_oeis_a174490

open PowerSeries OMA.S_oeis_a174490 OMA.P_oeis_a174490

theorem OMA.solution : type_of% @OMA.S_oeis_a174490.main := by
  intro n _hn
  set q := coeff n expSeries
  set K := n ^ 2 + padicValNat 2 n
  have hpow : ∃ e : ℕ, q.den = 2 ^ e :=
    eq_pow_two_of_no_odd_prime q.den_nz fun p hp hp2 => expSeries_isPInt_odd hp hp2 n
  obtain ⟨e, he⟩ := hpow
  have ⟨hint, hnmul⟩ := two_adic_unit_scaled n
  change IsPInt 2 ((2 : ℚ) ^ K * q) at hint
  change ¬ IsPMul 2 ((2 : ℚ) ^ K * q) at hnmul
  have heq : e = K := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hnmul
      unfold IsPMul
      apply isPInt_of_eq_div (z := q.num * (2 : ℤ) ^ (K - e - 1)) (d := 1)
      · exact Nat.prime_two.not_dvd_one
      · conv_lhs => rw [← Rat.num_div_den q, he]
        have hK : K = (K - e - 1) + e + 1 := by omega
        conv_lhs => rw [hK, pow_add, pow_add, pow_one]
        push_cast
        have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
        field_simp
    · apply hint
      set r := e - K
      have hr1 : 1 ≤ r := by omega
      have hq_odd : ¬ (2 ∣ q.num.natAbs) := by
        intro h2n
        have h2d : 2 ∣ q.den := by
          rw [he]
          exact dvd_pow_self 2 (by omega)
        have hgcd := Nat.dvd_gcd h2n h2d
        rw [q.reduced] at hgcd
        exact Nat.prime_two.not_dvd_one hgcd
      have hprod : (2 : ℚ) ^ K * q = (q.num : ℚ) / ((2 ^ r : ℕ) : ℚ) := by
        have heK : e = K + r := by omega
        have hden_eq : (q.den : ℚ) = (2 : ℚ) ^ K * (2 : ℚ) ^ r := by
          rw [he, heK, pow_add]; push_cast; rfl
        conv_lhs => rw [← Rat.num_div_den q, hden_eq]
        push_cast
        have h2K : (2 : ℚ) ^ K ≠ 0 := by positivity
        field_simp
      set z := (2 : ℚ) ^ K * q
      have hz_eq : (z.num : ℚ) / (z.den : ℚ) = (q.num : ℚ) / ((2 ^ r : ℕ) : ℚ) := by
        rw [Rat.num_div_den]; exact hprod
      have hzd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
      have h2r : ((2 ^ r : ℕ) : ℚ) ≠ 0 := by positivity
      have hcross : z.num * (2 ^ r : ℤ) = q.num * (z.den : ℤ) := by
        have := (div_eq_div_iff hzd h2r).mp hz_eq
        exact_mod_cast this
      have h2dvd : (2 : ℤ) ∣ q.num * (z.den : ℤ) := by
        have h2r_dvd : (2 : ℤ) ∣ (2 : ℤ) ^ r := dvd_pow_self 2 (by omega)
        exact dvd_trans h2r_dvd ⟨z.num, by linarith⟩
      have h2nat : 2 ∣ q.num.natAbs * z.den := by
        have := Int.natCast_dvd.mp h2dvd
        simpa [Int.natAbs_mul] using this
      exact (Nat.prime_two.dvd_mul.mp h2nat).resolve_left hq_odd
  show q.den = 2 ^ (n ^ 2) * A006519 n
  unfold A006519
  rw [he, heq, pow_add]
