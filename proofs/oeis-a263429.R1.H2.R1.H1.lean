import OMAReductions.R_oeis_a263429_R1_H2_R1

/-!
# Proof of `oeis-a263429.R1.H2.R1.H1`

Following the pairing strategy outlined in desk note #1274568 by `@joce`:
1. By Vandermonde's identity, `2 * C(2p - 1, p - 1) = 2 + p^2 * s`, where
   `s = ∑_{k=1}^{p-1} (C(p, k) / p)^2`.
2. Modulo `p`, `C(p, k) / p ≡ (-1)^(k-1) * k⁻¹`, so `s ≡ ∑ k⁻² ≡ 0 (mod p)` (for `p ≥ 5`),
   hence `4 * C(2p - 1, p - 1)^2 ≡ 4 + 4 * p^2 * s (mod p^5)`.
3. On the other hand, in `ZMod (p^5)`, `C(2p - 1, p - 1) = ∏_{k=1}^{p-1} (1 + p * k⁻¹)`.
   Squaring and reindexing one copy by `k ↦ p - k` pairs each factor into
   `(1 + p * k⁻¹) * (1 + p * (p - k)⁻¹) = 1 + p^2 * t_k` with `t_k = 2 * k⁻¹ * (p - k)⁻¹`.
4. Expanding modulo `p^5` by induction on finite products leaves only linear and quadratic
   terms in `p^2`: the `p^4` term vanishes modulo `p^5` because `∑ k⁻² ≡ ∑ k⁻⁴ ≡ 0 (mod p)`
   for `p ≥ 7`, and the `p^2` term simplifies via `(p - k)⁻¹ ≡ -k⁻¹ - p k⁻² - p^2 k⁻³ (mod p^3)`
   and `2 * p^3 * ∑ k⁻³ ≡ -3 * p^4 * ∑ k⁻⁴ ≡ 0 (mod p^5)` to `-2 * p^2 * ∑ k⁻²`.
5. Comparing the two expressions for `4 * C(2p - 1, p - 1)^2` modulo `p^5` and cancelling
   `4 * p^2` yields `s ≡ -2 * ∑ k⁻² (mod p^3)`.
-/

namespace OMA.Proof_oeis_a263429_R1_H2_R1_H1

open Finset

private lemma vandermonde_normalized {p : ℕ} (hp : p.Prime) :
    2 * (2 * p - 1).choose (p - 1) =
      2 + p ^ 2 * ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2 := by
  have hsplit : (2 * p).choose p =
      (∑ k ∈ Ico 1 p, p ^ 2 * (p.choose k / p) ^ 2) + 2 := by
    rw [← Nat.sum_range_choose_sq, sum_range_succ, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot hp.pos]
    rw [sum_congr rfl fun k hk => (show p.choose k ^ 2 = p ^ 2 * (p.choose k / p) ^ 2 by
      rw [← mul_pow, Nat.mul_div_cancel' (hp.dvd_choose_self
        (Nat.ne_of_gt (mem_Ico.mp hk).1) (mem_Ico.mp hk).2)])]
    simp
    ring
  rw [← mul_sum] at hsplit
  have hcentral : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
      Nat.choose_succ_succ', Nat.choose_symm_half, Nat.add_sub_cancel]
    exact (two_mul _).symm
  rw [← hcentral, hsplit, add_comm]

private lemma sum_inv_pow_zmod_p {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hr2 : r < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ r = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hgr_ne : (g : ZMod p) ^ r ≠ 1 := by
    intro h1
    have hgu : g ^ r = 1 := Units.ext (by simpa using h1)
    have hdvd : orderOf g ∣ r := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsum_units : ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r = 0 := by
    have hmul : (g : ZMod p) ^ r * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r := by
      rw [Finset.mul_sum]
      calc ∑ u : (ZMod p)ˣ, (g : ZMod p) ^ r * (u : ZMod p) ^ r
          = ∑ u : (ZMod p)ˣ, ((g * u : (ZMod p)ˣ) : ZMod p) ^ r := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Units.val_mul, mul_pow]
        _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r :=
              Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
    have hsub : ((g : ZMod p) ^ r - 1) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgr_ne)
  have hinv_units : ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ r = 0 := by
    calc ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ r
        = ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ r := by
            refine Finset.sum_congr rfl fun u _ => by rw [Units.val_inv_eq_inv_val]
      _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r :=
            Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ fun _ => rfl
      _ = 0 := hsum_units
  have hbi : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ r = ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ r := by
    refine Finset.sum_bij (fun k hk => Units.mk0 (k : ZMod p) (by
      intro h0
      have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have h1 := (mem_Ico.mp hk).1
      have h2 := (mem_Ico.mp hk).2
      have := Nat.le_of_dvd (by omega) hd
      omega)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have hcast : (a : ZMod p) = (b : ZMod p) := congrArg Units.val hab
      have hmod : a % p = b % p := (ZMod.natCast_eq_natCast_iff' a b p).mp hcast
      rw [Nat.mod_eq_of_lt (mem_Ico.mp ha).2, Nat.mod_eq_of_lt (mem_Ico.mp hb).2] at hmod
      exact hmod
    · intro u _
      refine ⟨u.val.val, mem_Ico.mpr ⟨?_, u.val.val_lt⟩, ?_⟩
      · have hne : u.val ≠ 0 := u.ne_zero
        by_contra h0
        have hv0 : u.val.val = 0 := by omega
        apply hne
        exact (ZMod.val_eq_zero u.val).mp hv0
      · ext
        simp
    · intro k hk
      simp
  rw [hbi, hinv_units]

private lemma choose_pred_zmod_p {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkp
    have hnat : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      have hstep := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hcast : ((k + 1 : ℕ) : ZMod p) * (((p - 1).choose (k + 1) : ℕ) : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * (((p - 1).choose k : ℕ) : ZMod p) := by
      have hc := congrArg (Nat.cast (R := ZMod p)) hnat
      simpa [Nat.cast_mul] using hc
    have hpk : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have hsum : (p - 1 - k) + (k + 1) = p := by omega
      have h0 : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    have hkne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      have := Nat.le_of_dvd (Nat.succ_pos k) hd
      omega
    rw [hpk, ih (by omega)] at hcast
    have hmul : ((k + 1 : ℕ) : ZMod p) *
        ((((p - 1).choose (k + 1) : ℕ) : ZMod p) - (-1 : ZMod p) ^ (k + 1)) = 0 := by
      rw [mul_sub, hcast, pow_succ]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hkne)

private lemma nat_dvd_s {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    p ∣ ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sum]
  have hterm : ∀ k ∈ Ico 1 p, (((p.choose k / p) ^ 2 : ℕ) : ZMod p) = ((k : ZMod p)⁻¹) ^ 2 := by
    intro k hk
    have hk1 := (mem_Ico.mp hk).1
    have hkp := (mem_Ico.mp hk).2
    have hmul : k * (p.choose k / p) = (p - 1).choose (k - 1) := by
      have h1 : k * p.choose k = p * (p - 1).choose (k - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have h := Nat.add_one_mul_choose_eq p' k'
        simp only [Nat.add_sub_cancel]
        linarith
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
      have h2 : p * (k * (p.choose k / p)) = p * (p - 1).choose (k - 1) := by
        calc p * (k * (p.choose k / p)) = k * (p * (p.choose k / p)) := by ring
          _ = k * p.choose k := by rw [Nat.mul_div_cancel' hdvd]
          _ = p * (p - 1).choose (k - 1) := h1
      exact Nat.eq_of_mul_eq_mul_left hp.pos h2
    have hcast : (k : ZMod p) * ((p.choose k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
      have hc : ((k * (p.choose k / p) : ℕ) : ZMod p) =
          (((p - 1).choose (k - 1) : ℕ) : ZMod p) := congrArg Nat.cast hmul
      rw [Nat.cast_mul] at hc
      rw [hc, choose_pred_zmod_p hp (k - 1) (by omega)]
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
      omega
    have hval : ((p.choose k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := by
      rw [← hcast, mul_comm (k : ZMod p), mul_assoc, mul_inv_cancel₀ hkne, mul_one]
    rw [Nat.cast_pow, hval, mul_pow, ← pow_mul, mul_comm (k - 1) 2, pow_mul]
    simp
  rw [Finset.sum_congr rfl hterm]
  exact sum_inv_pow_zmod_p hp (by omega) (by omega)

private lemma choose_central_mul_prod {p : ℕ} (hp : p.Prime) :
    (2 * p - 1).choose (p - 1) * ∏ k ∈ Ico 1 p, k = ∏ k ∈ Ico 1 p, (p + k) := by
  have hprod_k : ∏ k ∈ Ico 1 p, k = (p - 1).factorial := by
    have hgen : ∀ m : ℕ, ∏ k ∈ Ico 1 (m + 1), k = m.factorial := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_Ico_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
    have h := hgen (p - 1)
    rwa [Nat.sub_add_cancel hp.pos] at h
  have hprod_pk : p.factorial * ∏ k ∈ Ico 1 p, (p + k) = (2 * p - 1).factorial := by
    have hgen : ∀ j : ℕ, p.factorial * ∏ k ∈ Ico 1 (j + 1), (p + k) = (p + j).factorial := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ih,
          show p + (j + 1) = (p + j) + 1 by omega, Nat.factorial_succ, mul_comm]
    have h := hgen (p - 1)
    rw [Nat.sub_add_cancel hp.pos, show p + (p - 1) = 2 * p - 1 by omega] at h
    exact h
  have hch : (2 * p - 1).choose (p - 1) * (p - 1).factorial * p.factorial = (2 * p - 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * p - 1 by omega)
    rw [show 2 * p - 1 - (p - 1) = p by omega] at h
    exact h
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p)
  rw [hprod_pk, ← hch, hprod_k]
  ring

private lemma zmod_inv_mul_cancel {p m k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ m)) * (k : ZMod (p ^ m))⁻¹ = 1 := by
  have hcop : Nat.Coprime k (p ^ m) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_right m
  have hu : IsUnit (k : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime k (p ^ m)).mpr hcop
  exact ZMod.mul_inv_of_unit _ hu

private lemma zmod_cast_inv {p m n k : ℕ} (hp : p.Prime) (hmn : m ≤ n)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) ((k : ZMod (p ^ n))⁻¹) =
      (k : ZMod (p ^ m))⁻¹ := by
  set f := ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
  have h1 : f ((k : ZMod (p ^ n))⁻¹) * (k : ZMod (p ^ m)) = 1 := by
    have h := congrArg f (zmod_inv_mul_cancel (m := n) hp hk1 hkp)
    rw [map_mul, map_natCast, map_one, mul_comm] at h
    exact h
  calc f ((k : ZMod (p ^ n))⁻¹)
      = f ((k : ZMod (p ^ n))⁻¹) * ((k : ZMod (p ^ m)) * (k : ZMod (p ^ m))⁻¹) := by
          rw [zmod_inv_mul_cancel hp hk1 hkp, mul_one]
    _ = (f ((k : ZMod (p ^ n))⁻¹) * (k : ZMod (p ^ m))) * (k : ZMod (p ^ m))⁻¹ := by ring
    _ = (k : ZMod (p ^ m))⁻¹ := by rw [h1, one_mul]

private lemma zmod_cast_inv_p {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    ZMod.castHom (dvd_pow_self p hn) (ZMod p) ((k : ZMod (p ^ n))⁻¹) = (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom (dvd_pow_self p hn) (ZMod p)
  have h1 : f ((k : ZMod (p ^ n))⁻¹) * (k : ZMod p) = 1 := by
    have h := congrArg f (zmod_inv_mul_cancel (m := n) hp hk1 hkp)
    rw [map_mul, map_natCast, map_one, mul_comm] at h
    exact h
  have hkne : (k : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
    omega
  have hinv : (k : ZMod p) * (k : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hkne
  calc f ((k : ZMod (p ^ n))⁻¹)
      = f ((k : ZMod (p ^ n))⁻¹) * ((k : ZMod p) * (k : ZMod p)⁻¹) := by rw [hinv, mul_one]
    _ = (f ((k : ZMod (p ^ n))⁻¹) * (k : ZMod p)) * (k : ZMod p)⁻¹ := by ring
    _ = (k : ZMod p)⁻¹ := by rw [h1, one_mul]

private lemma zmod_pow4_mul_eq_zero {p : ℕ} (hp : 0 < p) {x : ZMod (p ^ 5)}
    (h : ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 5)) ^ 4 * x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne'⟩
  set m : ℕ := x.val
  have hx : x = (m : ZMod (p ^ 5)) := (ZMod.natCast_zmod_val x).symm
  rw [hx] at h ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hd : p ^ 4 * p ∣ p ^ 4 * m := mul_dvd_mul_left (p ^ 4) h
  simpa only [show p ^ 4 * p = p ^ 5 by ring] using hd

private lemma zmod_cast_eq_zero_of_pow_mul {p a b : ℕ} (hp : 0 < p) {x : ZMod (p ^ (a + b))}
    (h : (p : ZMod (p ^ (a + b))) ^ a * x = 0) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_add_left b a)) (ZMod (p ^ b)) x = 0 := by
  have : NeZero (p ^ (a + b)) := ⟨pow_ne_zero (a + b) hp.ne'⟩
  set m : ℕ := x.val
  have hx : x = (m : ZMod (p ^ (a + b))) := (ZMod.natCast_zmod_val x).symm
  rw [hx] at h ⊢
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have hd : p ^ a * p ^ b ∣ p ^ a * m := by rwa [← pow_add]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp a) hd

private lemma two_mul_prod_one_add_sq {α : Type*} [DecidableEq α] {p : ℕ}
    (s : Finset α) (a : α → ZMod (p ^ 5)) :
    2 * ∏ k ∈ s, (1 + (p : ZMod (p ^ 5)) ^ 2 * a k) =
      2 + 2 * (p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ s, a k) +
        (p : ZMod (p ^ 5)) ^ 4 * ((∑ k ∈ s, a k) ^ 2 - ∑ k ∈ s, a k ^ 2) := by
  have hp6 : (p : ZMod (p ^ 5)) ^ 6 = 0 := by
    rw [show (p : ZMod (p ^ 5)) ^ 6 = (p : ZMod (p ^ 5)) ^ 5 * (p : ZMod (p ^ 5)) by ring,
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Finset.sum_insert hxs]
    have hmul : 2 * ((1 + (p : ZMod (p ^ 5)) ^ 2 * a x) *
        ∏ k ∈ s, (1 + (p : ZMod (p ^ 5)) ^ 2 * a k)) =
        (1 + (p : ZMod (p ^ 5)) ^ 2 * a x) *
          (2 * ∏ k ∈ s, (1 + (p : ZMod (p ^ 5)) ^ 2 * a k)) := by ring
    rw [hmul, ih]
    linear_combination (a x * ((∑ k ∈ s, a k) ^ 2 - ∑ k ∈ s, a k ^ 2)) * hp6

end OMA.Proof_oeis_a263429_R1_H2_R1_H1

open Finset OMA.Proof_oeis_a263429_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a263429_R1_H2_R1.H1 := by
  intro p hp hp7
  have : Fact p.Prime := ⟨hp⟩
  let s : ℕ := ∑ k ∈ Ico 1 p, (p.choose k / p) ^ 2
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  -- Step 1: 4 * C(2p - 1, p - 1)^2 = 4 + 4 * p^2 * s in ZMod (p^5)
  have hvand : 4 * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) ^ 2 =
      4 + 4 * (p : ZMod (p ^ 5)) ^ 2 * (s : ZMod (p ^ 5)) := by
    have hnat : (2 * (2 * p - 1).choose (p - 1)) ^ 2 = (2 + p ^ 2 * s) ^ 2 :=
      congrArg (fun x => x ^ 2) (vandermonde_normalized hp)
    have hcast : 4 * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) ^ 2 =
        4 + 4 * (p : ZMod (p ^ 5)) ^ 2 * (s : ZMod (p ^ 5)) +
          (p : ZMod (p ^ 5)) ^ 4 * (s : ZMod (p ^ 5)) ^ 2 := by
      have hc : (((2 * (2 * p - 1).choose (p - 1)) ^ 2 : ℕ) : ZMod (p ^ 5)) =
          (((2 + p ^ 2 * s) ^ 2 : ℕ) : ZMod (p ^ 5)) :=
        congrArg (Nat.cast (R := ZMod (p ^ 5))) hnat
      push_cast at hc
      linear_combination hc
    have hs_dvd : p ∣ s := nat_dvd_s hp hp7
    have hs_zero : (p : ZMod (p ^ 5)) ^ 4 * (s : ZMod (p ^ 5)) ^ 2 = 0 := by
      have hd : p ^ 5 ∣ p ^ 4 * s ^ 2 := by
        obtain ⟨q, hq⟩ := hs_dvd
        refine ⟨p * q ^ 2, ?_⟩
        rw [hq]; ring
      have hc : ((p ^ 4 * s ^ 2 : ℕ) : ZMod (p ^ 5)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hd
      simpa [Nat.cast_mul, Nat.cast_pow] using hc
    rw [hcast, hs_zero, add_zero]
  -- Step 2: C(2p - 1, p - 1) = ∏_{k=1}^{p-1} (1 + p * k⁻¹) in ZMod (p^5)
  have hprod_eq : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) =
      ∏ k ∈ Ico 1 p, (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) := by
    have hcast : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) *
        ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5)) =
        ∏ k ∈ Ico 1 p, ((p : ZMod (p ^ 5)) + (k : ZMod (p ^ 5))) := by
      have hc : (((2 * p - 1).choose (p - 1) * ∏ k ∈ Ico 1 p, k : ℕ) : ZMod (p ^ 5)) =
          ((∏ k ∈ Ico 1 p, (p + k) : ℕ) : ZMod (p ^ 5)) :=
        congrArg (Nat.cast (R := ZMod (p ^ 5))) (choose_central_mul_prod hp)
      simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] using hc
    have hinv_prod : (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))) *
        (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k hk =>
        zmod_inv_mul_cancel hp (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    calc (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5))
        = (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) *
            ((∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))) * (∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹)) := by
            rw [hinv_prod, mul_one]
      _ = ((((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) *
            ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))) *
            ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ := by ring
      _ = (∏ k ∈ Ico 1 p, ((p : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)))) *
            ∏ k ∈ Ico 1 p, (k : ZMod (p ^ 5))⁻¹ := by rw [hcast]
      _ = ∏ k ∈ Ico 1 p, (((p : ZMod (p ^ 5)) + (k : ZMod (p ^ 5))) * (k : ZMod (p ^ 5))⁻¹) := by
            rw [Finset.prod_mul_distrib]
      _ = ∏ k ∈ Ico 1 p, (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            rw [add_mul, zmod_inv_mul_cancel hp (mem_Ico.mp hk).1 (mem_Ico.mp hk).2, add_comm]
  -- Step 3: Square and pair k with p - k
  let t : ℕ → ZMod (p ^ 5) := fun k =>
    2 * (k : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹
  have hsq_prod : (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) ^ 2 =
      ∏ k ∈ Ico 1 p, (1 + (p : ZMod (p ^ 5)) ^ 2 * t k) := by
    rw [pow_two, hprod_eq]
    have hreindex : ∏ k ∈ Ico 1 p, (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) =
        ∏ k ∈ Ico 1 p, (1 + (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) := by
      refine Finset.prod_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; exact mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).2; omega,
          by have := (mem_Ico.mp hk).1; omega⟩
      · intro a ha b hb hab
        have ha2 := (mem_Ico.mp ha).2; have hb2 := (mem_Ico.mp hb).2
        omega
      · intro k hk
        refine ⟨p - k, mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).2; omega,
          by have := (mem_Ico.mp hk).1; omega⟩, ?_⟩
        have := (mem_Ico.mp hk).2; omega
      · intro k hk
        simp only [Nat.sub_sub_self (le_of_lt (mem_Ico.mp hk).2)]
    conv_lhs => rhs; rw [hreindex]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 := (mem_Ico.mp hk).1
    have hkp := (mem_Ico.mp hk).2
    have hkinv := zmod_inv_mul_cancel (m := 5) hp hk1 hkp
    have hpk1 : 1 ≤ p - k := by omega
    have hpkp : p - k < p := by omega
    have hpkinv := zmod_inv_mul_cancel (m := 5) hp hpk1 hpkp
    have hsum_k : (k : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hkp)]
    have hinv_sum : (k : ZMod (p ^ 5))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
        (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by
      calc (k : ZMod (p ^ 5))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 5))⁻¹
          = (k : ZMod (p ^ 5))⁻¹ * (((p - k : ℕ) : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) +
            ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by
              rw [hkinv, hpkinv, mul_one, one_mul]
        _ = ((k : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5))) *
              (k : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by ring
        _ = (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by
              rw [hsum_k]
    dsimp [t]
    linear_combination (p : ZMod (p ^ 5)) * hinv_sum
  -- Step 4: Vanishing of power sums in ZMod p lifted to p^4 * (...) = 0 in ZMod (p^5)
  have hcast_t : ∀ k ∈ Ico 1 p,
      ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p) (t k) =
        -2 * ((k : ZMod p)⁻¹) ^ 2 := by
    intro k hk
    have hk1 := (mem_Ico.mp hk).1
    have hkp := (mem_Ico.mp hk).2
    have h1 := zmod_cast_inv_p (n := 5) hp (by norm_num) hk1 hkp
    have h2 := zmod_cast_inv_p (n := 5) hp (by norm_num) (by omega : 1 ≤ p - k) (by omega)
    have hpk_neg : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      have h0 : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hkp), ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    dsimp only [t]
    rw [map_mul, map_mul, map_ofNat, h1, h2, hpk_neg, inv_neg]
    ring
  have hsum_t_p : ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)
      (∑ k ∈ Ico 1 p, t k) = 0 := by
    rw [map_sum, Finset.sum_congr rfl hcast_t, ← Finset.mul_sum,
      sum_inv_pow_zmod_p hp (by omega) (by omega), mul_zero]
  have hsum_t2_p : ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)
      (∑ k ∈ Ico 1 p, t k ^ 2) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p) (t k ^ 2) =
          4 * ((k : ZMod p)⁻¹) ^ 4 := by
      intro k hk
      rw [map_pow, hcast_t k hk]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_inv_pow_zmod_p hp (by omega) (by omega), mul_zero]
  have hp4_quad : (p : ZMod (p ^ 5)) ^ 4 *
      ((∑ k ∈ Ico 1 p, t k) ^ 2 - ∑ k ∈ Ico 1 p, t k ^ 2) = 0 := by
    apply zmod_pow4_mul_eq_zero hp.pos
    rw [map_sub, map_pow, hsum_t_p, hsum_t2_p]
    ring
  have hp4_inv4 : (p : ZMod (p ^ 5)) ^ 4 *
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4) = 0 := by
    apply zmod_pow4_mul_eq_zero hp.pos
    rw [map_sum]
    have hterm : ∀ k ∈ Ico 1 p,
        ZMod.castHom (dvd_pow_self p (by norm_num : 5 ≠ 0)) (ZMod p)
          (((k : ZMod (p ^ 5))⁻¹) ^ 4) = ((k : ZMod p)⁻¹) ^ 4 := by
      intro k hk
      rw [map_pow, zmod_cast_inv_p (n := 5) hp (by norm_num)
        (mem_Ico.mp hk).1 (mem_Ico.mp hk).2]
    rw [Finset.sum_congr rfl hterm]
    exact sum_inv_pow_zmod_p hp (by omega) (by omega)
  -- Step 5: 2 * p^3 * ∑ k⁻³ = 0 in ZMod (p^5)
  have h2p3_inv3 : 2 * (p : ZMod (p ^ 5)) ^ 3 *
      (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3) = 0 := by
    have hreindex : ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3 =
        ∑ k ∈ Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; exact mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).2; omega,
          by have := (mem_Ico.mp hk).1; omega⟩
      · intro a ha b hb hab
        have ha2 := (mem_Ico.mp ha).2; have hb2 := (mem_Ico.mp hb).2; omega
      · intro k hk
        refine ⟨p - k, mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).2; omega,
          by have := (mem_Ico.mp hk).1; omega⟩, ?_⟩
        have := (mem_Ico.mp hk).2; omega
      · intro k hk
        simp only [Nat.sub_sub_self (le_of_lt (mem_Ico.mp hk).2)]
    have hpair : ∀ k ∈ Ico 1 p,
        (p : ZMod (p ^ 5)) ^ 3 *
          (((k : ZMod (p ^ 5))⁻¹) ^ 3 + (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3) =
        -3 * (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 := by
      intro k hk
      have hk1 := (mem_Ico.mp hk).1
      have hkp := (mem_Ico.mp hk).2
      have hkinv := zmod_inv_mul_cancel (m := 5) hp hk1 hkp
      have hpkinv := zmod_inv_mul_cancel (m := 5) hp (by omega : 1 ≤ p - k) (by omega : p - k < p)
      have hpk_sub : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) := by
        have hsum : ((p - k : ℕ) : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hkp)]
        exact eq_sub_of_add_eq hsum
      have h3 : (p : ZMod (p ^ 5)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 =
          (p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 -
            3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4) := by
        have hmul : ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
            ((p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 -
              3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) =
            (p : ZMod (p ^ 5)) ^ 3 := by
          rw [hpk_sub]
          have hkinv3 : (k : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 = 1 := by
            rw [← mul_pow, hkinv, one_pow]
          have hkinv2 : (k : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 = 1 := by
            rw [← mul_pow, hkinv, one_pow]
          linear_combination (p : ZMod (p ^ 5)) ^ 3 * hkinv3 -
            3 * (p : ZMod (p ^ 5)) ^ 4 * (k : ZMod (p ^ 5))⁻¹ * hkinv2 +
            3 * (p : ZMod (p ^ 5)) ^ 4 * (k : ZMod (p ^ 5))⁻¹ * hkinv3 +
            (3 * (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 3 -
              9 * (k : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 -
              (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 3 +
              9 * (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4 -
              3 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) * hp5
        have hpkinv3 : ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
            (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 = 1 := by
          rw [← mul_pow, hpkinv, one_pow]
        calc (p : ZMod (p ^ 5)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3
            = (((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
                ((p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 -
                  3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4))) *
                (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 := by rw [hmul]
          _ = (((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 * (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3) *
                ((p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 -
                  3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) := by ring
          _ = (p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 -
                3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4) := by rw [hpkinv3, one_mul]
      linear_combination h3
    calc 2 * (p : ZMod (p ^ 5)) ^ 3 * (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3)
        = (p : ZMod (p ^ 5)) ^ 3 * ((∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3) +
            (∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3)) := by ring
      _ = (p : ZMod (p ^ 5)) ^ 3 * ((∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3) +
            (∑ k ∈ Ico 1 p, (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3)) := by rw [← hreindex]
      _ = ∑ k ∈ Ico 1 p, (p : ZMod (p ^ 5)) ^ 3 *
            (((k : ZMod (p ^ 5))⁻¹) ^ 3 + (((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ k ∈ Ico 1 p, (-3 * (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) :=
            Finset.sum_congr rfl hpair
      _ = -3 * ((p : ZMod (p ^ 5)) ^ 4 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hp4_inv4, mul_zero]
  -- Step 6: Evaluate p^2 * ∑ t k in ZMod (p^5)
  have hp2_sum_t : (p : ZMod (p ^ 5)) ^ 2 * (∑ k ∈ Ico 1 p, t k) =
      -2 * (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2 := by
    have hterm : ∀ k ∈ Ico 1 p,
        (p : ZMod (p ^ 5)) ^ 2 * t k =
          -2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
          2 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 -
          2 * (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 := by
      intro k hk
      have hk1 := (mem_Ico.mp hk).1
      have hkp := (mem_Ico.mp hk).2
      have hkinv := zmod_inv_mul_cancel (m := 5) hp hk1 hkp
      have hpkinv := zmod_inv_mul_cancel (m := 5) hp (by omega : 1 ≤ p - k) (by omega : p - k < p)
      have hpk_sub : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) := by
        have hsum : ((p - k : ℕ) : ZMod (p ^ 5)) + (k : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hkp)]
        exact eq_sub_of_add_eq hsum
      have hgeom : (p : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
          (p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5))⁻¹ -
            (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
            (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) := by
        have hmul : ((p - k : ℕ) : ZMod (p ^ 5)) *
            ((p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5))⁻¹ -
              (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
              (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3)) =
            (p : ZMod (p ^ 5)) ^ 2 := by
          rw [hpk_sub]
          linear_combination (p : ZMod (p ^ 5)) ^ 2 * hkinv +
            (p : ZMod (p ^ 5)) ^ 3 * (k : ZMod (p ^ 5))⁻¹ * hkinv +
            (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 * hkinv -
            ((k : ZMod (p ^ 5))⁻¹) ^ 3 * hp5
        calc (p : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹
            = (((p - k : ℕ) : ZMod (p ^ 5)) *
                ((p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5))⁻¹ -
                  (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
                  (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3))) *
                ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by rw [hmul]
          _ = (((p - k : ℕ) : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) *
                ((p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5))⁻¹ -
                  (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
                  (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3)) := by ring
          _ = (p : ZMod (p ^ 5)) ^ 2 * (-(k : ZMod (p ^ 5))⁻¹ -
                (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
                (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) := by rw [hpkinv, one_mul]
      dsimp [t]
      linear_combination 2 * (k : ZMod (p ^ 5))⁻¹ * hgeom
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Ico 1 p, (-2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2) =
        -2 * (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
    have h2 : ∑ k ∈ Ico 1 p, (2 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) =
        2 * (p : ZMod (p ^ 5)) ^ 3 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 3 := by
      rw [Finset.mul_sum]
    have h3 : ∑ k ∈ Ico 1 p, (2 * (p : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) =
        2 * ((p : ZMod (p ^ 5)) ^ 4 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 4) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, h3, h2p3_inv3, hp4_inv4, mul_zero, sub_zero, sub_zero]
  -- Step 7: Combine and project ZMod (p^5) → ZMod (p^3)
  have hexp : 2 * (((2 * p - 1).choose (p - 1) : ℕ) : ZMod (p ^ 5)) ^ 2 =
      2 - 4 * (p : ZMod (p ^ 5)) ^ 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2 := by
    rw [hsq_prod, two_mul_prod_one_add_sq, hp4_quad, add_zero]
    linear_combination 2 * hp2_sum_t
  have h4p2 : 4 * (p : ZMod (p ^ 5)) ^ 2 *
      ((s : ZMod (p ^ 5)) + 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2) = 0 := by
    linear_combination hvand.symm + 2 * hexp
  have hunit4 : IsUnit (4 : ZMod (p ^ 5)) := by
    change IsUnit ((4 : ℕ) : ZMod (p ^ 5))
    rw [ZMod.isUnit_iff_coprime]
    have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
    exact (show Nat.Coprime 4 p by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2).pow_right 5
  have hp2_zero : (p : ZMod (p ^ 5)) ^ 2 *
      ((s : ZMod (p ^ 5)) + 2 * ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 5))⁻¹) ^ 2) = 0 := by
    apply hunit4.mul_left_cancel
    simpa [mul_assoc] using h4p2
  have hcast3 := zmod_cast_eq_zero_of_pow_mul (a := 2) (b := 3) hp.pos hp2_zero
  rw [map_add, map_natCast, map_mul, map_ofNat, map_sum] at hcast3
  have hterm3 : ∀ k ∈ Ico 1 p,
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_left 3 2)) (ZMod (p ^ 3))
        (((k : ZMod (p ^ 5))⁻¹) ^ 2) = ((k : ZMod (p ^ 3))⁻¹) ^ 2 := by
    intro k hk
    rw [map_pow]
    exact congrArg (· ^ 2)
      (zmod_cast_inv (m := 3) (n := 5) hp (by norm_num) (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
  rw [Finset.sum_congr rfl hterm3] at hcast3
  have hs_cast : (s : ZMod (p ^ 3)) =
      ∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : ZMod (p ^ 3)) ^ 2 := by
    simp [s, Nat.cast_sum, Nat.cast_pow]
  rw [hs_cast] at hcast3
  linear_combination hcast3
