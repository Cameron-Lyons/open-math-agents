import OMAReductions.R_mo_393993_R1_H1_R1

/-! The corrected factorial from the first reduction is multiplicative. Modulo
five to the power 256 its value is the recurrence state times two to the
power 256. The stripped factorial also has this power of two as a divisor,
so the two congruences determine its decimal suffix. -/

open Fact393

private lemma regroup {α : Type*} [CommSemigroup α] (a b c t : α) :
    (a*b)*(c*t) = c*(t*a*b) := by ac_rfl

theorem OMA.solution : OMA.R_mo_393993_R1_H1_R1.H1 := by
  let m : ℕ := 5^256
  let d : ℕ := (m+1)/2
  intro r initial step
  have hd : (2 : ZMod m) * (d : ZMod m) = 1 := by
    have e : 2*d = m+1 := by decide
    have hc := congrArg (fun t : ℕ => (t : ZMod m)) e
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_self, zero_add] using hc
  have inv : (d : ZMod m) = (2 : ZMod m)⁻¹ := by
    calc
      _ = ((2 : ZMod m)⁻¹ * 2) * d := by
        rw [ZMod.inv_mul_of_unit _ (two_unit 256), one_mul]
      _ = _ := by rw [mul_assoc, hd, mul_one]
  let C (t : ℕ) : ZMod m :=
    ((t / 5^(padicValNat 5 t) : ℕ) : ZMod m) * (2 : ZMod m)⁻¹ ^ padicValNat 5 t
  have invariant (i : ℕ) : C i.factorial = (2 : ZMod m)^256 * r i := by
    induction i with
    | zero =>
      change C 1 = (2 : ZMod m)^256 * ((r 0 : ℕ) : ZMod m)
      have one : C 1 = 1 := corrected_one 256
      rw [one, initial]
      change 1 = (2 : ZMod m)^256 * ((d^256 % m : ℕ) : ZMod m)
      rw [ZMod.natCast_mod, Nat.cast_pow, ← mul_pow, hd, one_pow]
    | succ i ih =>
      let v := padicValNat 5 (i+1)
      have prod : C ((i+1)*i.factorial) = C (i+1) * C i.factorial :=
        corrected_mul 256 (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)
      rw [Nat.factorial_succ, prod, ih, step]
      change C (i+1) * ((2 : ZMod m)^256 * r i) =
        (2 : ZMod m)^256 * ((r i * ((i+1)/5^v) * (d^v % m) % m : ℕ) : ZMod m)
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, inv]
      exact regroup _ _ _ _
  intro n hn
  let X := n.factorial / 10^(padicValNat 10 n.factorial)
  have value : C n.factorial = (X : ZMod m) := corrected_factorial_eq 256 n
  have residue : X ≡ 2^256 * r n [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using value.symm.trans (invariant n)
  have even : 2^256 ∣ X := stripped_divisible (by omega : 4*(256+1) ≤ n)
  have same : X ≡ 2^256*r n [MOD 2^256] :=
    (Nat.modEq_zero_iff_dvd.mpr even).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 2 5 by decide).pow 256 256)).mp
    ⟨same, residue⟩
  rw [← mul_pow, show 2*5=10 by decide] at both
  have small : r n < m := by
    cases n with
    | zero => rw [initial]; exact Nat.mod_lt _ (by positivity)
    | succ i => rw [step]; exact Nat.mod_lt _ (by positivity)
  have lt : 2^256 * r n < 10^256 := by
    change 2^256 * r n < (2*5)^256
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_left small (by positivity)
  exact Eq.trans both (Nat.mod_eq_of_lt lt)
