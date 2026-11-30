import Mathlib

/-! A first-order correction modulo 625 for the specialization β = 25 of
the Nekrasov–Okounkov hook product. Rows and boxes are zero-indexed. -/

namespace TauHookCorrection

open scoped BigOperators
noncomputable section

abbrev R := ZMod 625

def row {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  (p.parts.sort (· ≥ ·)).getD i 0

def boxes {n : ℕ} (p : Nat.Partition n) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun b => b.2 < row p b.1

def hook {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : ℕ :=
  row p b.1 - (b.2 + 1) +
    ((Finset.range n).filter fun i => b.1 < i ∧ b.2 < row p i).card + 1

def cores (n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter (fun p => ∀ b ∈ boxes p, ¬5 ∣ hook p b)

def num {n : ℕ} (p : Nat.Partition n) : ℤ :=
  ∏ b ∈ boxes p, ((hook p b : ℤ)^2 - 25)

def den {n : ℕ} (p : Nat.Partition n) : ℤ :=
  ∏ b ∈ boxes p, (hook p b : ℤ)^2

def moment {n : ℕ} (p : Nat.Partition n) : R :=
  ∑ b ∈ boxes p, (hook p b : R)^18

theorem hookWeight {n : ℕ} (p : Nat.Partition n) :
    (num p : ℚ) / den p = ∏ b ∈ boxes p, (1 - 25 / (hook p b : ℚ)^2) := by
  simp only [num, den, Int.cast_prod, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro b _
  have h : 0 < hook p b := by unfold hook; omega
  have hz : (hook p b : ℚ) ≠ 0 := by positivity
  field_simp

private theorem single (h : ℕ) (hh : ¬5 ∣ h) :
    (h : R)^2 - 25 = (h : R)^2 * (1 - 25 * (h : R)^18) := by
  have small : ∀ z : ZMod 625, z.val % 5 ≠ 0 →
      z^2 - 25 = z^2 * (1 - 25*z^18) := by decide +kernel
  apply small
  simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 625)]
    using Nat.dvd_iff_mod_eq_zero.not.mp hh

private theorem linearProduct {α : Type*} (s : Finset α) (f : α → R) :
    ∏ i ∈ s, (1 - 25*f i) = 1 - 25 * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    calc
      _ = 1 - 25 * (f i + ∑ j ∈ s, f j) + (625 : R)*f i*(∑ j ∈ s, f j) := by ring
      _ = _ := by have h : (625 : R) = 0 := by decide
                  rw [h]; ring

theorem coreResidue {n : ℕ} {p : Nat.Partition n} (hp : p ∈ cores n) :
    (num p : R) = (den p : R) * (1 - 25 * moment p) := by
  classical
  have hc := (Finset.mem_filter.mp hp).2
  simp only [num, den, Int.cast_prod, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, moment, ← linearProduct, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b hb => single _ (hc b hb)

theorem denUnit {n : ℕ} {p : Nat.Partition n} (hp : p ∈ cores n) :
    IsUnit (den p : R) := by
  classical
  have hc := (Finset.mem_filter.mp hp).2
  simp only [den, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  apply IsUnit.prod_iff.mpr
  intro b hb
  exact ((ZMod.isUnit_natCast_iff_not_dvd_pow (p := 5) (d := 4)
    (by decide) (by decide)).mpr (hc b hb)).pow 2

/-- Reduce an exact rational sum modulo 625 when every integer denominator is a unit. -/
theorem liftSum {α : Type*} (s : Finset α) (a b : α → ℤ) (v : α → R) (t : ℤ)
    (hb : ∀ i ∈ s, b i ≠ 0) (hu : ∀ i ∈ s, IsUnit (b i : R))
    (hv : ∀ i ∈ s, (a i : R) = (b i : R) * v i)
    (ht : (t : ℚ) = ∑ i ∈ s, (a i : ℚ) / b i) :
    (t : R) = ∑ i ∈ s, v i := by
  classical
  let D := ∏ i ∈ s, b i
  let rem := fun i => ∏ j ∈ s.erase i, b j
  have fac (i) (hi : i ∈ s) : D = b i * rem i := (s.mul_prod_erase b hi).symm
  have hq : (D : ℚ) * t = ∑ i ∈ s, (rem i : ℚ) * a i := by
    rw [ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fac i hi, Int.cast_mul]
    have hn : (b i : ℚ) ≠ 0 := by exact_mod_cast hb i hi
    field_simp
  have hz : D*t = ∑ i ∈ s, rem i * a i := by exact_mod_cast hq
  have hr := congrArg (Int.castRingHom R) hz
  simp only [map_mul, map_sum, Int.coe_castRingHom] at hr
  have ud : IsUnit (D : R) := by
    dsimp [D]
    rw [Int.cast_prod]
    exact IsUnit.prod_iff.mpr hu
  apply ud.mul_right_inj.mp
  rw [hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fac i hi, Int.cast_mul, hv i hi]
  ring

/-- If an integer is the exact Han sum over 5-cores of size m, its mod-625
residue is determined by the number of cores and one moment of their hook lengths. -/
theorem correction (m : ℕ) (t : ℤ)
    (han : (t : ℚ) = ∑ p ∈ cores m, ∏ b ∈ boxes p, (1 - 25 / (hook p b : ℚ)^2)) :
    (t : R) = ((cores m).card : R) - 25 * ∑ p ∈ cores m, moment p := by
  classical
  simp_rw [← hookWeight] at han
  have hpos (p : Nat.Partition m) : den p ≠ 0 := by
    unfold den
    apply Finset.prod_ne_zero_iff.mpr
    intro b _
    have h : 0 < hook p b := by unfold hook; omega
    positivity
  rw [liftSum (cores m) num den (fun p => 1 - 25 * moment p) t
    (fun p _ => hpos p) (fun _ hp => denUnit hp) (fun _ hp => coreResidue hp) han,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

#print axioms hookWeight
#print axioms coreResidue
#print axioms correction
end
end TauHookCorrection
