import HookCorrection
import FormalConjectures.Wikipedia.RamanujanTau

/-! Divisor formulas modulo 625 and 25 for the specialized hook identity. -/

namespace TauHookCorrection

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxRecDepth 4096

private def charValue (r : ℕ) : ℤ :=
  if r = 0 then 0 else if r = 1 ∨ r = 4 then 1 else -1

private theorem character (d : ℕ) : legendreSym 5 (d : ℤ) = charValue (d % 5) := by
  rw [legendreSym.mod]
  have hr : d % 5 < 5 := Nat.mod_lt _ (by decide)
  change legendreSym 5 ((d : ℤ) % (5 : ℕ)) = _
  rw [← Int.natCast_mod]
  generalize d % 5 = r at *
  interval_cases r <;> norm_num [charValue]

private theorem characterLift (d : ℕ) :
    (legendreSym 5 (d : ℤ) : R) = (d : R)^250 := by
  rw [character]
  have e : ∀ z : ZMod 625, ((charValue (z.val % 5) : ℤ) : R) = z^250 := by
    decide +kernel
  simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 625)]
    using e (d : ZMod 625)

/-- Divisor form of the correction for the project's Ramanujan tau function.
The two hypotheses are the published specialized hook and core-count identities. -/
theorem tauDivisorCorrection (m : ℕ)
    (han : (RamanujanTau.τ (m+1) : ℚ) =
      ∑ p ∈ cores m, ∏ b ∈ boxes p, (1 - 25 / (hook p b : ℚ)^2))
    (gks : ((cores m).card : ℤ) =
      ∑ d ∈ (m+1).divisors, legendreSym 5 (d : ℤ) * (((m+1)/d : ℕ) : ℤ)) :
    (RamanujanTau.τ (m+1) : R) =
      ((m+1 : ℕ) : R) * (∑ d ∈ (m+1).divisors, (d : R)^249) -
      25 * ∑ p ∈ cores m, moment p := by
  rw [correction m _ han]
  congr 1
  have e := congrArg (Int.castRingHom R) gks
  simp only [map_sum, map_mul, Int.coe_castRingHom, Int.cast_natCast] at e
  rw [e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hmul : (d : R) * (((m+1)/d : ℕ) : R) = ((m+1 : ℕ) : R) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [characterLift, pow_succ, ← hmul]
  ring

/-- The classical divisor congruence modulo 25 follows because the hook moment vanishes
after reduction to this modulus. -/
theorem tauMod25 (m : ℕ)
    (han : (RamanujanTau.τ (m+1) : ℚ) =
      ∑ p ∈ cores m, ∏ b ∈ boxes p, (1 - 25 / (hook p b : ℚ)^2))
    (gks : ((cores m).card : ℤ) =
      ∑ d ∈ (m+1).divisors, legendreSym 5 (d : ℤ) * (((m+1)/d : ℕ) : ℤ)) :
    (RamanujanTau.τ (m+1) : ZMod 25) =
      ((m+1 : ℕ) : ZMod 25) * (∑ d ∈ (m+1).divisors, (d : ZMod 25)^9) := by
  let f : R →+* ZMod 25 := ZMod.castHom (by decide : 25 ∣ 625) _
  have e := congrArg f (tauDivisorCorrection m han gks)
  simp only [map_intCast, map_sub, map_mul, map_sum, map_pow, map_natCast, map_ofNat] at e
  have hzero : (25 : ZMod 25) = 0 := by decide
  rw [hzero, zero_mul, sub_zero] at e
  rw [e]
  congr 1
  have period : ∀ z : ZMod 25, z^249 = z^9 := by decide +kernel
  exact Finset.sum_congr rfl fun d _ => period (d : ZMod 25)

#print axioms tauDivisorCorrection
#print axioms tauMod25

end TauHookCorrection
