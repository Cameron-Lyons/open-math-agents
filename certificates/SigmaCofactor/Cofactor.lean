import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace SigmaCofactor
open ArithmeticFunction

theorem geometric_balance (q a : ℕ) :
    (∑ j ∈ Finset.range (a+1), q^j) * q + 1 =
      (∑ j ∈ Finset.range (a+1), q^j) + q^(a+1) := by
  induction a with
  | zero => simp [add_comm]
  | succ a ih =>
    rw [Finset.sum_range_succ _ (a+1)]
    rw [pow_succ q (a+1)]
    linarith only [ih, add_mul (∑ j ∈ Finset.range (a+1), q^j) (q^(a+1)) q]

theorem prime_power_congruence {p q m a k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (3*(m : ZMod p) - (sigma 1 m : ℕ)) * q = m*(3 - (sigma 1 m : ℕ) : ZMod p) := by
  let S := sigma 1 m
  let T := ∑ j ∈ Finset.range (a+1), q^j
  have hst : S*T = p*k+3 := by
    rwa [hf, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
      sigma_one_apply_prime_pow hq] at hs
  have hb : T*q+1 = T+q^(a+1) := geometric_balance q a
  have f : (m : ZMod p)*q^a = 1 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) hf.symm
    simpa using z
  have s : (S : ZMod p)*T = 3 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) hst
    simpa using z
  have b : (T : ZMod p)*q+1 = T+(q:ZMod p)^a*q := by
    simpa [pow_succ] using congrArg (fun x : ℕ => (x : ZMod p)) hb
  change (3*(m : ZMod p) - S)*q = m*(3-S)
  linear_combination (m : ZMod p)*S*b - (m : ZMod p)*(q-1 : ZMod p)*s + S*q*f

/-- Independent of the prime factor q and the multiplier k. -/
def resultant (m a : ℕ) : ℤ :=
  (3*(m:ℤ) - (sigma 1 m : ℕ))^a - m*((m:ℤ)*(3 - (sigma 1 m : ℕ)))^a

theorem dvd_resultant {p q m a k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q^a) (hs : sigma 1 (2*p+1) = p*k+3) :
    (p : ℤ) ∣ resultant m a := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  let A : ZMod p := 3*m - (sigma 1 m : ℕ)
  let B : ZMod p := m*(3-(sigma 1 m : ℕ))
  have r : A*q = B := prime_power_congruence hq hc hf hs
  have h := congrArg (fun x : ZMod p => x^a) r
  change (A*q)^a = B^a at h
  rw [mul_pow] at h
  have f : (m : ZMod p)*q^a = 1 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) hf.symm
    simpa using z
  unfold resultant
  push_cast
  change A^a-m*B^a=0
  linear_combination (m : ZMod p)*h - A^a*f

theorem simple_factor {p q m k : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hf : 2*p+1 = m*q) (hs : sigma 1 (2*p+1) = p*k+3) :
    (p : ℤ)*(k*m-2*(sigma 1 m : ℕ)) = (m+1 : ℤ)*(sigma 1 m : ℕ)-3*m := by
  have hq1 : sigma 1 q = 1+q := by
    simpa [add_comm] using (sigma_one_apply_prime_pow (i:=1) hq)
  rw [hf, isMultiplicative_sigma.map_mul_of_coprime hc,hq1] at hs
  let S := sigma 1 m
  have s : (S:ℤ)*(1+q) = p*k+3 := by exact_mod_cast hs
  have f : (2:ℤ)*p+1 = m*q := by exact_mod_cast hf
  change (p:ℤ)*(k*m-2*S) = (m+1 : ℤ)*S-3*m
  linear_combination -(m:ℤ)*s - (S:ℤ)*f

#print axioms simple_factor
#print axioms dvd_resultant
end SigmaCofactor
