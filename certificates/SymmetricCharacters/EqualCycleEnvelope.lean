import SupportObstruction
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! A concentration estimate for the multinomial factor in the rim-hook
quotient formula for permutations of cycle type k^m. -/
namespace CharacterSupport.QuotientBound
open Finset Real

private theorem one_box (r : ℝ) (hr : 0 < r) (x : ℕ) :
    (r^2)^x ≤ (x:ℝ)^x * exp (2*(r * sqrt x-x)) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy := sqrt_pos.mpr hx'
  have hy2 := sq_sqrt hx'.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hy)
  rw [log_div hr.ne' hy.ne',log_sqrt hx'.le] at hlog
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,log_mul (pow_pos hx' _).ne' (exp_pos _).ne',log_pow,log_exp]
  have hid : (x:ℝ) * (r/sqrt x) = r*sqrt x := by
    field_simp
    nlinarith
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hlog hx'.le]

private theorem occupation_term {k m : ℕ} (x : Fin k → ℕ) (hm : ∑ i, x i = m) :
    (Nat.multinomial univ x : ℝ) * (∏ i, (x i : ℝ)^(x i)) ≤ (m:ℝ)^m := by
  have hmem : x ∈ piAntidiag univ m := by simp [mem_piAntidiag,hm]
  have hsum : ∑ i, (x i : ℝ) = (m:ℝ) := by exact_mod_cast hm
  rw [← hsum,Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.single_le_sum (f := fun j : Fin k → ℕ => (Nat.multinomial univ j : ℝ) * ∏ i, (x i : ℝ)^(j i)) _ hmem
  intro j _
  positivity

/-- Here r=√(m/k). The normalized multinomial mass loses at least the
exponential of twice the square-root imbalance in the sizes of the runners. -/
theorem mass_bound {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (x : Fin k → ℕ)
    (hx : ∑ i, x i = m) {r : ℝ} (hr : 0 < r) (hrm : (k:ℝ)*r^2=m) :
    (Nat.multinomial univ x : ℝ) / (k:ℝ)^m ≤
      exp (2*(r*(∑ i, sqrt (x i))-m)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hrp : 0 < (r^2)^m := by positivity
  have hx' : ∑ i, (x i : ℝ) = (m:ℝ) := by exact_mod_cast hx
  have hprod := Finset.prod_le_prod (s := (univ : Finset (Fin k)))
    (fun i _ => (by positivity : 0 ≤ (r^2)^(x i))) (fun i _ => one_box r hr (x i))
  rw [Finset.prod_pow_eq_pow_sum,Finset.prod_mul_distrib,← Real.exp_sum] at hprod
  have hsum : ∑ i, 2*(r*sqrt (x i)-x i) = 2*(r*(∑ i,sqrt (x i))-m) := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,hx']
  rw [hx,hsum] at hprod
  have hterm := occupation_term x hx
  let E := exp (2*(r*(∑ i,sqrt (x i))-m))
  have he : (Nat.multinomial univ x : ℝ) * (r^2)^m ≤ (m:ℝ)^m * E := (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (Nat.multinomial univ x : ℝ))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hterm (exp_pos _).le)
  apply (div_le_iff₀ (pow_pos hk' m)).mpr
  apply (le_of_mul_le_mul_right _ hrp)
  calc (Nat.multinomial univ x : ℝ) * (r^2)^m ≤ (m:ℝ)^m * E := he
       _ = _ := by dsimp only [E]; rw [show (m:ℝ)^m = (k:ℝ)^m * (r^2)^m by rw [← mul_pow,hrm]]; ring

/-- A uniform exponential envelope for products of normalized degrees.
In the quotient formula their product is multiplied by the square root of the
multinomial probability. An upper envelope exp(C-a√j) for each degree
transfers to exp(kC-a√(km)) whenever m/k ≥ a² and a≥0. -/
theorem envelope {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (x : Fin k → ℕ)
    (hx : ∑ i, x i = m) {r a C : ℝ} (hr : 0 < r) (hrm : (k:ℝ)*r^2=m) (ha : a ≤ r)
    (v : Fin k → ℝ) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, v i ≤ exp (C-a*sqrt (x i))) :
    sqrt ((Nat.multinomial univ x : ℝ) / (k:ℝ)^m) * ∏ i, v i ≤ exp (k*C-a*(k*r)) := by
  have hm' : ∑ i, (x i : ℝ) = (m:ℝ) := by exact_mod_cast hx
  have hS : (∑ i,sqrt (x i)) ≤ (k:ℝ)*r := by
    have hsumsq := Finset.sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (Fin k))) (fun _ => (1:ℝ)) (fun i => sqrt (x i))
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Real.sq_sqrt (Nat.cast_nonneg _),hm'] at hsumsq
    have hp : 0 ≤ (k:ℝ)*r := by positivity
    apply le_of_sq_le_sq _ hp
    calc _ ≤ (k:ℝ)*m := hsumsq
         _ = _ := by rw [← hrm]; ring
  have hprob := sqrt_le_sqrt (mass_bound hk hm x hx hr hrm)
  rw [show (2:ℝ)*(r*(∑ i,sqrt (x i))-m) =
    (r*(∑ i,sqrt (x i))-m)+(r*(∑ i,sqrt (x i))-m) by ring,exp_add,
    Real.sqrt_mul_self (exp_pos _).le] at hprob
  have hprod := Finset.prod_le_prod (s := (univ : Finset (Fin k))) (fun i _ => hv i) (fun i _ => hd i)
  rw [← Real.exp_sum,Finset.sum_sub_distrib,← Finset.mul_sum] at hprod
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hprod
  refine (mul_le_mul hprob hprod (Finset.prod_nonneg (fun i _ => hv i)) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hS)]

#print axioms mass_bound
#print axioms envelope
end CharacterSupport.QuotientBound
