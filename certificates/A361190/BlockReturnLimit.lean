import FreeBlockKernel
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The sharp unrestricted return constant for the embedded A361190 walk,
via Wallis' product and the exact binomial coefficients. -/
namespace A361190Block
open Filter Topology
noncomputable section

def scaledCentral (n : ℕ) : ℝ := Real.sqrt n * (Nat.centralBinom n : ℝ) / 4^n

private theorem squared (n : ℕ) :
    scaledCentral n ^ 2 = (n/(2*(n:ℝ)+1)) / Real.Wallis.W n := by
  have f := Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at f
  have eq : (Nat.centralBinom n : ℝ) * (n.factorial:ℝ) * (n.factorial:ℝ) = ((2*n).factorial:ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast f
  have poweq : (2:ℝ)^(4*n) = ((4:ℝ)^n)^2 := by
    calc
      _ = ((2:ℝ)^4)^n := pow_mul _ _ _
      _ = ((4:ℝ)^2)^n := by norm_num
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [scaledCentral,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Real.Wallis.W_eq_factorial_ratio,poweq,←eq]
  have fpos : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have cpos : (0:ℝ)<n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have pos : 0<2*(n:ℝ)+1 := by positivity
  field_simp
  <;> ring

theorem central_limit : Tendsto scaledCentral atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h := (Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (by positivity)).sqrt
  have C : Real.sqrt ((1/2)/(Real.pi/2))=1/Real.sqrt Real.pi := by
    rw [show (1/2)/(Real.pi/2) = 1/Real.pi by ring, Real.sqrt_div (by norm_num)]; simp
  rw [C] at h
  apply h.congr'
  filter_upwards with n
  change Real.sqrt ((n/(2*(n:ℝ)+1)) / Real.Wallis.W n) = scaledCentral n
  rw [←squared, Real.sqrt_sq]
  unfold scaledCentral
  positivity

/-- Local return probability in the unrestricted plane: the determinant of
the increment covariance is 8. -/
theorem free_return_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*free n (3*n) n) atTop (𝓝 (1/(4*Real.sqrt 2*Real.pi))) := by
  have both := ((central_limit.comp (tendsto_id.const_mul_atTop' (by decide : 0<(2:ℕ)))).mul
    central_limit).div_const (4*Real.sqrt 2)
  have c : (1/Real.sqrt Real.pi * (1/Real.sqrt Real.pi)) / (4*Real.sqrt 2)
      = 1/(4*Real.sqrt 2*Real.pi) := by
    have hp := Real.sq_sqrt Real.pi_pos.le
    field_simp
    <;> nlinarith
  rw [c] at both
  apply both.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change scaledCentral (2*n) * scaledCentral n / (4*Real.sqrt 2) = _
  rw [return_exact n hn]
  unfold scaledCentral
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),pow_mul]
  have powers : (4:ℝ)^n * (4^2:ℝ)^n = 64^n := by rw [←mul_pow]; norm_num
  have sqn := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  rw [←powers]
  field_simp
  <;> ring_nf
  <;> rw [sqn]
  <;> ring

#print axioms central_limit
#print axioms free_return_limit
end
end A361190Block
