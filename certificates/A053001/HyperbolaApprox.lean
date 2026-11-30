import HyperbolaSlices

namespace LiouvilleSlices
open Finset ArithmeticFunction
noncomputable section

def W (N : ℕ) := raw N (fun a b => (liouville b : ℝ) * ((Real.log b-Real.log a)/2))
def signedSlice (N a : ℕ) := ∑ b∈slice N a, (liouville b:ℝ)
def flat (N : ℕ) := ∑ a∈small N, Real.log ((N:ℝ)/a)*signedSlice N a

private theorem abs_lambda (b : ℕ) : |(liouville b:ℝ)| ≤ 1 := by
  by_cases z : b=0
  · simp [z]
  · rw [liouville_apply z]; push_cast; simp [abs_pow]

/-- The total error on removing the varying b-dependence from the logarithm
is at most logarithmic, uniformly without any Liouville cancellation. -/
theorem approximation (N : ℕ) (hn : 0<N) : |W N-flat N| ≤ 3+2*Real.log N := by
  let err (a b : ℕ) := (liouville b : ℝ)*((Real.log b-Real.log a)/2 - Real.log ((N:ℝ)/a))
  have n : 0<(N:ℝ) := by exact_mod_cast hn
  have e : W N-flat N = ∑ a∈small N, ∑ b∈slice N a, err a b := by
    rw [W,reindex,flat,←sum_sub_distrib]
    apply sum_congr rfl; intro a _
    rw [signedSlice,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro b _; dsimp [err]; ring
  have f {a b : ℕ} (ha : a∈small N) (hb : b∈slice N a) : |err a b| ≤ 1/(N:ℝ) := by
    dsimp only [err]; rw [abs_mul]
    exact (mul_le_mul (abs_lambda b) (weight_error ((membership N a b).mpr ⟨ha,hb⟩).1)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have row {a : ℕ} (ha : a∈small N) : |∑ b∈slice N a, err a b| ≤ (2*(N:ℝ)/a+1)/N := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _b∈slice N a, (1/(N:ℝ)) := sum_le_sum (fun b hb => f ha hb)
      _ = ((slice N a).card:ℝ)/N := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (slice_size (mem_Icc.mp (mem_filter.mp ha).1).1) n.le
  rw [e]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ a∈small N, (2*(N:ℝ)/a+1)/N := sum_le_sum (fun _ ha => row ha)
    _ ≤ ∑ a∈Icc 1 N, (2*(N:ℝ)/a+1)/N :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => by positivity)
    _ = ∑ a∈Icc 1 N, (2*(a:ℝ)⁻¹+1/N) := by
      apply sum_congr rfl; intro a ha; have ap : 0<a := (mem_Icc.mp ha).1
      field_simp
    _ = 2*(harmonic N:ℝ)+1 := by
      rw [sum_add_distrib,←mul_sum,harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp [n.ne']
    _ ≤ _ := by linarith [harmonic_le_one_add_log N]

theorem approximation_large (N : ℕ) (hn : 10^12≤N) : |W N-flat N| ≤ (N:ℝ)/1000 := by
  have n : (10^12:ℝ) ≤ N := by exact_mod_cast hn
  have npos : 0<N := by omega
  have sq := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ)≤N)
  have lb : (10^6 : ℝ) ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt n
    norm_num at h ⊢; exact h
  have logle := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast npos : (0:ℝ)<N))
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at logle
  apply (approximation N npos).trans
  nlinarith [mul_nonneg (sub_nonneg.mpr lb) (Real.sqrt_nonneg (N:ℝ))]

#print axioms approximation
#print axioms approximation_large
end
end LiouvilleSlices
