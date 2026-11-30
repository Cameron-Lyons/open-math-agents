import CuspAlgebra

/-! Identify the conductor presentation of the cusp with k[X²,X³]. -/
namespace CuspModel
open Polynomial
variable (k : Type*) [Field k]

theorem cusp_eq_adjoin : cusp k = Algebra.adjoin k ({X^2,X^3} : Set k[X]) := by
  classical
  let A := Algebra.adjoin k ({X^2,X^3} : Set k[X])
  have sq : (X:k[X])^2 ∈ A := Algebra.subset_adjoin (by simp)
  have cube : (X:k[X])^3 ∈ A := Algebra.subset_adjoin (by simp)
  have pw (n : ℕ) : (X:k[X])^(n+2) ∈ A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases z : n=0
      · simpa [z] using sq
      by_cases o : n=1
      · simpa [o] using cube
      rw [show n+2 = ((n-2)+2)+2 by omega,pow_add]
      exact A.mul_mem (ih _ (by omega)) sq
  apply le_antisymm
  · intro p hp
    have zero := (mem_cusp k p).mp hp
    change p ∈ A
    rw [p.as_sum_range_C_mul_X_pow]
    apply A.sum_mem
    intro i _
    cases i with
    | zero => simpa using A.algebraMap_mem (p.coeff 0)
    | succ i =>
      cases i with
      | zero => simp [zero]
      | succ j => exact A.mul_mem (A.algebraMap_mem _) (pw j)
  · apply Algebra.adjoin_le
    intro p hp
    rcases hp with h | h
    · subst p; simp [mem_cusp,coeff_X_pow]
    · have e : p = X^3 := h; subst p; simp [mem_cusp,coeff_X_pow]

#print axioms cusp_eq_adjoin
end CuspModel
