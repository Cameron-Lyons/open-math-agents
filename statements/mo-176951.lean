import Mathlib

/-!
# Number of matrices with bounded determinant

Source: g1a, https://mathoverflow.net/questions/176951
Credit: @Cameron-Lyons

The question asks for an upper bound on the number of integer matrices
of order `k` with entries in `[-B,B]` and determinant strictly above `C`.
The bound below uses any integer radius `t ≤ B` with `k! t^k ≤ C`.
Negating one row pairs positive and negative determinants outside this inner box.
-/

namespace OMA.S_mo_176951

/-- Integer matrices of order `k` whose entries have absolute value at most `r`. -/
noncomputable def matrixBox (k r : ℕ) : Finset (Matrix (Fin k) (Fin k) ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

theorem main : ∀ k B C : ℕ, 0 < k → 0 < B → B < C →
    ∀ t ≤ B, k.factorial * t ^ k ≤ C →
    2 * ((matrixBox k B).filter fun M => (C : ℤ) < M.det).card ≤
      (2 * B + 1) ^ (k * k) - (2 * t + 1) ^ (k * k) := by
  sorry

end OMA.S_mo_176951
