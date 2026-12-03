import Mathlib

/-!
# A parametrization and change-of-basis criterion for all-orthogonal real 3-tensors

Source: https://mathoverflow.net/questions/361610

The question explicitly asks for a characterization in three modes. Regard the
first-mode slices as a list of real matrices. Start with any Frobenius-orthogonal
list. Simultaneously changing their row and column coordinates by two independent
orthogonal matrices gives an all-orthogonal core exactly when the two changes
diagonalize the respective sums of slice Gram matrices. Such choices always
exist. This parametrizes every all-orthogonal core, since a core itself is an
admissible list with identity coordinate changes.

For a core already in all-orthogonal coordinates, a row of either basis-change
matrix can mix input coordinates exactly within a single level set of the
corresponding slice weights. This criterion allows repeated and zero weights.
The mode Gram matrices and slice weights are those of L. De Lathauwer,
B. De Moor and J. Vandewalle, “A multilinear singular value decomposition,”
SIAM J. Matrix Anal. Appl. 21 (2000), Theorem 2.
-/

namespace OMA.S_mo_361610

open Matrix
open scoped Matrix

abbrev Tensor (a b c : ℕ) := Fin a → Matrix (Fin b) (Fin c) ℝ
abbrev Ortho (n : ℕ) := Matrix.unitaryGroup (Fin n) ℝ

def firstGram {a b c} (A : Tensor a b c) : Matrix (Fin a) (Fin a) ℝ :=
  fun i j => (A i * (A j)ᴴ).trace

def rowGram {a b c} (A : Tensor a b c) : Matrix (Fin b) (Fin b) ℝ :=
  ∑ i, A i * (A i)ᴴ

def colGram {a b c} (A : Tensor a b c) : Matrix (Fin c) (Fin c) ℝ :=
  ∑ i, (A i)ᴴ * A i

def AllOrthogonal {a b c} (A : Tensor a b c) : Prop :=
  (firstGram A).IsDiag ∧ (rowGram A).IsDiag ∧ (colGram A).IsDiag

def change {a b c} (A : Tensor a b c) (U : Ortho b) (V : Ortho c) : Tensor a b c :=
  fun i => U.val * A i * V.valᴴ

def diagonalizes {n} (U : Ortho n) (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (U.val * D * U.valᴴ).IsDiag

def mixesEqualWeights {n} (U : Ortho n) (w : Fin n → ℝ) : Prop :=
  ∃ v : Fin n → ℝ, ∀ i j, U.val i j ≠ 0 → w j = v i

theorem main : ∀ (a b c : ℕ) (A : Tensor a b c),
    ((firstGram A).IsDiag → ∃ (U : Ortho b) (V : Ortho c), AllOrthogonal (change A U V)) ∧
    (∀ (U : Ortho b) (V : Ortho c), AllOrthogonal (change A U V) ↔
      (firstGram A).IsDiag ∧ diagonalizes U (rowGram A) ∧ diagonalizes V (colGram A)) ∧
    (AllOrthogonal A → ∀ (U : Ortho b) (V : Ortho c), AllOrthogonal (change A U V) ↔
      mixesEqualWeights U (rowGram A).diag ∧ mixesEqualWeights V (colGram A).diag) := by
  sorry

end OMA.S_mo_361610
