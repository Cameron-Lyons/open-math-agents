import OMAStatements.S_mo_361610
import Mathlib

/-!
Source: https://mathoverflow.net/questions/361610

The common basis changes preserve the Frobenius products of the slices, and
conjugate the other two Gram matrices independently. Apply the real spectral
theorem to those two symmetric matrices. To describe all remaining changes
starting from a core, write the conjugation equation as E U = U D. When D and E
are diagonal this equation reads entry by entry, and yields the support test.
-/

open OMA.S_mo_361610 Matrix
open scoped Matrix

private theorem adj_cancel {n m : ℕ} (U : Ortho n) (M : Matrix (Fin n) (Fin m) ℝ) :
    U.valᴴ * (U.val * M) = M := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem cross {a b c : ℕ} (A : Tensor a b c) (U : Ortho b) (V : Ortho c)
    (i j : Fin a) :
    change A U V i * (change A U V j)ᴴ = U.val * (A i * (A j)ᴴ) * U.valᴴ := by
  simp only [change, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, adj_cancel]

private theorem covariance {a b c : ℕ} (A : Tensor a b c) (U : Ortho b) (V : Ortho c) :
    firstGram (change A U V) = firstGram A ∧
    rowGram (change A U V) = U.val * rowGram A * U.valᴴ ∧
    colGram (change A U V) = V.val * colGram A * V.valᴴ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change ((change A U V i) * (change A U V j)ᴴ).trace = _
    rw [cross, Matrix.trace_mul_cycle]
    have h : U.valᴴ * U.val = 1 := U.property.1
    simp only [h, Matrix.one_mul, firstGram]
  · simp only [rowGram, cross, Matrix.mul_sum, Matrix.sum_mul]
  · simp only [colGram, change, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, adj_cancel]

private theorem find_basis {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (h : D.IsHermitian) :
    ∃ U : Ortho n, diagonalizes U D := by
  refine ⟨star h.eigenvectorUnitary, ?_⟩
  change (Unitary.conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) D).IsDiag
  rw [h.conjStarAlgAut_star_eigenvectorUnitary]
  exact Matrix.isDiag_diagonal _

private theorem diagonal_conjugation {n : ℕ} (U : Ortho n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hd : D.IsDiag) : diagonalizes U D ↔ mixesEqualWeights U D.diag := by
  let E := U.val * D * U.valᴴ
  have ut : U.valᴴ * U.val = 1 := U.property.1
  have tu : U.val * U.valᴴ = 1 := U.property.2
  have intertwine : E * U.val = U.val * D := by
    simp only [E, Matrix.mul_assoc, ut, Matrix.mul_one]
  constructor
  · intro h
    change E.IsDiag at h
    refine ⟨E.diag, ?_⟩
    intro i j hij
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) intertwine
    conv_lhs at eq => rw [← h.diagonal_diag]
    conv_rhs at eq => rw [← hd.diagonal_diag]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at eq
    exact mul_right_cancel₀ hij (by simpa only [mul_comm (U.val i j)] using eq.symm)
  · rintro ⟨v, hv⟩
    have eq : diagonal v * U.val = U.val * D := by
      rw [← hd.diagonal_diag]
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : U.val i j = 0
      · simp [hij]
      · rw [hv i j hij, mul_comm]
    have Ediag : E = diagonal v := by
      change U.val * D * U.valᴴ = diagonal v
      rw [← eq, Matrix.mul_assoc, tu, Matrix.mul_one]
    change E.IsDiag
    rw [Ediag]
    exact Matrix.isDiag_diagonal _

theorem OMA.solution : type_of% @OMA.S_mo_361610.main := by
  intro a b c A
  have change_iff (U : Ortho b) (V : Ortho c) : AllOrthogonal (change A U V) ↔
      (firstGram A).IsDiag ∧ diagonalizes U (rowGram A) ∧ diagonalizes V (colGram A) := by
    obtain ⟨h₁,h₂,h₃⟩ := covariance A U V
    simp only [AllOrthogonal, h₁, h₂, h₃, diagonalizes]
  refine ⟨?_, change_iff, ?_⟩
  · intro hf
    have hr : (rowGram A).IsHermitian := by
      simp only [Matrix.IsHermitian, rowGram, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hc : (colGram A).IsHermitian := by
      simp only [Matrix.IsHermitian, colGram, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    obtain ⟨U, hu⟩ := find_basis hr
    obtain ⟨V, hv⟩ := find_basis hc
    exact ⟨U, V, (change_iff U V).mpr ⟨hf, hu, hv⟩⟩
  · rintro ⟨hf, hr, hc⟩ U V
    rw [change_iff, diagonal_conjugation U _ hr, diagonal_conjugation V _ hc]
    simp [hf]
