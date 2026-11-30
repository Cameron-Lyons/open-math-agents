import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Convert

/-! A semisimple unramified GL(n) Weil parameter is determined by its Euler
polynomial det(1 - T F), where F acts by Frobenius. Semisimple here has its
complex-matrix meaning: conjugate to a diagonal matrix of nonzero eigenvalues. -/

namespace UnramifiedGL
open Matrix Polynomial
noncomputable section

variable {n : ℕ}
abbrev ComplexGL (n : ℕ) := (Matrix (Fin n) (Fin n) ℂ)ˣ

def diagonalParameter (a : Fin n → ℂˣ) : ComplexGL n where
  val := diagonal fun i => (a i : ℂ)
  inv := diagonal fun i => ((a i)⁻¹ : ℂˣ)
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

def diagonalizable (A : ComplexGL n) := ∃ a : Fin n → ℂˣ, IsConj A (diagonalParameter a)

theorem charpolyOfConj {A B : ComplexGL n} (h : IsConj A B) :
    A.val.charpoly = B.val.charpoly := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp h
  simp [Units.val_mul, Matrix.coe_units_inv]

private theorem diagRoots (a : Fin n → ℂˣ) :
    (diagonalParameter a).val.charpoly.roots = Finset.univ.val.map (fun i => (a i : ℂ)) := by
  rw [show (diagonalParameter a).val = diagonal (fun i => (a i : ℂ)) from rfl, charpoly_diagonal]
  convert roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => (a i : ℂ))) using 1
  simp [Finset.prod, Function.comp_def]

private theorem fiberCount (a : Fin n → ℂˣ) (z : ℂ) :
    (Finset.univ.val.map (fun i => (a i : ℂ))).count z =
      Fintype.card {i // (a i : ℂ) = z} := by
  classical
  rw [Multiset.count_map, Fintype.card_subtype]
  simp [Finset.card, Finset.filter_val, eq_comm]

def permUnit (e : Equiv.Perm (Fin n)) : ComplexGL n where
  val := e.permMatrix ℂ
  inv := (e⁻¹).permMatrix ℂ
  val_inv := by rw [← Matrix.permMatrix_mul]; simp
  inv_val := by rw [← Matrix.permMatrix_mul]; simp

private theorem diagConj {a b : Fin n → ℂˣ} (e : Equiv.Perm (Fin n))
    (h : ∀ i, (a (e i) : ℂ) = (b i : ℂ)) : IsConj (diagonalParameter a) (diagonalParameter b) := by
  apply isConj_iff.mpr
  refine ⟨permUnit e, Units.ext ?_⟩
  change e.toPEquiv.toMatrix * diagonal (fun i => (a i : ℂ)) *
    e.symm.toPEquiv.toMatrix = diagonal (fun i => (b i : ℂ))
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  by_cases hij : i = j
  · subst j; simpa using h i
  · simp [hij]

/-- The standard Euler polynomial is a complete invariant on semisimple
conjugacy classes, including eigenvalues of arbitrary multiplicity. -/
theorem euler_eq_iff {A B : ComplexGL n} (hA : diagonalizable A) (hB : diagonalizable B) :
    A.val.charpolyRev = B.val.charpolyRev ↔ IsConj A B := by
  constructor
  · intro h
    rw [← reverse_charpoly, ← reverse_charpoly, Polynomial.reverse, Polynomial.reverse,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at h
    have he := congrArg (Polynomial.reflect (Fintype.card (Fin n))) h
    simp only [Polynomial.reflect_reflect] at he
    obtain ⟨a,ha⟩ := hA
    obtain ⟨b,hb⟩ := hB
    rw [charpolyOfConj ha, charpolyOfConj hb] at he
    have hr := congrArg Polynomial.roots he
    rw [diagRoots, diagRoots] at hr
    classical
    let fibres (z : ℂ) : {i // (a i : ℂ) = z} ≃ {i // (b i : ℂ) = z} :=
      Fintype.equivOfCardEq (by rw [← fiberCount, ← fiberCount, hr])
    let e := Equiv.ofFiberEquiv fibres
    have hpoint (i : Fin n) : (a (e.symm i) : ℂ) = (b i : ℂ) := by
      have hf (j : Fin n) : (b (e j) : ℂ) = (a j : ℂ) := Equiv.ofFiberEquiv_map fibres j
      rw [← hf, e.apply_symm_apply]
    exact ha.trans ((diagConj e.symm hpoint).trans hb.symm)
  · intro h
    rw [← reverse_charpoly, ← reverse_charpoly, charpolyOfConj h]

/-- The unramified Weil quotient is infinite cyclic, with generator
corresponding to geometric Frobenius in our convention. -/
abbrev WeilQuot := Multiplicative ℤ

def geomFrob : WeilQuot := Multiplicative.ofAdd 1

theorem quotient_generated (x : WeilQuot) : geomFrob ^ x.toAdd = x := by
  apply Multiplicative.toAdd.injective
  simp [geomFrob]

/-- An equality of local Euler factors determines a single change of basis
intertwining every element of the unramified Weil quotient. -/
theorem parameterConjugacy (φ ψ : WeilQuot →* ComplexGL n)
    (hφ : diagonalizable (φ geomFrob)) (hψ : diagonalizable (ψ geomFrob)) :
    (φ geomFrob).val.charpolyRev = (ψ geomFrob).val.charpolyRev ↔
      ∃ c : ComplexGL n, ∀ x, c * φ x * c⁻¹ = ψ x := by
  rw [euler_eq_iff hφ hψ, isConj_iff]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c, fun x => ?_⟩
    have he : (MulAut.conj c).toMonoidHom.comp φ = ψ := by
      apply MonoidHom.ext
      intro t
      calc
        _ = ((MulAut.conj c).toMonoidHom.comp φ) (geomFrob ^ t.toAdd) := by rw [quotient_generated]
        _ = ψ geomFrob ^ t.toAdd := by rw [map_zpow]; exact congrArg (· ^ t.toAdd) hc
        _ = ψ t := by rw [← map_zpow, quotient_generated]
    exact DFunLike.congr_fun he x
  · exact fun ⟨c,h⟩ => ⟨c,h geomFrob⟩

#print axioms euler_eq_iff
#print axioms parameterConjugacy
end
end UnramifiedGL
