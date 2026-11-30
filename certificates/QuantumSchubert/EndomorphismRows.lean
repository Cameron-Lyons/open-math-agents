import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Defs

/-! A basis change constructs arbitrary endomorphism row factors. In the
application, b is the ordinary Schubert basis of the staircase polynomial
module over ℤ[q] (Fomin–Gelfand–Postnikov, Proposition 3.4), D is the quantum
family, and eval is polynomial evaluation. A depends only on the last row
variable. C has no row-variable dependence. -/
namespace EndomorphismRows
open Matrix Module
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype ι] [DecidableEq ι]

noncomputable def change (b : Basis ι R V) (D : ι → V) : Matrix ι ι R :=
  fun i j => b.repr (D j) i

omit [DecidableEq ι] in
theorem coordinates (b : Basis ι R V) (D : ι → V) (eval : V →ₗ[R] R) :
    vecMul (fun i => eval (b i)) (change b D) = fun j => eval (D j) := by
  funext j
  have h := congrArg eval (b.sum_repr (D j))
  rw [map_sum] at h
  simpa only [vecMul_apply_eq_sum,change,map_smul,smul_eq_mul,mul_comm] using h

/-- If the ordinary rows produce the ordinary Schubert coefficient vector,
multiplying the last row matrix by the basis change produces the target
coefficient vector at every evaluation point. -/
theorem rows (b : Basis ι R V) (D : ι → V) (eval : V →ₗ[R] R) (initial : ι → R)
    (earlier : List (Matrix ι ι R)) (last : Matrix ι ι R)
    (ordinary : vecMul initial (earlier.prod * last) = fun i => eval (b i)) :
    vecMul initial (earlier.prod * (last * change b D)) = fun j => eval (D j) := by
  rw [←mul_assoc,←vecMul_vecMul,ordinary,coordinates]

omit [Fintype ι] in
@[simp] theorem change_self (b : Basis ι R V) : change b b = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [change]
  · simp [change,h]

#print axioms rows
end EndomorphismRows
