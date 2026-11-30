import Mathlib

/-! A rank-four obstruction to factoring the quantum Schubert generating element
in the ordinary nilCoxeter algebra. We specialize x=(a,b,0,0), q=(1,0,0).

In the quantum double longest polynomial, the three tridiagonal determinants
are -y₁((a-y₁)(b-y₁)+1), (a-y₂)(b-y₂)+1, and a-y₃. We recover the single
polynomials by negative divided differences in the y's and evaluation at zero.
Our permutations and variable positions in the lists below are zero-based.

The finite right weak-order interval from 1234 to 2431 is a subquotient of the
right regular nilCoxeter module. Any length-increasing path leaving this interval
cannot return. Right multiplication by Σ Q_w u_w on the quotient has entry
Q_(u⁻¹v) from u to v if lengths add, and zero otherwise. -/
namespace QuantumRows
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def inversions : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + inversions xs

def states : List (List ℕ) :=
  [[0,1,2,3],[0,1,3,2],[1,0,2,3],[1,0,3,2],
   [1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0]]

def relative (u v : List ℕ) : List ℕ := v.map (fun j => u.idxOf j)

/-- Reflect consecutive values to increase length back to 4321. In reverse
order these reflections descend from 4321 to the requested permutation. -/
def reflections : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n+1, w =>
    match (List.range 3).find? (fun i => w.idxOf i < w.idxOf (i+1)) with
    | none => []
    | some i =>
      let s := w.map fun j => if j=i then i+1 else if j=i+1 then i else j
      reflections n s ++ [i]

/-- Constant coefficient after applying the specified sequence of
negative divided differences to the monomial with exponent vector m. -/
def dividedConstant : List ℕ → List ℕ → ℤ
  | [], m => if m.all (· == 0) then 1 else 0
  | i :: tail, m =>
    let a := m.getD i 0
    let b := m.getD (i+1) 0
    let terms := (List.range (max a b - min a b)).map fun j =>
      let k := min a b + j
      dividedConstant tail ((m.set i k).set (i+1) (a+b-1-k))
    if a < b then terms.sum else -terms.sum

def quantum (a b : ℤ) (w : List ℕ) : ℤ :=
  let c₁ := [0, -(a*b+1), a+b, -1]
  let c₂ := [a*b+1, -(a+b), 1]
  let c₃ := [a,-1]
  let word := reflections 6 w
  ((List.range 4).map fun i => ((List.range 3).map fun j =>
    ((List.range 2).map fun k =>
      c₁.getD i 0 * c₂.getD j 0 * c₃.getD k 0 * dividedConstant word [i,j,k,0]).sum).sum).sum

def entries (a b : ℤ) : List (List ℤ) :=
  states.map fun u => states.map fun v =>
    let d := relative u v
    if inversions u + inversions d = inversions v then quantum a b d else 0

abbrev M := Matrix (Fin 8) (Fin 8) ℤ
def matrixOf (rows : List (List ℤ)) : M := fun i j => (rows.getD i.val []).getD j.val 0
def Q (a b : ℤ) : M := matrixOf (entries a b)

private def t00 : List (List ℤ) := [
  [1,0,0,0,1,0,0,0],
  [0,1,0,0,0,0,1,0],
  [0,0,1,0,0,1,-1,0],
  [0,0,0,1,0,0,0,1],
  [0,0,0,0,1,0,0,-1],
  [0,0,0,0,0,1,0,0],
  [0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,1]]
private theorem v00 : entries 0 0 = t00 := by decide +kernel

private def t01 : List (List ℤ) := [
  [1,1,0,0,1,0,1,0],
  [0,1,0,0,0,0,1,0],
  [0,0,1,1,1,1,0,1],
  [0,0,0,1,0,0,1,1],
  [0,0,0,0,1,1,0,0],
  [0,0,0,0,0,1,0,1],
  [0,0,0,0,0,0,1,1],
  [0,0,0,0,0,0,0,1]]
private theorem v01 : entries 0 1 = t01 := by decide +kernel

private def t10 : List (List ℤ) := [
  [1,1,1,1,1,0,1,0],
  [0,1,0,1,0,0,1,0],
  [0,0,1,1,1,1,0,1],
  [0,0,0,1,0,0,1,1],
  [0,0,0,0,1,1,0,0],
  [0,0,0,0,0,1,0,1],
  [0,0,0,0,0,0,1,1],
  [0,0,0,0,0,0,0,1]]
private theorem v10 : entries 1 0 = t10 := by decide +kernel

private def t11 : List (List ℤ) := [
  [1,2,1,2,2,0,4,0],
  [0,1,0,1,0,0,2,0],
  [0,0,1,2,2,2,2,4],
  [0,0,0,1,0,0,2,2],
  [0,0,0,0,1,2,0,2],
  [0,0,0,0,0,1,0,2],
  [0,0,0,0,0,0,1,2],
  [0,0,0,0,0,0,0,1]]
private theorem v11 : entries 1 1 = t11 := by decide +kernel

private def tInv : List (List ℤ) := [
  [1,0,0,0,-1,0,0,-1],
  [0,1,0,0,0,0,-1,0],
  [0,0,1,0,0,-1,1,0],
  [0,0,0,1,0,0,0,-1],
  [0,0,0,0,1,0,0,1],
  [0,0,0,0,0,1,0,0],
  [0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,1]]

private def invBase := matrixOf tInv

private theorem left_inverse : invBase * Q 0 0 = 1 := by
  simp only [Q,v00,invBase]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, matrixOf,t00,tInv, Matrix.one_apply]

private theorem failed_entry :
    (Q 1 0 * invBase * Q 0 1) 0 7 ≠ Q 1 1 0 7 := by
  rw [Q,v10,Q,v01,Q,v11]
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, invBase,matrixOf,t10,t01,t11,tInv]

/-- Even arbitrary integer matrices on this nilCoxeter interval cannot
factor the matrix of the generating element by the two individual rows. -/
theorem no_row_factors :
    ¬ ∃ F G : ℤ → M, ∀ a b : ℤ, Q a b = F a * G b := by
  rintro ⟨F,G,fac⟩
  have hl : (invBase * F 0) * G 0 = 1 := by
    rw [mul_assoc,←fac,left_inverse]
  have hr : G 0 * (invBase * F 0) = 1 := mul_eq_one_comm.mp hl
  have rect : Q 1 0 * invBase * Q 0 1 = Q 1 1 := by
    rw [fac,fac,fac]
    calc
      _ = F 1 * (G 0 * (invBase * F 0)) * G 1 := by simp only [mul_assoc]
      _ = _ := by rw [hr,mul_one]
  exact failed_entry (congrArg (fun m : M => m 0 7) rect)

#print axioms no_row_factors
end QuantumRows
