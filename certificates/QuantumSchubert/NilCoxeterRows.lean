import RowObstruction

/-! The usual type-A₃ nilCoxeter coefficient product, restricted to the right
weak-order interval [1234,2431]. The interval calculation is checked for all
coefficients, so no regular-representation or subquotient claim is assumed. -/
namespace QuantumRows
open Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Word := List ℕ
abbrev Coeffs := Word → ℤ

def prefixes (u v : Word) : Prop :=
  inversions u + inversions (relative u v) = inversions v
instance (u v : Word) : Decidable (prefixes u v) := inferInstanceAs (Decidable (_ = _))

def splits (w : Word) : List (Word × Word) :=
  ([0,1,2,3] : List ℕ).permutations'.filterMap fun u =>
    if prefixes u w then some (u,relative u w) else none

def weight (f g : Coeffs) (uv : Word × Word) : ℤ := f uv.1 * g uv.2

/-- For a permutation w, sum f(u)g(v) over uv=w with additive Coxeter
length. Coefficients at nonpermutations are never used in this formula. -/
def nilMul (f g : Coeffs) (w : Word) : ℤ := ((splits w).map (weight f g)).sum

def entry (f : Coeffs) (u v : Word) : ℤ := if prefixes u v then f (relative u v) else 0
def state (i : Fin 8) := states.getD i.val []
def repr (f : Coeffs) : M := fun i j => entry f (state i) (state j)

private def direct (u v : Word) : List (Word × Word) :=
  if prefixes u v then splits (relative u v) else []

private def paths (u v : Word) (ss : List Word) := ss.filterMap fun t =>
  if prefixes u t ∧ prefixes t v then some (relative u t,relative t v) else none

private theorem same_splits : ∀ i j : Fin 8,
    (direct (state i) (state j)).Perm (paths (state i) (state j) states) := by decide +kernel

private theorem sum_direct (f g : Coeffs) (u v : Word) :
    entry (nilMul f g) u v = ((direct u v).map (weight f g)).sum := by
  unfold direct entry
  split <;> simp [nilMul]

private theorem sum_paths (f g : Coeffs) (u v : Word) (ss : List Word) :
    ((paths u v ss).map (weight f g)).sum =
      (ss.map fun t => entry f u t * entry g t v).sum := by
  induction ss with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : prefixes u t <;> by_cases k : prefixes t v <;>
      simp [paths,h,k,entry,weight] at ih ⊢ <;> exact ih

theorem repr_mul (f g : Coeffs) : repr (nilMul f g) = repr f * repr g := by
  ext i j
  change entry (nilMul f g) (state i) (state j) = _
  rw [sum_direct,((same_splits i j).map (weight f g)).sum_eq,sum_paths, Matrix.mul_apply]
  simp only [Fin.sum_univ_succ]
  simp [states,repr,state]

theorem matrix_of_quantum (a b : ℤ) : repr (quantum a b) = Q a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- No two families of ordinary nilCoxeter elements depending separately on
x₁ and x₂ have the required quantum Schubert coefficients, already after
x₃=0 and (q₁,q₂,q₃)=(1,0,0). Only coefficient equalities at permutations
are assumed. A third row specialized at zero can be absorbed in the second. -/
theorem no_nilcoxeter_rows :
    ¬ ∃ F G : ℤ → Coeffs, ∀ (a b : ℤ) (w : Word), w.Perm [0,1,2,3] →
      quantum a b w = nilMul (F a) (G b) w := by
  rintro ⟨F,G,h⟩
  apply no_row_factors
  refine ⟨fun a => repr (F a), fun b => repr (G b),fun a b => ?_⟩
  rw [←matrix_of_quantum,←repr_mul]
  have valid : ∀ i j : Fin 8, (relative (state i) (state j)).Perm [0,1,2,3] := by decide +kernel
  ext i j
  unfold repr entry
  split
  · exact h a b _ (valid i j)
  · rfl

#print axioms repr_mul
#print axioms no_nilcoxeter_rows
end QuantumRows
