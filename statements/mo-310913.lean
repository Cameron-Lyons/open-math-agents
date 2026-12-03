import Mathlib

/-! dohmatob, MathOverflow question 310913, https://mathoverflow.net/questions/310913.
Lean formalization and proof contributed by @Cameron-Lyons. -/

namespace OMA.S_mo_310913
open Finset
open scoped Classical
noncomputable section

/-- A constraint reads `0 ≤ offset + rate * t + ∑ i, coeff i * x i`, for cost budget `t`. -/
structure Row (d : ℕ) where
  coeff : Fin d → ℝ
  offset : ℝ
  rate : ℝ

def tail {d} (p : Row (d + 1)) : Row d :=
  ⟨fun i ↦ p.coeff i.succ, p.offset, p.rate⟩

def combine {d} (p q : Row (d + 1)) : Row d :=
  ⟨fun i ↦ p.coeff 0 * q.coeff i.succ - q.coeff 0 * p.coeff i.succ,
   p.coeff 0 * q.offset - q.coeff 0 * p.offset,
   p.coeff 0 * q.rate - q.coeff 0 * p.rate⟩

/-- Fourier–Motzkin elimination of one nonnegative transport entry. -/
def project {d} (R : Finset (Row (d+1))) : Finset (Row d) :=
  ((R.filter fun q ↦ q.coeff 0 ≤ 0).image tail) ∪
  (R.filter fun p ↦ 0 < p.coeff 0).biUnion fun p ↦
    (R.filter fun q ↦ q.coeff 0 < 0).image (combine p)

def eliminate : (d : ℕ) → Finset (Row d) → Finset (Row 0)
  | 0, R => R
  | d+1, R => eliminate d (project R)

abbrev Cell (n : ℕ) := Fin n × Fin n

/-- The two signs encode both directions of each marginal equality. -/
def rows (n : ℕ) (c : Cell n → ℝ) (v : Fin n → ℝ) : Finset (Row (n*n)) :=
  let cell := (finProdFinEquiv.symm : Fin (n*n) ≃ Cell n)
  let row (i : Fin n) (s : ℝ) : Row (n*n) :=
    ⟨fun k ↦ if (cell k).1 = i then s else 0, -s / n, 0⟩
  let col (j : Fin n) (s : ℝ) : Row (n*n) :=
    ⟨fun k ↦ if (cell k).2 = j then s else 0, -s * v j, 0⟩
  insert ⟨fun k ↦ -c (cell k), 0, 1⟩
    (univ.biUnion fun i ↦ {row i 1, row i (-1), col i 1, col i (-1)})

/-- For fixed support size this is a finite piecewise-rational expression in the costs and
marginals. Eliminating all transport entries leaves lower bounds on the scalar budget.
Their maximum gives the cost. A zero slope contributes zero. -/
def formula (n : ℕ) (c : Cell n → ℝ) (v : Fin n → ℝ) : ℝ :=
  let bounds := insert 0 ((eliminate (n*n) (rows n c v)).image fun p ↦ -p.offset / p.rate)
  bounds.max' (by simp [bounds])

/-- The formula equals the discrete 1-Wasserstein distance, characterized by the least
budget permitting a coupling. The result holds for any nonnegative cost matrix. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (c : Cell n → ℝ) (v : Fin n → ℝ),
    (∀ e, 0 ≤ c e) → (∀ j, 0 ≤ v j) → (∑ j, v j) = 1 → ∀ t : ℝ,
    formula n c v ≤ t ↔ ∃ x : Cell n → ℝ, (∀ e, 0 ≤ x e) ∧
      (∀ i, ∑ j, x (i,j) = 1 / n) ∧ (∀ j, ∑ i, x (i,j) = v j) ∧
      (∑ e, c e * x e) ≤ t := by
  sorry

end
end OMA.S_mo_310913
