import Mathlib

/-!
# A graph problem with a faster deterministic approximation algorithm

Source: https://mathoverflow.net/questions/246789

The question asks for an example of such a problem in graph theory. The posted
answers give maximum matching and metric travelling salesman examples. Here the
example is diameter on a complete undirected graph with integer metric edge
weights, given by a random-access weight matrix. The triangle inequality makes
each direct edge a shortest path, so the diameter is the largest matrix entry.

Reading one row and keeping its running maximum takes linear time and gives a
factor-two approximation. The row estimate also appears in Allan Borodin's
CSC373 notes, Week 12, “Estimating the diameter in a finite metric space.”
https://www.cs.toronto.edu/~bor/373f17/docs/W12.pdf

For the exact problem, a deterministic decision tree may choose each matrix
entry adaptively from the values already seen. Even on the unit metric, it must
inspect at least one entry for each unordered pair of distinct vertices.
The costs count matrix reads, with unit-cost weight comparisons for the row scan.
-/

namespace OMA.S_mo_246789

abbrev Weights (n : ℕ) := Fin n → Fin n → ℕ

structure IsMetric {n : ℕ} (w : Weights n) : Prop where
  diag : ∀ i, w i i = 0
  symm : ∀ i j, w i j = w j i
  pos : ∀ i j, i ≠ j → 0 < w i j
  triangle : ∀ i j k, w i k ≤ w i j + w j k

def diameter {n : ℕ} (w : Weights n) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup (w i)

inductive Algorithm (n : ℕ) where
  | output (v : ℕ)
  | read (i j : Fin n) (next : ℕ → Algorithm n)

def result {n : ℕ} (w : Weights n) : Algorithm n → ℕ
  | .output v => v
  | .read i j next => result w (next (w i j))

def edge {n : ℕ} (i j : Fin n) := (min i j, max i j)

def queries {n : ℕ} (w : Weights n) : Algorithm n → List (Fin n × Fin n)
  | .output _ => []
  | .read i j next => edge i j :: queries w (next (w i j))

def scan {n : ℕ} (i : Fin n) : List (Fin n) → ℕ → Algorithm n
  | [], acc => .output acc
  | j :: rest, acc => .read i j (fun v => scan i rest (max acc v))

def oneRow {n : ℕ} (i : Fin n) : Algorithm n := scan i (List.finRange n) 0

def unitWeights (n : ℕ) : Weights n := fun i j => if i = j then 0 else 1

theorem main : ∀ (n : ℕ) (center : Fin n),
    (∀ w : Weights n, IsMetric w →
      (queries w (oneRow center)).length = n ∧
      result w (oneRow center) ≤ diameter w ∧
      diameter w ≤ 2 * result w (oneRow center)) ∧
    (∀ A : Algorithm n, (∀ w : Weights n, IsMetric w → result w A = diameter w) →
      n.choose 2 ≤ (queries (unitWeights n) A).length) := by
  sorry

end OMA.S_mo_246789
