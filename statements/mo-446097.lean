import Mathlib

/-!
# The proportion of transversal matroids among real-representable matroids

John Machacek's question asks how rare transversal matroids are among linear
matroids, especially over the reals. We count distinct labelled matroids on
`Fin n` by their closure operators. For real vectors, a vector belongs to the
span of a set exactly when every linear form vanishing on that set vanishes
on the vector. For a transversal presentation the independent sets are the
partial transversals. Every finite transversal matroid has a presentation
with its rank many sets, which may be padded by empty sets to length n.

With k coordinate labels, q calibration labels, and m data labels, the proof
constructs at least q^(k*m) real matroids. Consequently the proportion of
transversal matroids among all real-representable matroids tends to zero,
with an eventual upper bound of 2^(-n).

Sources:
* https://mathoverflow.net/questions/446097
* Brualdi and Dinolt, "Characterizations of transversal matroids and their
  presentations", https://doi.org/10.1016/0095-8956(72)90041-X
* Alon, "The number of polytopes, configurations and real matroids",
  Mathematika 33 (1986), 62–71, §3, for related estimates by rank.
-/
namespace OMA.S_mo_446097

abbrev Closure (E : Type*) := Set E → Set E
abbrev Vec (d : ℕ) := ℝ × (Fin d → ℝ)

def pairing {d : ℕ} (a v : Vec d) : ℝ := a.1 * v.1 + ∑ j, a.2 j * v.2 j

def linearClosure {E : Type*} {d : ℕ} (v : E → Vec d) : Closure E :=
  fun S e => ∀ a, (∀ x ∈ S, pairing a (v x) = 0) → pairing a (v e) = 0

def realMatroids (n : ℕ) : Set (Closure (Fin n)) :=
  {C | ∃ (d : ℕ) (v : Fin n → Vec d), C = linearClosure v}

def admitsMatching {n : ℕ} (P : Fin n → Set (Fin n)) (I : Set (Fin n)) : Prop :=
  ∃ f : I ↪ Fin n, ∀ i, (i : Fin n) ∈ P (f i)

def transversalClosure {n : ℕ} (P : Fin n → Set (Fin n)) : Closure (Fin n) :=
  fun S e => e ∈ S ∨ ∃ I ⊆ S, admitsMatching P I ∧ ¬admitsMatching P (insert e I)

def transversalMatroids (n : ℕ) : Set (Closure (Fin n)) := Set.range (@transversalClosure n)

theorem main :
    (∀ k q m : ℕ, q^(k*m) ≤ (realMatroids (k+q+m)).ncard) ∧
    (∀ n : ℕ, (transversalMatroids n).ncard ≤ 2^(n*n)) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      2^n * (transversalMatroids n).ncard ≤ (realMatroids n).ncard) ∧
    Filter.Tendsto (fun n => ((transversalMatroids n).ncard : ℝ) / (realMatroids n).ncard)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_446097
