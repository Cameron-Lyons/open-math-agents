import Mathlib

/-!
# Expected optimal Euclidean matching cost for two samples from the unit square

Source: https://mathoverflow.net/questions/317717

There are N independent uniform riders and N independent uniform vehicles. Their four
scalar coordinates per pair have Lebesgue measure on the unit cube, of volume one.
The complex norm represents ordinary Euclidean length in the plane. The cost is the
minimum sum of lengths over all bijections; in particular lengths are not squared.

For a mesh of M squares along each side, evaluate the same assignment problem on
every pair of grid samples at lower-left corners, and take the arithmetic mean.
The stated deterministic error bound yields the expectation to arbitrary precision
for each finite N without a stochastic or asymptotic assumption. Compare Bobkov
and Ledoux, “A simple Fourier analytic proof of the AKT optimal matching theorem”
(https://doi.org/10.1214/20-AAP1656), for estimates as the sample size grows.
-/

namespace OMA.S_mo_317717

open MeasureTheory Set

abbrev Coord (n : ℕ) := Fin n × Fin 4
abbrev Sample (n : ℕ) := Coord n → ℝ

def vehicle {n : ℕ} (x : Sample n) (i : Fin n) : ℂ := ⟨x (i,0), x (i,1)⟩
def rider {n : ℕ} (x : Sample n) (i : Fin n) : ℂ := ⟨x (i,2), x (i,3)⟩

noncomputable def route {n : ℕ} (x : Sample n) (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ‖vehicle x (p i) - rider x i‖

noncomputable def cost {n : ℕ} (x : Sample n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (route x)

def cube (n : ℕ) : Set (Sample n) := pi univ fun _ => Ico 0 1

noncomputable def expected (n : ℕ) : ℝ := ∫ x in cube n, cost x

noncomputable def corner {n m : ℕ} (a : Coord n → Fin m) : Sample n :=
  fun j => ((a j).val : ℝ) / m

noncomputable def gridMean (n m : ℕ) : ℝ :=
  (∑ a : Coord n → Fin m, cost (corner a)) / (m : ℝ) ^ (4 * n)

theorem main : ∀ n m : ℕ, 0 < m →
    |expected n - gridMean n m| ≤ 4 * n / m := by
  sorry

end OMA.S_mo_317717
