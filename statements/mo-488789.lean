import Mathlib

/-!
# An exactly sharp probabilistic construction for monochromatic triangles

Source: https://mathoverflow.net/questions/488789

The extremum is taken over all red/blue colorings of the edges of a complete
graph of even order n = 2m. Split the vertices into labeled pairs. For each pair
of distinct vertex pairs, flip an independent fair coin to choose which of the
two perfect matchings between them is red. Inside each pair use another fair
coin to color its edge. Every outcome attains the exact minimum n(n-2)(n-4)/24
of monochromatic triangles, including both terms below the leading cubic term.
The extremal count is due to A. W. Goodman, “On Sets of Acquaintances and
Strangers at any Party,” American Mathematical Monthly 66 (1959), 778–783,
https://doi.org/10.1080/00029890.1959.11989408.

Signs encode the two edge colors, with zero on the diagonal. Each unordered
monochromatic triangle has six orderings. The theorem is pointwise in the coin
outcomes, so the uniform construction attains the bound with probability one.
-/

namespace OMA.S_mo_488789

abbrev Vertex (m : ℕ) := Fin m × Fin 2
abbrev Edges (m : ℕ) := Vertex m → Vertex m → ℤ

structure Coloring {m : ℕ} (c : Edges m) : Prop where
  diag : ∀ i, c i i = 0
  symm : ∀ i j, c i j = c j i
  sign : ∀ i j, i ≠ j → c i j = 1 ∨ c i j = -1

def triangle {m : ℕ} (c : Edges m) (i j k : Vertex m) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ c i j = c j k ∧ c j k = c k i then 1 else 0

def orderedMono {m : ℕ} (c : Edges m) : ℤ := ∑ i, ∑ j, ∑ k, triangle c i j k

def coinColor {m : ℕ} (bits : Fin m → Fin m → Bool) (x y : Vertex m) : ℤ :=
  if x = y then 0 else
    let s : ℤ := if bits (min x.1 y.1) (max x.1 y.1) then 1 else -1
    if x.2 = y.2 then s else -s

theorem main : ∀ m : ℕ, let n : ℤ := 2 * m
    (∀ c : Edges m, Coloring c → n * (n - 2) * (n - 4) ≤ 4 * orderedMono c) ∧
    (∀ bits : Fin m → Fin m → Bool, Coloring (coinColor bits) ∧
      4 * orderedMono (coinColor bits) = n * (n - 2) * (n - 4)) := by
  sorry

end OMA.S_mo_488789
