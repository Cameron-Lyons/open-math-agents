import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Exact level-32 Manin-symbol cancellation at the translated cusps
1/8 - j/17, weighted by the quadratic character of j modulo 17. -/
namespace CentralManin34

def cusp (a c : ℤ) : Option ℚ :=
  if c = 0 then none else some ((a:ℚ)/(c:ℚ))

/-- Two unimodular edges with proportional bottom rows modulo 32 differ by
an element of Γ₀(32). This is the only invariance required of the values P. -/
def InvariantDifferences (P : Option ℚ → ℂ) : Prop :=
  ∀ a b c d A B C D : ℤ, a*d-b*c=1 → A*D-B*C=1 → 32∣c*D-d*C →
    P (cusp a c)-P (cusp b d)=P (cusp A C)-P (cusp B D)

def translateCusp (j : ℕ) : Option ℚ := some (1/8 - (j:ℚ)/17)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem cancellation (P : Option ℚ → ℂ) (h : InvariantDifferences P) :
    ∑ j ∈ Finset.Icc (1:ℕ) 16, (jacobiSym (j:ℤ) 17:ℂ) * (P (translateCusp j)-P none) = 0 := by
  have e0 := h 0 (-1) 1 0 (-1) (-1) 1 0 (by decide) (by decide) (by decide)
  have e1 := h 0 (-1) 1 0 1 (-1) 1 0 (by decide) (by decide) (by decide)
  have e2 := h 9 (-1) 136 (-15) (-7) 2 136 (-39) (by decide) (by decide) (by decide)
  have e3 := h 1 0 136 1 (-23) (-11) 136 65 (by decide) (by decide) (by decide)
  have e4 := h (-15) (-1) 136 9 (-31) (-13) 136 57 (by decide) (by decide) (by decide)
  have e5 := h (-47) 19 136 (-55) (-39) 2 136 (-7) (by decide) (by decide) (by decide)
  have e6 := h (-55) 19 136 (-47) (-63) (-19) 136 41 (by decide) (by decide) (by decide)
  have e7 := h (-87) (-16) 136 25 (-71) 12 136 (-23) (by decide) (by decide) (by decide)
  have e8 := h (-103) (-25) 136 33 (-79) 18 136 (-31) (by decide) (by decide) (by decide)
  have e9 := h (-111) (-40) 136 49 (-95) 44 136 (-63) (by decide) (by decide) (by decide)
  have e10 := h 1 0 1 1 0 (-1) 1 1 (by decide) (by decide) (by decide)
  have e11 := h 0 (-1) 1 5 (-1) 0 19 (-1) (by decide) (by decide) (by decide)
  have e12 := h 0 (-1) 1 5 (-2) (-1) 7 3 (by decide) (by decide) (by decide)
  have e13 := h (-1) 0 3 (-1) (-2) (-1) 39 19 (by decide) (by decide) (by decide)
  have e14 := h (-1) 0 9 (-1) 2 1 5 3 (by decide) (by decide) (by decide)
  have e15 := h (-1) 0 5 (-1) (-3) 2 13 (-9) (by decide) (by decide) (by decide)
  have e16 := h (-1) 0 5 (-1) (-12) (-11) 23 21 (by decide) (by decide) (by decide)
  have e17 := h (-1) 0 5 (-1) (-4) (-3) 7 5 (by decide) (by decide) (by decide)
  have e18 := h 1 3 2 7 (-1) (-1) 6 5 (by decide) (by decide) (by decide)
  have e19 := h 1 3 2 7 (-5) (-3) 22 13 (by decide) (by decide) (by decide)
  have e20 := h (-2) (-1) 5 2 (-11) 1 65 (-6) (by decide) (by decide) (by decide)
  have e21 := h (-40) 31 49 (-38) (-13) 5 57 (-22) (by decide) (by decide) (by decide)
  have e22 := h 0 (-1) 1 4 (-2) (-1) 9 4 (by decide) (by decide) (by decide)
  have e23 := h (-17) 2 42 (-5) (-1) 0 2 (-1) (by decide) (by decide) (by decide)
  have e24 := h (-19) (-9) 55 26 (-1) (-1) 3 2 (by decide) (by decide) (by decide)
  have e25 := h (-19) (-17) 47 42 (-44) (-7) 63 10 (by decide) (by decide) (by decide)
  have e26 := h (-9) 1 26 (-3) (-1) (-1) 2 1 (by decide) (by decide) (by decide)
  have e27 := h (-2) 1 3 (-2) (-6) (-1) 13 2 (by decide) (by decide) (by decide)
  have e28 := h 2 (-1) 7 (-3) (-19) 6 41 (-13) (by decide) (by decide) (by decide)
  have e29 := h 2 (-1) 7 (-3) 0 (-1) 1 (-5) (by decide) (by decide) (by decide)
  have e30 := h 2 (-1) 5 (-2) (-11) 1 21 (-2) (by decide) (by decide) (by decide)
  have e31 := h 2 (-1) 5 (-2) (-3) 1 5 (-2) (by decide) (by decide) (by decide)
  have e32 := h (-1) (-1) 4 3 (-7) 4 12 (-7) (by decide) (by decide) (by decide)
  have e33 := h (-1) 1 3 (-4) (-18) (-7) 31 12 (by decide) (by decide) (by decide)
  have e34 := h (-7) (-2) 11 3 1 (-2) 3 (-5) (by decide) (by decide) (by decide)
  have e35 := h (-16) 7 25 (-11) 0 (-1) 1 (-3) (by decide) (by decide) (by decide)
  have e36 := h 1 0 3 1 (-2) (-1) 3 1 (by decide) (by decide) (by decide)
  have e37 := h (-31) (-9) 38 11 (-7) 2 10 (-3) (by decide) (by decide) (by decide)
  have e38 := h (-3) (-1) 4 1 1 0 4 1 (by decide) (by decide) (by decide)
  have e39 := h 1 (-2) 4 (-7) 1 0 4 1 (by decide) (by decide) (by decide)
  have e40 := h (-25) 3 33 (-4) 0 (-1) 1 (-4) (by decide) (by decide) (by decide)
  have e41 := h (-4) (-1) 5 1 1 0 5 1 (by decide) (by decide) (by decide)
  have e42 := h (-9) 4 11 (-5) 0 (-1) 1 (-15) (by decide) (by decide) (by decide)
  have e43 := h 3 (-1) 7 (-2) (-1) 1 5 (-6) (by decide) (by decide) (by decide)
  have e44 := h 1 2 2 5 (-1) 0 6 (-1) (by decide) (by decide) (by decide)
  norm_num [cusp] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44
  -- Simplifying a common first cusp reverses the sign of this difference.
  replace e39 := e39.symm
  have hr : Finset.Icc (1:ℕ) 16 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset ℕ) := by decide
  rw [hr]
  norm_num [translateCusp, Finset.sum_insert]
  linear_combination 2*e0 + 2*e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + 2*e10 + e11 + e12 + e13 + e14 + e15 + e16 + e17 + e18 + e19 + e20 + e21 + e22 + e23 + e24 + e25 + e26 + e27 + e28 + e29 + e30 + e31 + e32 + e33 + e34 + e35 + e36 + e37 + e38 + 2*e39 + e40 + e41 + e42 + 2*e43 + 2*e44

#print axioms cancellation
end CentralManin34
