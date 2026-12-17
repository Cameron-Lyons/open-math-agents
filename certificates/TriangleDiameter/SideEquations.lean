import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.Prod

/-!
# Face calculations with signed lengths

Use the two real coordinates in a positively oriented orthonormal frame.
The lemmas cover the closure correction, summation by parts, the signed-area
identity, and evaluation of the midpoint cost. The choice of scales and
the geometric limiting configurations are derived in the paper.
-/

namespace SideEquations

abbrev P := ℝ × ℝ
noncomputable def turn (x : P) : P := (-x.2, x.1)
noncomputable def dot (x y : P) := x.1*y.1 + x.2*y.2
noncomputable def det (x y : P) := x.1*y.2 - x.2*y.1
noncomputable def mid (x y : P) := (1/2:ℝ) • (x+y)
noncomputable def V (u : P) (t l : ℝ) := t • u - l • turn u

theorem parts (d₁ d₂ d₃ p q r : ℝ) :
    (d₃-d₁)*p + (d₁-d₂)*q + (d₂-d₃)*r =
      d₁*(q-p) + d₂*(r-q) + d₃*(p-r) := by ring

theorem closing (u v w : P) (p q r a b c : ℝ)
    (h : (a • u + p • turn u) + (b • v + q • turn v) + (c • w + r • turn w) = 0) :
    V u p a + V v q b + V w r c = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp [turn] at hx hy
  ext <;> simp [V,turn] <;> linarith only [hx,hy]

theorem other_orientation (u : P) (t l : ℝ) :
    V (-u) (-t) l = t • u + l • turn u := by
  ext <;> simp [V,turn]
  ring

theorem area (x y z : P) :
    dot (turn (y-x)) (mid x y) + dot (turn (z-y)) (mid y z) +
      dot (turn (x-z)) (mid z x) = -det (y-x) (z-x) := by
  simp [dot,turn,mid,det]
  ring

noncomputable def cost (p q r x y z : P) :=
  dot p (mid x y) + dot q (mid y z) + dot r (mid z x)

theorem translate (p q r x y z v : P) (h : p+q+r = 0) :
    cost p q r (x+v) (y+v) (z+v) = cost p q r x y z := by
  have h' : dot (p+q+r) v = 0 := by simp [h,dot]
  simp [cost,mid,dot] at h' ⊢
  linear_combination h'

/-- When the three limiting positions are distinct on the chosen scale, use the
positive axis u from B to A. The three coefficients of the rotated
directions may be arbitrary. -/
theorem active (u : P) (unit : dot u u = 1) (a r h p q s : ℝ) :
    cost (p • turn u) (-h • u + q • turn u) (h • u + s • turn u)
      (a • u) 0 (r • u) = a*h/2 := by
  simp [dot,cost,mid,turn] at unit ⊢
  linear_combination (a*h/2) * unit

/-- When B and C coincide the coefficient on BC can be an arbitrary vector. -/
theorem collapsed (u v : P) (unit : dot u u = 1) (a h p q : ℝ) :
    cost (p • turn u) v (h • u + q • turn u) (a • u) 0 0 = a*h/2 := by
  simp [dot,cost,mid,turn] at unit ⊢
  linear_combination (a*h/2) * unit

theorem parallel_zero (u : P) (a b c p q r : ℝ) :
    cost (p • turn u) (q • turn u) (r • turn u) (a • u) (b • u) (c • u) = 0 := by
  simp [cost,dot,mid,turn]
  ring

theorem coincident_zero (p q r x : P) (h : p+q+r=0) :
    cost p q r x x x = 0 := by
  have ht := translate p q r 0 0 0 x h
  simpa [cost,mid,dot] using ht

end SideEquations

#print axioms SideEquations.parts
#print axioms SideEquations.closing
#print axioms SideEquations.other_orientation
#print axioms SideEquations.area
#print axioms SideEquations.translate
#print axioms SideEquations.active
#print axioms SideEquations.collapsed
#print axioms SideEquations.parallel_zero
#print axioms SideEquations.coincident_zero
