import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The rational two-step Baker–Campbell–Hausdorff group. Its product and
inverse are polynomial maps in linear coordinates, and are natural for Lie
homomorphisms. This is the group law for the two-step unipotent part. -/
namespace PinkUnipotent
variable {V V' : Type*} [LieRing V] [LieAlgebra ℚ V] [LieRing V'] [LieAlgebra ℚ V']

def law (x y : V) := x+y+(2:ℚ)⁻¹ • ⁅x,y⁆
def TwoStep (V : Type*) [LieRing V] : Prop := ∀ x y z : V, ⁅x,⁅y,z⁆⁆=0

omit [LieAlgebra ℚ V] in
private theorem outer (h : TwoStep V) (x y z : V) : ⁅⁅x,y⁆,z⁆ = 0 := by
  rw [← lie_skew ⁅x,y⁆ z, h z x y, neg_zero]

theorem assoc (h : TwoStep V) (x y z : V) : law (law x y) z = law x (law y z) := by
  simp only [law,add_lie,lie_add,smul_lie,lie_smul,outer h,h x y z,smul_zero,add_zero,smul_add]
  abel

@[ext] structure Points (V : Type*) where
  val : V

@[instance_reducible] def group (h : TwoStep V) : Group (Points V) where
  mul x y := ⟨law x.val y.val⟩
  mul_assoc x y z := Points.ext (assoc h _ _ _)
  one := ⟨0⟩
  one_mul x := Points.ext (show law 0 x.val = x.val by simp [law])
  mul_one x := Points.ext (show law x.val 0 = x.val by simp [law])
  inv x := ⟨-x.val⟩
  inv_mul_cancel x := Points.ext (show law (-x.val) x.val = 0 by simp [law])

theorem commutator (h : TwoStep V) (x y : V) :
    law (law (law x y) (-x)) (-y) = ⁅x,y⁆ := by
  have swap : ⁅y,x⁆ = -⁅x,y⁆ := (lie_skew y x).symm
  simp only [law,add_lie,smul_lie,lie_neg,neg_lie,lie_self,outer h,
    smul_zero,neg_zero,add_zero,zero_add,swap,smul_add,smul_neg]
  module

theorem functorial (f : V →ₗ⁅ℚ⁆ V') (x y : V) : f (law x y) = law (f x) (f y) := by
  simp [law]

#print axioms group
#print axioms commutator
#print axioms functorial
end PinkUnipotent
