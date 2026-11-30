import VectorExtension
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.Module

/-! A faithful unitriangular action of the central extension, over any
commutative coefficient ring. Its deviation from 1 has cube zero. -/
namespace UnipotentEmbedding
open VectorExtension
variable {I J R : Type*} [Fintype I] [CommRing R] {c : Coeff I J R}
abbrev Block (I J R : Type*) := R × (I → R) × (J → R)

theorem pairing_smul (c : Coeff I J R) (x y : I → R) (r : R) :
    pairing c x (r • y) = r • pairing c x y := by
  funext k
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

/-- The strictly lower triangular part of the action. It sends the scalar
block into the two vector blocks and the first vector block into the center. -/
def lower (x : Point c) : Module.End R (Block I J R) where
  toFun t := (0,t.1 • x.v,t.1 • x.u + pairing c x.v t.2.1)
  map_add' a b := by
    change (0, (a.1+b.1) • x.v, (a.1+b.1) • x.u + pairing c x.v (a.2.1+b.2.1)) = _
    simp only [add_smul,pairing_add_right,Prod.mk_add_mk,zero_add]
    congr 2 <;> abel
  map_smul' r a := by
    change (0,(r*a.1) • x.v,(r*a.1) • x.u + pairing c x.v (r • a.2.1)) = _
    simp only [pairing_smul,Prod.smul_mk,smul_zero,smul_add,smul_smul,RingHom.id_apply]

theorem cube_zero (x : Point c) : lower x ^ 3 = 0 := by
  apply LinearMap.ext
  intro t
  change (0, (0:R) • x.v, (0:R) • x.u + pairing c x.v ((0:R) • x.v)) = 0
  simp

def action : Point c →* Module.End R (Block I J R) where
  toFun x := 1 + lower x
  map_one' := by
    apply LinearMap.ext
    intro t
    change t + (0,t.1 • (0 : I → R),t.1 • (0 : J → R)+pairing c 0 t.2.1) = t
    simp
  map_mul' x y := by
    apply LinearMap.ext
    rintro ⟨a,b,d⟩
    apply Prod.ext
    · change a+0=(a+0)+0; simp
    · apply Prod.ext
      · change b + a • (x.v+y.v) = (b + a • y.v) + (a+0) • x.v
        simp only [smul_add,add_zero]; abel
      · change d+(a • (x.u+y.u+pairing c x.v y.v)+pairing c (x.v+y.v) b) =
          (d+(a • y.u+pairing c y.v b))+((a+0) • x.u+pairing c x.v (b+a • y.v))
        simp only [smul_add,pairing_add_left,pairing_add_right,pairing_smul,add_zero]; abel

def linearGroup : Point c →* (Module.End R (Block I J R))ˣ := action.toHomUnits

theorem faithful : Function.Injective (linearGroup (c:=c)) := by
  intro x y h
  have e := congrArg (fun u : (Module.End R (Block I J R))ˣ =>
    (u.val (1,0,0)).2) h
  change (((0:I→R)+(1:R) • x.v),((0:J→R)+((1:R) • x.u+pairing c x.v 0))) =
    (((0:I→R)+(1:R) • y.v),((0:J→R)+((1:R) • y.u+pairing c y.v 0))) at e
  simp only [one_smul,zero_add,pairing_zero_right,add_zero,Prod.mk.injEq] at e
  exact Point.ext e.1 e.2

theorem unipotent (x : Point c) : IsNilpotent ((linearGroup x).val-1) := by
  refine ⟨3,?_⟩
  change (1+lower x-1)^3=0
  simpa using cube_zero x

#print axioms faithful
#print axioms unipotent
end UnipotentEmbedding
