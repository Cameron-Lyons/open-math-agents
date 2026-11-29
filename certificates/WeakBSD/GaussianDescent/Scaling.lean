import Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace BSDQuadratic
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F]
def congruentCurve (a : F) : WeierstrassCurve.Affine F := ⟨0,0,0,-a^2,0⟩
private lemma eqn (a x y : F) : (congruentCurve a).Equation x y ↔ y^2=x^3-a^2*x := by
  simp [equation_iff,congruentCurve,sub_eq_add_neg]
private lemma negY' (a x y : F) : (congruentCurve a).negY x y= -y := by simp [negY,congruentCurve]
private lemma slope_scale {a b u : F} (hu : u≠0) (h : b=u^2*a) (x v y w : F) :
    (congruentCurve b).slope (u^2*x) (u^2*v) (u^3*y) (u^3*w) =
    u*(congruentCurve a).slope x v y w := by
  have d2 : u^2≠0 := pow_ne_zero _ hu
  have d3 : u^3≠0 := pow_ne_zero _ hu
  simp only [slope,negY',←mul_neg,mul_right_inj' d2,mul_right_inj' d3]
  split
  · split
    · simp
    · simp [congruentCurve,h,←mul_neg,←mul_sub] <;> field_simp <;> ring
  · rw [←mul_sub,←mul_sub]
    field_simp <;> ring

noncomputable def scalePoint {a b u : F} [(congruentCurve b).IsElliptic] (h : b=u^2*a) :
    (congruentCurve a).Point → (congruentCurve b).Point
  | .zero => .zero
  | .some x y p => .some (u^2*x) (u^3*y) (by
    apply equation_iff_nonsingular.mp
    apply (eqn _ _ _).mpr
    have q := (eqn _ _ _).mp p.1
    rw [h]
    linear_combination u^6*q)

private theorem scale_add {a b u : F} [(congruentCurve b).IsElliptic] (hu : u≠0) (h : b=u^2*a)
    (P Q : (congruentCurve a).Point) : scalePoint h (P+Q)=scalePoint h P+scalePoint h Q := by
  cases P with
  | zero => simp [scalePoint,show Point.zero=(0:(congruentCurve a).Point) by rfl,show Point.zero=(0:(congruentCurve b).Point) by rfl]
  | some x y hp =>
    cases Q with
    | zero => simp [scalePoint,show Point.zero=(0:(congruentCurve a).Point) by rfl,show Point.zero=(0:(congruentCurve b).Point) by rfl]
    | some v w hq =>
      have vertical : (u^2*x=u^2*v ∧ u^3*y=(congruentCurve b).negY (u^2*v) (u^3*w)) ↔
          (x=v ∧ y=(congruentCurve a).negY v w) := by
        simp only [negY',←mul_neg,mul_right_inj' (pow_ne_zero _ hu)]
      by_cases z : x=v ∧ y=(congruentCurve a).negY v w
      · have zz := vertical.mpr z
        rw [Point.add_of_Y_eq z.1 z.2]
        simp only [scalePoint,Point.add_of_Y_eq zz.1 zz.2]; rfl
      · have zz := mt vertical.mp z
        rw [Point.add_some z]
        simp only [scalePoint,Point.add_some zz]
        simp only [Point.some.injEq,slope_scale hu h]
        simp only [addX,addY,negAddY,negY,congruentCurve]
        constructor <;> ring <;> rfl

noncomputable def scaleEquiv {a b u : F} [(congruentCurve a).IsElliptic] [(congruentCurve b).IsElliptic]
    (hu : u≠0) (h : b=u^2*a) : (congruentCurve a).Point ≃+ (congruentCurve b).Point :=
  let hi : a=u⁻¹^2*b := by rw [h]; field_simp
  { toFun := scalePoint h
    invFun := scalePoint hi
    left_inv := fun P => by
      cases P with
      | zero => rfl
      | some x y hp => simp only [scalePoint,Point.some.injEq]; constructor <;> field_simp
    right_inv := fun P => by
      cases P with
      | zero => rfl
      | some x y hp => simp only [scalePoint,Point.some.injEq]; constructor <;> field_simp
    map_add' := scale_add hu h }

private def transport {W V : WeierstrassCurve.Affine F} (e : W=V) : W.Point ≃+ V.Point :=
  e ▸ AddEquiv.refl W.Point

private theorem transport_some {W V : WeierstrassCurve.Affine F} (e : W=V) {x y : F}
    (hp : W.Nonsingular x y) : transport e (.some x y hp)=.some x y (e ▸ hp) := by subst V; rfl

private theorem transport_zero {W V : WeierstrassCurve.Affine F} (e : W=V) :
    transport e 0=0 := map_zero _

variable {K : Type*} [Field K] [DecidableEq K] [Algebra K F]
private theorem base_congruent (a : K) : (congruentCurve a).baseChange F=congruentCurve (algebraMap K F a) := by
  ext <;> simp [congruentCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]

set_option backward.isDefEq.respectTransparency false in
/-- The twisting map is explicit. No assumption about the ranks of either curve. -/
theorem congruent_twist (a b : K) (s : F ≃ₐ[K] F) (u : F) (hu : u≠0)
    [(congruentCurve (algebraMap K F a)).IsElliptic] [(congruentCurve (algebraMap K F b)).IsElliptic]
    (h : algebraMap K F b=u^2*algebraMap K F a) (au : s u= -u) :
    ∃ j : ((congruentCurve a).baseChange F).Point ≃ₗ[ℤ] ((congruentCurve b).baseChange F).Point,
      ∀ P, j (galPoints (congruentCurve a) s P)= -galPoints (congruentCurve b) s (j P) := by
  let ea := base_congruent (F:=F) a
  let eb := base_congruent (F:=F) b
  let e := ((transport ea).trans (scaleEquiv hu h)).trans (transport eb.symm)
  refine ⟨e.toIntLinearEquiv,?_⟩
  intro P
  cases P with
  | zero => change e.toIntLinearEquiv (galPoints _ s 0)= -(galPoints _ s (e.toIntLinearEquiv 0)); simp
  | some x y hp =>
    change transport eb.symm (scalePoint h (transport ea (.some (s x) (s y) _))) =
      -galPoints (congruentCurve b) s (transport eb.symm (scalePoint h (transport ea (.some x y hp))))
    simp only [transport_some]
    simp only [scalePoint,transport_some]
    change Point.some _ _ _ = -Point.some _ _ _
    rw [Point.neg_some]
    have au' : (s : F →ₐ[K] F) u = -u := au
    simp only [Point.some.injEq,map_mul,map_pow,au',WeierstrassCurve.Affine.negY,
      congruentCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_zero]
    constructor <;> ring <;> rfl

#print axioms congruent_twist
end BSDQuadratic
