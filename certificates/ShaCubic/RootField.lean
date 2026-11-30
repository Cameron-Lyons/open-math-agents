import CubicDiscriminant
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

namespace ShaCubic
open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open Classical
variable {K : Type*} [Field K] [CharZero K]

noncomputable def poly (E : Affine K) : K[X] :=
  X^3+C (E.b₂/4)*X^2+C (E.b₄/2)*X+C (E.b₆/4)

theorem degree_three (E : Affine K) : (poly E).natDegree=3 := by
  unfold poly; compute_degree <;> norm_num

theorem point_of_root (E : Affine K) [E.IsElliptic] (r : K) (hr : cubic E r=0) :
    ∃ h : E.Nonsingular r (-(E.a₁*r+E.a₃)/2),
      (2:ℕ) • (Point.some r (-(E.a₁*r+E.a₃)/2) h : E.Point)=0 := by
  classical
  have he : E.Equation r (-(E.a₁*r+E.a₃)/2) := by
    rw [equation_iff']
    dsimp [cubic,b₂,b₄,b₆] at hr
    linear_combination -hr
  refine ⟨equation_iff_nonsingular.mp he,?_⟩
  rw [two_nsmul]
  apply Point.add_of_Y_eq rfl
  unfold negY; ring

theorem root_of_point {E : Affine K} [E.IsElliptic] {x y : K}
    (h : E.Nonsingular x y) (ht : (2:ℕ) • (Point.some x y h : E.Point)=0) :
    cubic E x=0 ∧ y= -(E.a₁*x+E.a₃)/2 := by
  classical
  have hn : -(Point.some x y h : E.Point)=Point.some x y h := by
    apply neg_eq_of_add_eq_zero_left
    simpa [two_nsmul] using ht
  rw [Point.neg_some] at hn
  have hy := (Point.some.inj hn).2
  change -y-E.a₁*x-E.a₃=y at hy
  have eqy : y= -(E.a₁*x+E.a₃)/2 := by linear_combination -hy/2
  refine ⟨?_,eqy⟩
  have eq := (E.equation_iff' x y).mp h.1
  rw [eqy] at eq
  dsimp [cubic,b₂,b₄,b₆]
  linear_combination -eq

/-- Over a field containing r, existence of two distinct nonzero points
killed by two is equivalent to having a root other than r. -/
theorem two_points_iff (E : Affine K) [E.IsElliptic] (r : K) (hr : cubic E r=0) :
    (∃ P Q : E.Point, P≠0 ∧ Q≠0 ∧ P≠Q ∧ (2:ℕ) • P=0 ∧ (2:ℕ) • Q=0) ↔
      (∃ s : K,s≠r ∧ cubic E s=0) := by
  classical
  constructor
  · rintro ⟨P,Q,hP,hQ,hne,hp,hq⟩
    cases P with
    | zero => exact False.elim (hP rfl)
    | some x y h =>
      cases Q with
      | zero => exact False.elim (hQ rfl)
      | some u v g =>
        obtain ⟨hx,hy⟩ := root_of_point h hp
        obtain ⟨hu,hv⟩ := root_of_point g hq
        by_cases xr : x=r
        · refine ⟨u,?_,hu⟩
          intro ur
          have xu : x=u := xr.trans ur.symm
          apply hne
          rw [Point.some.injEq]
          exact ⟨xu,by rw [hy,hv,xu]⟩
        · exact ⟨x,xr,hx⟩
  · rintro ⟨s,hs,hroot⟩
    obtain ⟨h,hp⟩ := point_of_root E r hr
    obtain ⟨g,hq⟩ := point_of_root E s hroot
    exact ⟨_,_,Point.some_ne_zero h,Point.some_ne_zero g,
      fun eq => hs (Point.some.inj eq).1.symm,hp,hq⟩

theorem no_two_torsion (E : Affine K) [E.IsElliptic] (h : Irreducible (poly E))
    (P : E.Point) (ht : (2:ℕ) • P=0) : P=0 := by
  classical
  cases P with
  | zero => rfl
  | some x y hp =>
    have hx := (root_of_point hp ht).1
    exfalso
    apply h.not_isRoot_of_natDegree_ne_one (by rw [degree_three]; decide) (x:=x)
    simpa [IsRoot,poly,cubic] using hx

theorem adjoin_root_torsion (E : Affine ℚ) [E.IsElliptic] (hi : Irreducible (poly E)) :
    letI : Fact (Irreducible (poly E)) := ⟨hi⟩
    let L := AdjoinRoot (poly E)
    let W : Affine L := E.baseChange L
    (∃ P Q : W.Point, P≠0 ∧ Q≠0 ∧ P≠Q ∧ (2:ℕ) • P=0 ∧ (2:ℕ) • Q=0) ↔
      IsSquare E.Δ := by
  classical
  letI : Fact (Irreducible (poly E)) := ⟨hi⟩
  let L := AdjoinRoot (poly E)
  let W : Affine L := E.baseChange L
  let r := AdjoinRoot.root (poly E)
  change (∃ P Q : W.Point, _) ↔ _
  haveI : W.IsElliptic := (inferInstance : (E.map (algebraMap ℚ L)).IsElliptic)
  have hdeg : Module.finrank ℚ L=3 :=
    (AdjoinRoot.powerBasis hi.ne_zero).finrank.trans (degree_three E)
  have hr : cubic W r=0 := by
    have h : aeval r (poly E)=0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    change cubic (E.map (algebraMap ℚ L)) r=0
    change (aeval r) (X^3+C (E.b₂/4)*X^2+C (E.b₄/2)*X+C (E.b₆/4))=0 at h
    simpa [cubic] using h
  rw [two_points_iff W r hr]
  exact root_field_criterion hdeg E r hr

end ShaCubic
#print axioms ShaCubic.no_two_torsion
#print axioms ShaCubic.adjoin_root_torsion
