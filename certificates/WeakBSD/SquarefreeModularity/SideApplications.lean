import SideSha
import DyadicGrowthChecks

/-! No nonzero compatible tower in Sha on both neighbors of the
rank-two area-34 curve and on two infinite families of rank-zero examples. -/
namespace SideApplications
open WeierstrassCurve WeierstrassCurve.Affine ShaCoefficientMap
open SideNeighbor SideSha SidePointMap
open BSDIsogenyBaseChange (xy xy_injective xy_transport transport)
open scoped WeierstrassCurve.Affine Classical
noncomputable section
abbrev original {k : Type*} [Field k] (t : k) := model 0 (-t^2)
abbrev shifted {k : Type*} [Field k] (t : k) := model (3*t) (2*t^2)
abbrev changeX {k : Type*} [Field k] (t : k) : VariableChange k := ⟨1,t,0,0⟩

private theorem elliptic {k : Type*} [Field k] [CharZero k] {t : k} (ht : t≠0) : (original t).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero,SidePointMap.discr]
  have h : (0:k)^2-4*(-t^2)=4*t^2 := by ring
  rw [h]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ ht))))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))

private def unshift {k : Type*} [Field k] [CharZero k] {t : k} (ht : t≠0) :
    (shifted t).Point ≃+ (original t).Point :=
  letI := elliptic ht
  (transport (translated t).symm).trans (Point.equivVariableChange (original t) (changeX t))

private theorem xy_unshift {k : Type*} [Field k] [CharZero k] {t : k} (ht : t≠0)
    (P : (shifted t).Point) : xy (unshift ht P)=(xy P).map (fun q => (q.1+t,q.2)) := by
  letI := elliptic ht
  let U := transport (translated t).symm
  have H (Q : ((changeX t) • original t).Point) :
      xy (Point.equivVariableChange (original t) (changeX t) Q)=(xy Q).map (fun q => (q.1+t,q.2)) := by
    cases Q with
    | zero => rfl
    | some x y h => rw [Point.equivVariableChange_some]; simp [changeX,xy]
  exact (H (U P)).trans (by rw [show xy (U P)=xy P from xy_transport _ P])

private theorem geometric_shift (t : ℚ) (ht : t≠0) :
    ∃ j : GeometricPoints (shifted t) ≃+ GeometricPoints (original t),
      ∀ (σ : G) P, j (action _ σ P)=action _ σ (j P) := by
  have ht' : (t:AlgebraicClosure ℚ)≠0 := by exact_mod_cast ht
  have fromEq : (shifted t)⁄(AlgebraicClosure ℚ)=shifted (t:AlgebraicClosure ℚ) := by simp [shifted,model,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have toEq : (original t)⁄(AlgebraicClosure ℚ)=original (t:AlgebraicClosure ℚ) := by simp [original,model,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  let j := ((transport fromEq).trans (unshift ht')).trans (transport toEq).symm
  have coords (P : GeometricPoints (shifted t)) :
      xy (j P)=(xy P).map (fun q => (q.1+(t:AlgebraicClosure ℚ),q.2)) := by
    change xy ((transport toEq).symm (unshift ht' (transport fromEq P)))=_
    erw [iso_transport_symm,xy_unshift,xy_transport] <;> rfl
  refine ⟨j,fun σ P => xy_injective ?_⟩
  erw [coords,xy_action,xy_action,coords]
  have natural (q : Option (AlgebraicClosure ℚ × AlgebraicClosure ℚ)) :
      (q.map (fun z => (σ z.1,σ z.2))).map (fun z => (z.1+(t:AlgebraicClosure ℚ),z.2)) =
        (q.map (fun z => (z.1+(t:AlgebraicClosure ℚ),z.2))).map (fun z => (σ z.1,σ z.2)) := by
    cases q <;> simp
  exact natural (xy P)

theorem dual_maps (t : ℚ) (ht : t≠0) :
    ∃ (u : (original t).tateShafarevich →+ (neighbor t).tateShafarevich)
      (v : (neighbor t).tateShafarevich →+ (original t).tateShafarevich),
      (∀ x,v (u x)=(2:ℕ) • x) ∧ ∀ y,u (v y)=(2:ℕ) • y := by
  have hb : (2:ℚ)*t^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have hd : (3*t)^2-4*(2*t^2)≠0 := by rw [show (3*t)^2-4*(2*t^2)=t^2 by ring]; exact pow_ne_zero _ ht
  rw [←quotient_model t]
  obtain ⟨j,hj⟩ := geometric_shift t ht
  obtain ⟨f,hs,hk,hf⟩ := geo (3*t) (2*t^2) hb hd
  apply doubling_pair (f.comp j.symm.toAddMonoidHom) (hs.comp j.symm.surjective)
  · intro P h
    have he := hk (j.symm P) h
    exact j.symm.injective (by rw [map_nsmul,map_zero];exact he)
  · intro σ P
    obtain ⟨Q,rfl⟩ := j.surjective P
    change f (j.symm (action (original t) σ (j Q))) =
      action (target (3*t) (2*t^2)) σ (f (j.symm (j Q)))
    erw [←hj σ Q,j.symm_apply_apply,j.symm_apply_apply]
    exact hf σ Q

/-- If the source has trivial dyadic Sha, all 2-primary classes of the
neighbor are killed by two, so no nonzero infinite tower can start. -/
theorem transfer (t : ℚ) (ht : t≠0)
    (h : ∀ n (x:(original t).tateShafarevich),(2^n:ℕ) • x=0 → x=0) :
    (∀ n (x:(neighbor t).tateShafarevich),(2^n:ℕ) • x=0 → (2:ℕ) • x=0) ∧
      ¬ HasTower (neighbor t).tateShafarevich := by
  obtain ⟨u,v,-,huv⟩ := dual_maps t ht
  have killed (n : ℕ) (x : (neighbor t).tateShafarevich) (hx : (2^n:ℕ) • x=0) :
      (2:ℕ) • x=0 := by
    rw [←huv,h n (v x) (by rw [←map_nsmul,hx,map_zero]),map_zero]
  refine ⟨killed,?_⟩
  rintro ⟨x,hne,hzero,hstep⟩
  apply hne
  rw [←hstep 0]
  apply killed 2
  rw [show (2^2:ℕ)=2*2 by decide,mul_nsmul,hstep 0,hzero]

theorem distinct_signs (t : ℚ) (ht : t≠0) (v : VariableChange ℚ) :
    neighbor (-t) ≠ v • neighbor t := by
  intro e
  have c := congrArg WeierstrassCurve.c₆ e
  rw [variableChange_c₆,(invariants (-t)).2.1,(invariants t).2.1] at c
  have z : (((↑(v.u⁻¹) : ℚ)^6)+1)*t^3=0 := by linear_combination -c/12096
  exact (mul_ne_zero (by positivity) (pow_ne_zero _ ht)) z

theorem signed_pair (t : ℚ) (ht : t≠0)
    (h : ∀ n (x:(original t).tateShafarevich),(2^n:ℕ) • x=0 → x=0) :
    ∀ s ∈ ({t,-t} : Set ℚ), ComplementTests.Outside (neighbor s) ∧
      ¬ HasTower (neighbor s).tateShafarevich := by
  intro s hs
  rcases (show s=t ∨ s= -t by simpa using hs) with rfl|rfl
  · exact ⟨outside _ ht,(transfer _ ht h).2⟩
  · have e : original (-t)=original t := by simp [original]
    exact ⟨outside _ (neg_ne_zero.mpr ht),(transfer _ (neg_ne_zero.mpr ht) (by rwa [e])).2⟩

theorem area_one : ∀ s ∈ ({1,-1} : Set ℚ), ComplementTests.Outside (neighbor s) ∧
    ¬ HasTower (neighbor s).tateShafarevich := by
  apply signed_pair 1 (by norm_num)
  rw [show original (1:ℚ)=CongruentOne.E by ext <;> norm_num [original,model,CongruentOne.E]]
  exact CongruentOne.dyadic_zero

theorem area34 : ∀ s ∈ ({34,-34} : Set ℚ), ComplementTests.Outside (neighbor s) ∧
    ¬ HasTower (neighbor s).tateShafarevich := by
  apply signed_pair 34 (by norm_num)
  change ∀ n (x:(model (0:ℚ) (-34^2)).tateShafarevich), (2^n:ℕ) • x=0 → x=0
  rw [show model (0:ℚ) (-34^2)=Congruent34.E by ext <;> norm_num [model,Congruent34.E]]
  exact Congruent34.dyadic_zero

theorem primes (p : ℕ) (hp : p.Prime) (h8 : p%8=3) :
    ∀ s ∈ ({(p:ℚ),-(p:ℚ)} : Set ℚ), ComplementTests.Outside (neighbor s) ∧
      ¬ HasTower (neighbor s).tateShafarevich := by
  apply signed_pair (p:ℚ) (by exact_mod_cast hp.ne_zero)
  exact BSDQuarticFamily.congruentCurve_sha_dyadic_vanish p hp h8

#print axioms distinct_signs
#print axioms dual_maps
#print axioms transfer
#print axioms area_one
#print axioms area34
#print axioms primes
end
end SideApplications
