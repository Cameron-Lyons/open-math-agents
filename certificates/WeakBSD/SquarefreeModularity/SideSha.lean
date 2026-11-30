import SideFibers

/-! From a rational degree-two point map to the corresponding comparison on
the registered locally trivial cohomology groups. -/
namespace SideSha
open WeierstrassCurve WeierstrassCurve.Affine ShaCoefficientMap
open SideNeighbor SideChord SidePointMap
open BSDIsogenyBaseChange (xy xy_transport xy_injective transport)
open scoped WeierstrassCurve.Affine Classical
noncomputable section
abbrev G := (AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)
abbrev action (E : Affine ℚ) (σ : G) := Point.map (W':=E) σ.toAlgHom

theorem xy_action (E : Affine ℚ) (σ : G) (P : GeometricPoints E) :
    xy (action E σ P) = (xy P).map (fun q => (σ q.1,σ q.2)) := by cases P <;> rfl

theorem iso_transport_symm {k : Type*} [Field k] [DecidableEq k] {W V : Affine k}
    (h : W=V) (P : V.Point) : xy ((transport h).symm P)=xy P := by subst V; rfl

def convertCoords {k : Type*} [Field k] [DecidableEq k] (a b : k) (q : k × k) :
    Option (k × k) := if q.1=0 then none else some (X a b q.1,Y b q.1 q.2)

theorem xy_iso {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] [DecidableEq k] {a b : k}
    (hb : b≠0) (hd : a^2-4*b≠0) (P : (model a b).Point) :
    xy (forwardHom hb hd P)=(xy P).bind (convertCoords a b) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change xy (forward a b hb hd (.some x y h))=convertCoords a b (x,y)
    by_cases hx : x=0 <;> simp [forward,convertCoords,hx,xy]

def mapSource (a b : ℚ) : (model a b)⁄(AlgebraicClosure ℚ) = model (a:AlgebraicClosure ℚ) (b:AlgebraicClosure ℚ) := by
  simp [model,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map]
def mapTarget (a b : ℚ) : (target a b)⁄(AlgebraicClosure ℚ)=target (a:AlgebraicClosure ℚ) (b:AlgebraicClosure ℚ) := by
  simp [target,model,Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map]

private theorem coords_natural (σ : G) (a b : ℚ)
    (q : Option (AlgebraicClosure ℚ × AlgebraicClosure ℚ)) :
    (q.map (fun u => (σ u.1,σ u.2))).bind (convertCoords (a:AlgebraicClosure ℚ) b) =
      (q.bind (convertCoords (a:AlgebraicClosure ℚ) b)).map (fun u => (σ u.1,σ u.2)) := by
  cases q with
  | none => rfl
  | some q =>
    rcases q with ⟨x,y⟩
    by_cases hx : x=0
    · simp [convertCoords,hx]
    · simp [convertCoords,hx,(map_ne_zero σ).mpr hx,X,Y,map_div₀]

theorem geo (a b : ℚ) (hb : b≠0) (hd : a^2-4*b≠0) :
    ∃ f : GeometricPoints (model a b) →+ GeometricPoints (target a b),
      Function.Surjective f ∧ (∀ P, f P=0 → (2:ℕ) • P=0) ∧
      ∀ (σ : G) P, f (action _ σ P)=action _ σ (f P) := by
  have hb' : (b:AlgebraicClosure ℚ)≠0 := by exact_mod_cast hb
  have hd' : (a:AlgebraicClosure ℚ)^2-4*(b:AlgebraicClosure ℚ)≠0 := by exact_mod_cast hd
  let s := transport (mapSource a b)
  let t := transport (mapTarget a b)
  let f : GeometricPoints (model a b) →+ GeometricPoints (target a b) := t.symm.toAddMonoidHom.comp ((forwardHom hb' hd').comp s.toAddMonoidHom)
  refine ⟨f,t.symm.surjective.comp ((SideFibers.surjective hb' hd').comp s.surjective),?_,?_⟩
  · intro P h
    apply s.injective
    erw [map_nsmul,map_zero]
    apply SideFibers.kernel_two hb' hd'
    exact t.symm.injective ((show t.symm (forwardHom hb' hd' (s P))=0 from h).trans t.symm.map_zero.symm)
  · have coords (P : GeometricPoints (model a b)) :
        xy (f P)=(xy P).bind (convertCoords (a:AlgebraicClosure ℚ) (b:AlgebraicClosure ℚ)) := by
      change xy ((transport _).symm (forwardHom hb' hd' (transport _ P)))=_
      erw [iso_transport_symm,xy_iso,xy_transport]
    intro σ P
    apply xy_injective
    erw [coords,xy_action,xy_action,coords]
    exact coords_natural σ a b (xy P)

/-- Every such surjective equivariant map supplies both directions on Sha. -/
theorem doubling_pair {E F : Affine ℚ} (f : GeometricPoints E →+ GeometricPoints F)
    (hs : Function.Surjective f) (hk : ∀ P,f P=0 → (2:ℕ) • P=0)
    (hf : ∀ (σ : G) P, f (action E σ P)=action F σ (f P)) :
    ∃ (u : E.tateShafarevich →+ F.tateShafarevich) (v : F.tateShafarevich →+ E.tateShafarevich),
      (∀ x, v (u x)=(2:ℕ) • x) ∧ ∀ y,u (v y)=(2:ℕ) • y := by
  obtain ⟨g,hgf,hfg⟩ := BSDShortDescent.dual_of_surjective f hs hk
  have hg (σ : G) (Q : GeometricPoints F) : g (action F σ Q)=action E σ (g Q) := by
    obtain ⟨P,rfl⟩ := hs Q
    erw [←hf σ P,hgf,hgf,map_nsmul] <;> rfl
  exact ⟨shaMap (pointMap f hf),shaMap (pointMap g hg),point_double f g hf hg hgf,point_double g f hg hf hfg⟩

#print axioms geo
#print axioms doubling_pair
end
end SideSha
