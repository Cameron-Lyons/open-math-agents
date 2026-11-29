import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

/-! Coefficient maps on the global and locally trivial cohomology of an elliptic curve. -/
noncomputable section
open CategoryTheory ContinuousCohomology TopRep

set_option maxHeartbeats 750000

namespace ShaCoefficientMap

universe u
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B C : TopRep ℤ G}

abbrev coeff (f : A ⟶ B) (n : ℕ) :=
  ContinuousCohomology.map (X := A) (ContinuousMonoidHom.id G) f n

set_option backward.isDefEq.respectTransparency.types false in
theorem restrict_natural (φ : H →ₜ* G) (f : A ⟶ B) (n : ℕ) :
    coeff f n ≫ ContinuousCohomology.map (X := B) φ (𝟙 _) n =
      ContinuousCohomology.map (X := A) φ (𝟙 _) n ≫
        coeff ((resFunctor (φ : H →* G)).map f) n := by
  let rf := (resFunctor (φ : H →* G)).map f
  have h₁ := ContinuousCohomology.map_comp (X := A) (Y := B) (Z := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := A) (Y := res φ.toMonoidHom A) (Z := res φ.toMonoidHom B)
    φ (ContinuousMonoidHom.id H) (𝟙 _) rf n
  exact h₁.symm.trans h₂

set_option backward.isDefEq.respectTransparency.types false in
theorem coeff_comp (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    coeff (f ≫ g) n = coeff f n ≫ coeff g n := by
  exact ContinuousCohomology.map_comp (X := A) (ContinuousMonoidHom.id G)
    (ContinuousMonoidHom.id G) f g n

theorem resolution_add (φ : H →ₜ* G) {Z : TopRep ℤ H} (f g : res φ A ⟶ Z) (i : ℕ) :
    resolutionMap φ (f+g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [resolutionMap_succ, ih]
    ext
    rfl

theorem cochains_add (φ : H →ₜ* G) {Z : TopRep ℤ H} (f g : res φ A ⟶ Z) :
    cochainsMap φ (f+g) = cochainsMap φ f + cochainsMap φ g := by
  ext i : 1
  simp only [HomologicalComplex.add_f_apply, cochainsMap_f, resolution_add]
  rfl

theorem coeff_add (f g : A ⟶ B) (n : ℕ) :
    coeff (f+g) n = coeff f n + coeff g n :=
  (congrArg (fun t => HomologicalComplex.homologyMap t n)
    (cochains_add (A := A) (ContinuousMonoidHom.id G) f g)).trans
      (HomologicalComplex.homologyMap_add _ _ n)

variable {K : Type u} [Field K]
variable {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)}

theorem locally_trivial {V : Type*} (L : V → Type u) [∀ v, Field (L v)]
    [∀ v, Algebra K (L v)] (f : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X)
    (hx : x ∈ ContinuousCohomology.tateShafarevich L X n) :
    (coeff f n).hom x ∈ ContinuousCohomology.tateShafarevich L Y n := by
  apply (mem_tateShafarevich _ _ _ _).mpr
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (L v))
  let rf := (resFunctor φ.toMonoidHom).map f
  have loc := (mem_tateShafarevich L X n x).mp hx v
  exact (congrArg (fun t => TopModuleCat.Hom.hom t x) (restrict_natural φ f n)).trans
    ((congrArg (fun z => (coeff rf n).hom z) loc).trans (map_zero _))

variable [NumberField K] {E F J : WeierstrassCurve.Affine K}

/-- An equivariant coefficient morphism sends everywhere locally trivial classes
to everywhere locally trivial classes in the precise registered Sha definition. -/
def shaMap (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich where
  toFun x := ⟨(coeff f 1).hom x.val,
    locally_trivial _ f 1 _ x.property.1, locally_trivial _ f 1 _ x.property.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem shaMap_id : shaMap (E := E) (F := E) (𝟙 _) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val)
    (ContinuousCohomology.map_id E.galoisRepresentation 1)

theorem shaMap_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ J.galoisRepresentation) :
    shaMap (E := E) (F := J) (f ≫ g) =
      (shaMap (E := F) (F := J) g).comp (shaMap (E := E) (F := F) f) := by
  ext x
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val) (coeff_comp f g 1)

theorem shaMap_add (f g : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    shaMap (E := E) (F := F) (f+g) = shaMap f + shaMap g := by
  ext x
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val) (coeff_add f g 1)

theorem shaMap_double_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation)
    (h : f ≫ g = 𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation)
    (x : E.tateShafarevich) :
    shaMap g (shaMap f x) = 2 • x := by
  change ((shaMap g).comp (shaMap f)) x = _
  rw [← shaMap_comp, h, shaMap_add, shaMap_id]
  simp [two_nsmul]

open WeierstrassCurve
open scoped WeierstrassCurve.Affine Classical

abbrev GeometricPoints (E : WeierstrassCurve.Affine K) :=
  (E⁄(AlgebraicClosure K)).Point

/-- Turn a Galois-equivariant additive map of geometric points into a morphism
of the exact topological coefficient representations in the registry. -/
def pointMap (f : GeometricPoints E →+ GeometricPoints F)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints E),
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P)) :
    E.galoisRepresentation ⟶ F.galoisRepresentation := by
  letI : DiscreteTopology E.galoisRepresentation.V := ⟨rfl⟩
  exact TopRep.ofHom (ρ := E.galoisRepresentation.ρ) (σ := F.galoisRepresentation.ρ)
    { toContinuousLinearMap := ⟨f.toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => by ext P; exact equiv σ P }

/-- A pointwise isogeny composition formula gives the same doubling formula on Sha. -/
theorem point_double (f : GeometricPoints E →+ GeometricPoints F)
    (g : GeometricPoints F →+ GeometricPoints E)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K) P,
      g (Affine.Point.map (W' := F) σ.toAlgHom P) =
      Affine.Point.map (W' := E) σ.toAlgHom (g P))
    (h : ∀ P, g (f P) = 2 • P) (x : E.tateShafarevich) :
    shaMap (pointMap g hg) (shaMap (pointMap f hf) x) = 2 • x := by
  apply shaMap_double_comp
  ext P
  exact (h P).trans (two_nsmul P)

/-- The compatible sequence excluded by the registered weak BSD reduction. -/
def HasTower (A : Type*) [AddCommGroup A] : Prop :=
  ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧ ∀ n, (2 : ℕ) • x (n+1) = x n

private theorem map_tower {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (h : ∀ a, g (f a) = (2 : ℕ) • a) :
    HasTower A → HasTower B := by
  rintro ⟨x, hne, hkill, hstep⟩
  have step (n : ℕ) : (2 : ℕ) • f (x (n+1)) = f (x n) := by
    rw [← map_nsmul, hstep]
  by_cases hz : f (x 0) = 0
  · refine ⟨fun n => f (x (n+1)), ?_, (step 0).trans hz, fun n => step (n+1)⟩
    intro h₁
    apply hne
    calc
      x 0 = (2 : ℕ) • x (0+1) := (hstep 0).symm
      _ = g (f (x (0+1))) := (h _).symm
      _ = 0 := (congrArg g h₁).trans g.map_zero
  · exact ⟨fun n => f (x n), hz, by rw [← map_nsmul, hkill, map_zero], step⟩

/-- The no-tower condition for the actual Sha groups is invariant under an equivariant
pair of point homomorphisms whose two composites act as doubling. -/
theorem noTower_iff_of_point_maps (f : GeometricPoints E →+ GeometricPoints F)
    (g : GeometricPoints F →+ GeometricPoints E)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K) P,
      g (Affine.Point.map (W' := F) σ.toAlgHom P) =
      Affine.Point.map (W' := E) σ.toAlgHom (g P))
    (hgf : ∀ P, g (f P) = (2 : ℕ) • P) (hfg : ∀ P, f (g P) = (2 : ℕ) • P) :
    (¬ HasTower E.tateShafarevich) ↔ (¬ HasTower F.tateShafarevich) := by
  let u := shaMap (pointMap (E := E) (F := F) f hf)
  let v := shaMap (pointMap (E := F) (F := E) g hg)
  exact not_congr ⟨map_tower u v (point_double f g hf hg hgf),
    map_tower v u (point_double g f hg hf hfg)⟩

end ShaCoefficientMap
#print axioms ShaCoefficientMap.shaMap
#print axioms ShaCoefficientMap.shaMap_comp
#print axioms ShaCoefficientMap.shaMap_double_comp
#print axioms ShaCoefficientMap.point_double
#print axioms ShaCoefficientMap.noTower_iff_of_point_maps
