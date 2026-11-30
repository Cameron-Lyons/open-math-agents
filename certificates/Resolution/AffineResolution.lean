import OpenResolution
import Mathlib

/-! A finite affine model that becomes an isomorphism after one nonzero
localization gives a resolution whenever its structure morphism is smooth. -/
namespace ResolutionOpen
open AlgebraicGeometry CategoryTheory
universe u

private theorem open_dominant {Y Z : Scheme.{u}} (i : Y ⟶ Z)
    [IsOpenImmersion i] [Nonempty Y] [PreirreducibleSpace Z] : IsDominant i := by
  constructor
  exact i.opensRange.2.dense (Set.range_nonempty _)

/-- A single nonzero denominator suffices to witness birationality. -/
theorem birational_after_inverting {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] (f : R →+* S) (d : R) (nonzero : f d ≠ 0)
    (away : Function.Bijective (Localization.awayMap f d)) :
    Scheme.BirationalOver (Spec.map (CommRingCat.ofHom f)) (𝟙 _) := by
  let lR := CommRingCat.ofHom (algebraMap R (Localization.Away d))
  let lS := CommRingCat.ofHom (algebraMap S (Localization.Away (f d)))
  let a := CommRingCat.ofHom (Localization.awayMap f d)
  let F := CommRingCat.ofHom f
  let : IsDomain (Localization.Away (f d)) := Localization.Away.isDomain nonzero
  let : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr away
  let i := Spec.map lS
  let j := Spec.map a ≫ Spec.map lR
  let : IsOpenImmersion i := by dsimp [i,lS]; infer_instance
  let : IsOpenImmersion j := by dsimp [j,lR]; infer_instance
  let : IsDominant i := open_dominant i
  let : IsDominant j := open_dominant j
  have square : (lR ≫ a) = (F ≫ lS) := by
    ext x
    change Localization.awayMap f d (algebraMap R (Localization.Away d) x) =
      algebraMap S (Localization.Away (f d)) (f x)
    simp only [Localization.awayMap,IsLocalization.Away.map,IsLocalization.map_eq]
  have eq : (i ≫ Spec.map F) = j := by
    dsimp only [i,j]
    rw [←Spec.map_comp,←Spec.map_comp,square]
  have left : Scheme.BirationalOver j (Spec.map F) := i.birationalOver _ _ eq
  have right : Scheme.BirationalOver j (𝟙 _) := j.birationalOver _ _ (by simp)
  exact left.symm.trans right

theorem affine_resolution {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    {T : Scheme.{u}} (s : Spec (.of R) ⟶ T) (f : R →+* S) (finite : f.Finite)
    (smooth : Smooth (Spec.map (CommRingCat.ofHom f) ≫ s))
    (d : R) (nonzero : f d ≠ 0) (away : Function.Bijective (Localization.awayMap f d)) :
    Scheme.HasResolution s := by
  let : IsFinite (Spec.map (CommRingCat.ofHom f)) := (IsFinite.SpecMap_iff _).mpr finite
  refine ⟨Spec (.of S),Spec.map (CommRingCat.ofHom f),inferInstance,inferInstance,smooth,
    birational_after_inverting f d nonzero away⟩

#print axioms birational_after_inverting
#print axioms affine_resolution
end ResolutionOpen
