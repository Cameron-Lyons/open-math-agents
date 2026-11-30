import VectorGroupScheme
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! The vector quotient and closed central kernel of the represented group.
All squares are taken in schemes, so the fiber description includes
nonreduced test schemes. -/
namespace CentralFiber
open CategoryTheory Limits AlgebraicGeometry AffineSpace
universe u
noncomputable section
variable {I J : Type u} {S : Scheme.{u}}

def prV (I J : Type u) (S : Scheme.{u}) : 𝔸(I ⊕ J; S) ⟶ 𝔸(I; S) :=
  reindex Sum.inl S
def prU (I J : Type u) (S : Scheme.{u}) : 𝔸(I ⊕ J; S) ⟶ 𝔸(J; S) :=
  reindex Sum.inr S
def zero (I : Type u) (S : Scheme.{u}) : S ⟶ 𝔸(I; S) :=
  homOfVector (𝟙 S) (fun _ => 0)
def incl (I J : Type u) (S : Scheme.{u}) : 𝔸(J; S) ⟶ 𝔸(I ⊕ J; S) :=
  homOfVector (𝔸(J; S) ↘ S) (Sum.elim (fun _ => 0) (coord S))

theorem space_product : IsPullback (prV I J S) (prU I J S) (𝔸(I; S) ↘ S) (𝔸(J; S) ↘ S) := by
  apply IsPullback.mk'
  · simp [prV,prU]
  · intro T f g hv hu
    apply hom_ext
    · have e := congrArg (· ≫ (𝔸(I; S) ↘ S)) hv
      simpa [Category.assoc,prV] using e
    · rintro (i|j)
      · have e := congrArg (fun h : T ⟶ 𝔸(I; S) => h.appTop (coord S i)) hv
        simpa only [prV,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,reindex_appTop_coord] using e
      · have e := congrArg (fun h : T ⟶ 𝔸(J; S) => h.appTop (coord S j)) hu
        simpa only [prU,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,reindex_appTop_coord] using e
  · intro T f g h
    refine ⟨homOfVector (f ≫ (𝔸(I; S) ↘ S))
      (Sum.elim (fun i => f.appTop (coord S i)) (fun j => g.appTop (coord S j))), ?_, ?_⟩
    · apply hom_ext
      · simp [prV]
      · intro i; simp only [prV,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,reindex_appTop_coord,homOfVector_appTop_coord]; rfl
    · apply hom_ext
      · simpa [prU] using h
      · intro j; simp only [prU,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,reindex_appTop_coord,homOfVector_appTop_coord]; rfl

theorem incl_prU : incl I J S ≫ prU I J S = 𝟙 _ := by
  apply hom_ext
  · simp [incl,prU]
  · intro j; simp only [incl,prU,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,reindex_appTop_coord,homOfVector_appTop_coord]; rfl

theorem incl_prV : incl I J S ≫ prV I J S = (𝔸(J; S) ↘ S) ≫ zero I S := by
  apply hom_ext
  · simp [incl,prV,zero]
  · intro i; simp only [incl,prV,zero,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,reindex_appTop_coord,homOfVector_appTop_coord,map_zero]; rfl

theorem zero_fiber : IsPullback (incl I J S) (𝔸(J; S) ↘ S) (prV I J S) (zero I S) := by
  apply IsPullback.mk' incl_prV
  · intro T a b h _
    simpa only [Category.assoc,incl_prU,Category.comp_id] using
      congrArg (· ≫ prU I J S) h
  · intro T a b h
    refine ⟨a ≫ prU I J S,?_,?_⟩
    · apply space_product.hom_ext
      · rw [Category.assoc,incl_prV,h]
        simp only [Category.assoc,prU,reindex_over_assoc]
        have e := congrArg (· ≫ (𝔸(I; S) ↘ S)) h
        have hb : a ≫ (𝔸(I ⊕ J; S) ↘ S) = b := by simpa [prV,zero,Category.assoc] using e
        rw [←Category.assoc,hb]
      · simp [Category.assoc,incl_prU]
    · have e := congrArg (· ≫ (𝔸(I; S) ↘ S)) h
      simpa [prV,prU,zero,Category.assoc] using e

theorem kernel_closed : IsClosedImmersion (incl I J S) := by
  have h : IsClosedImmersion (zero I S ≫ (𝔸(I;S) ↘ S)) := by
    rw [zero,homOfVector_over]; infer_instance
  have hz : IsClosedImmersion (zero I S) := IsClosedImmersion.of_comp _ (𝔸(I;S) ↘ S)
  exact MorphismProperty.of_isPullback (P:=@IsClosedImmersion) zero_fiber.flip hz

theorem quotient_surjective : Surjective (prV I J S) :=
  MorphismProperty.of_isPullback (P:=@Surjective) space_product.flip inferInstance

#print axioms zero_fiber
#print axioms kernel_closed
#print axioms quotient_surjective
end
end CentralFiber
