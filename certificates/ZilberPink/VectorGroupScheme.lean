import VectorExtension
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! Pink's vector extension as a relative affine group scheme.
The functor of points is computed on every scheme over the base, using
its global sections. Taking the base Spec ℚ and c=Ψ/2 gives the
class-two unipotent group from Pink, dissertation §2. -/
namespace VectorGroupScheme
open AlgebraicGeometry CategoryTheory Opposite VectorExtension
universe u
noncomputable section
variable {I J : Type u} [Fintype I] {S : Scheme.{u}}
variable (c : Coeff I J Γ(S,⊤))

def pulled (T : Over S) : Coeff I J Γ(T.left,⊤) :=
  fun k i j => T.hom.appTop (c k i j)

def restriction {X Y : Over S} (f : X ⟶ Y) : Point (pulled c Y) →* Point (pulled c X) :=
  VectorExtension.map f.left.appTop.hom (fun k i j => by
    change (Y.hom.appTop ≫ f.left.appTop) (c k i j) = X.hom.appTop (c k i j)
    rw [← Scheme.Hom.comp_appTop,Over.w])

def functor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (Point (pulled c X.unop))
  map f := GrpCat.ofHom (restriction c f.unop)
  map_id X := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext <;> funext k <;> rfl
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Point.ext <;> funext k <;> rfl

def ambient (I J : Type u) (S : Scheme.{u}) : Over S :=
  Over.mk (𝔸(I ⊕ J; S) ↘ S)

def chart (T : Over S) : (T ⟶ ambient I J S) ≃ Point (pulled c T) where
  toFun f := ⟨fun i => f.left.appTop (AffineSpace.coord S (.inl i : I ⊕ J)),
    fun k => f.left.appTop (AffineSpace.coord S (.inr k : I ⊕ J))⟩
  invFun P := Over.homMk (AffineSpace.homOfVector T.hom (Sum.elim P.v P.u)) (by
    exact AffineSpace.homOfVector_over _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over _ _).trans (Over.w f).symm
    · intro i; cases i <;> exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv p := by
    apply Point.ext <;> funext k <;> exact AffineSpace.homOfVector_appTop_coord _ _ _

def represented : (functor c ⋙ forget _).RepresentableBy (ambient I J S) where
  homEquiv := chart c _
  homEquiv_comp f g := by apply Point.ext <;> funext k <;> rfl

@[instance_reducible] def groupScheme : GrpObj (ambient I J S) :=
  GrpObj.ofRepresentableBy _ (functor c) (represented c)

def groupPointsIso : letI := groupScheme c
    yonedaGrpObj (ambient I J S) ≅ functor c :=
  yonedaGrpObjIsoOfRepresentableBy _ _ (represented c)

theorem locallyFinitePresentation [Finite J] : LocallyOfFinitePresentation (ambient I J S).hom := by
  change LocallyOfFinitePresentation (𝔸(I ⊕ J; S) ↘ S)
  infer_instance

theorem geometricallyIntegral : GeometricallyIntegral (ambient I J S).hom := by
  change GeometricallyIntegral (𝔸(I ⊕ J; S) ↘ S)
  infer_instance

/-- Rational specialization. If Ψ is alternating, the commutator is Ψ. -/
@[instance_reducible] def rational {I J : Type} [Fintype I] (Ψ : Coeff I J ℚ) :
    GrpObj (ambient I J (Spec (.of ℚ))) :=
  groupScheme (S := Spec (.of ℚ)) (fun k i j =>
    (Scheme.ΓSpecIso (.of ℚ)).inv ((1/2 : ℚ) * Ψ k i j))

#print axioms rational
#print axioms groupScheme
#print axioms groupPointsIso
end
end VectorGroupScheme
