import DeligneTorus
import Mathlib.RingTheory.TensorProduct.Maps

/-! Descent and Hodge characters in the coordinates of the
Deligne torus. Pink's convention for (p,q) is z^(-p) * conj(z)^(-q). -/
namespace DeligneDescent
open DeligneTorus
open scoped TensorProduct ComplexConjugate
noncomputable section

def changeScalars {R T : Type*} [CommRing R] [CommRing T] [Algebra ℝ R] [Algebra ℝ T]
    (f : R →ₐ[ℝ] T) : R ⊗[ℝ] ℂ →ₐ[ℝ] T ⊗[ℝ] ℂ :=
  Algebra.TensorProduct.map f (AlgHom.id ℝ ℂ)

def realPoints : Points ℝ ≃* ℂˣ :=
  Units.mapEquiv (Algebra.TensorProduct.lid ℝ ℂ).toRingEquiv.toMulEquiv

theorem natural {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x : A ⊗[ℝ] ℂ) :
    splitHom B (changeScalars (f.restrictScalars ℝ) x) =
      ((f (splitHom A x).1),(f (splitHom A x).2)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp <;> rfl
  | tmul r z => simp [changeScalars,split_tmul]
  | add x y h₁ h₂ => simp [map_add,h₁,h₂]

theorem descent (x : ℂ ⊗[ℝ] ℂ) :
    splitHom ℂ (changeScalars Complex.conjAe.toAlgHom x)=
      (conj (splitHom ℂ x).2,conj (splitHom ℂ x).1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp <;> rfl
  | tmul r z => simp [changeScalars,split_tmul]
  | add x y h₁ h₂ => simp [map_add,h₁,h₂]

theorem real_embedding (z : ℂ) :
    splitHom ℂ (changeScalars (Algebra.ofId ℝ ℂ) ((Algebra.TensorProduct.lid ℝ ℂ).symm z))
      = (z,conj z) := by simp [changeScalars,split_tmul]

theorem fixed_iff (x : ℂ ⊗[ℝ] ℂ) :
    changeScalars Complex.conjAe.toAlgHom x=x ↔
      ∃ z : ℂ, x=changeScalars (Algebra.ofId ℝ ℂ) ((Algebra.TensorProduct.lid ℝ ℂ).symm z) := by
  constructor
  · intro h
    refine ⟨(splitHom ℂ x).1,(split ℂ).injective ?_⟩
    change splitHom ℂ x=_
    erw [real_embedding]
    have he := (congrArg (splitHom ℂ) h).symm.trans (descent x)
    have hs := congrArg Prod.snd he
    exact Prod.ext rfl hs
  · rintro ⟨z,rfl⟩
    apply (split ℂ).injective
    change splitHom ℂ _=splitHom ℂ _
    rw [descent,real_embedding]
    simp

def character (p q : ℤ) : ℂˣ × ℂˣ →* ℂˣ where
  toFun z := z.1^(-p)*z.2^(-q)
  map_one' := by simp
  map_mul' a b := by simp [mul_zpow]; ac_rfl

theorem real_character (p q : ℤ) (z : ℂˣ) :
    character p q (z,Units.map Complex.conjAe.toMonoidHom z) =
      z^(-p)*(Units.map Complex.conjAe.toMonoidHom z)^(-q) := rfl

theorem weight_character (p q : ℤ) (z : ℂˣ) :
    character p q (splitPoints ℂ (weight ℂ z))=z^(-(p+q)) := by
  rw [split_weight]
  change z^(-p)*z^(-q)=_
  rw [←zpow_add,neg_add]

#print axioms natural
#print axioms descent
#print axioms fixed_iff
#print axioms weight_character
end
end DeligneDescent
