import Mathlib

/-! The group-theoretic step toward the quadratic residue-extension point count.
F represents geometric points acted on by a Frobenius endomorphism. The
surjectivity hypothesis is the geometric Lang-isogeny input. -/
namespace QuadraticFrobenius
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A section of a surjection translates every fiber into its kernel.
This is an equivalence of sets; the section need not be additive. -/
noncomputable def kernelFibers (f : A →+ B) (g : B →+ C) (hf : Function.Surjective f) :
    (g.comp f).ker ≃ g.ker × f.ker := by
  classical
  let s (b : B) := (hf b).choose
  have hs (b : B) : f (s b) = b := (hf b).choose_spec
  exact {
    toFun := fun x => (⟨f x,x.property⟩,⟨x.1-s (f x),by
      change f (x.1-s (f x))=0
      rw [map_sub,hs,sub_self]⟩)
    invFun := fun y => ⟨y.2.1+s y.1.1, by
      change g (f (y.2.1+s y.1.1)) = 0
      rw [map_add,show f y.2.1=0 from y.2.property,zero_add,hs]
      exact y.1.property⟩
    left_inv := fun x => by apply Subtype.ext; exact sub_add_cancel _ _
    right_inv := fun y => by
      have h : f (y.2.1 + s y.1.1) = y.1.1 := by rw [map_add, show f y.2.1 = 0 from y.2.property,zero_add,hs]
      apply Prod.ext
      · exact Subtype.ext h
      · apply Subtype.ext
        change y.2.1+s y.1.1 - s (f (y.2.1+s y.1.1)) = y.2.1
        rw [h,add_sub_cancel_right]
  }

variable (F : A →+ A)
private theorem factor_apply (x : A) :
    ((F - AddMonoidHom.id A).comp (F + AddMonoidHom.id A)) x = F (F x) - x := by
  simp; abel

/-- The fixed points of F² number the product of fixed and anti-fixed points
of F. This uses no division by two and hence counts two-torsion correctly. -/
theorem count (lang : Function.Surjective (fun x : A => F (F x) - x)) :
    Nat.card {x : A // F (F x) = x} =
      Nat.card {x : A // F x = x} * Nat.card {x : A // F x = -x} := by
  let p := F + AddMonoidHom.id A
  let m := F - AddMonoidHom.id A
  have onto : Function.Surjective p := by
    intro b
    obtain ⟨x,hx⟩ := lang b
    refine ⟨F x-x,?_⟩
    change F (F x-x) + (F x-x) = b
    rw [map_sub,← hx]
    abel
  have e1 : {x : A // F (F x)=x} ≃ (m.comp p).ker :=
    Equiv.subtypeEquivRight fun x => by change _ ↔ ((F-AddMonoidHom.id A).comp (F+AddMonoidHom.id A)) x=0; rw [factor_apply,sub_eq_zero]
  have e2 : m.ker ≃ {x : A // F x=x} := Equiv.subtypeEquivRight fun x => by change F x-x=0 ↔ _; exact sub_eq_zero
  have e3 : p.ker ≃ {x : A // F x= -x} := Equiv.subtypeEquivRight fun x => by change F x+x=0 ↔ _; exact add_eq_zero_iff_eq_neg
  rw [Nat.card_congr (e1.trans (kernelFibers p m onto)), Nat.card_prod, Nat.card_congr e2, Nat.card_congr e3]

#print axioms count
end QuadraticFrobenius
