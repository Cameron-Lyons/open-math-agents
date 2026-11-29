import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic

namespace BSDQuadratic

variable {M : Type*} [AddCommGroup M]

/-- Fixed points of an integral linear involution. -/
abbrev plus (s : M →ₗ[ℤ] M) : Submodule ℤ M := (s-LinearMap.id).ker

/-- Anti-fixed points. The two eigengroups can intersect in 2-torsion. -/
abbrev minus (s : M →ₗ[ℤ] M) : Submodule ℤ M := (LinearMap.id+s).ker

theorem plus_iff (s : M →ₗ[ℤ] M) (x : M) : x∈plus s ↔ s x=x := by
  change s x-x=0 ↔ _
  exact sub_eq_zero

theorem minus_iff (s : M →ₗ[ℤ] M) (x : M) : x∈minus s ↔ s x= -x := by
  change x+s x=0 ↔ _
  constructor <;> intro h <;> abel_nf at * <;> try grind

/-- Integral rank additivity holds even for Mordell–Weil groups with 2-torsion.
The quotient of the fixed lattice by the trace image is annihilated by 2. -/
theorem rank_split [Module.Finite ℤ M] (s : M →ₗ[ℤ] M) (ss : ∀ x, s (s x)=x) :
    Module.finrank ℤ M = Module.finrank ℤ (plus s) + Module.finrank ℤ (minus s) := by
  let tr : M →ₗ[ℤ] plus s := (LinearMap.id+s).codRestrict (plus s) (fun x =>
    (plus_iff s _).2 (by change s (x+s x)=x+s x; rw [map_add,ss,add_comm]))
  have ker : tr.ker=minus s := LinearMap.ker_codRestrict _ _ _
  have killed (y : (plus s) ⧸ tr.range) : (2:ℤ) • y=0 := by
    obtain ⟨p,rfl⟩ := tr.range.mkQ_surjective y
    rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    refine ⟨p,?_⟩
    apply Subtype.ext
    change p.val + s p.val = (2:ℤ) • p.val
    rw [(plus_iff s p.val).mp p.property,two_zsmul]
  have rank0 : Module.rank ℤ ((plus s) ⧸ tr.range)=0 :=
    rank_eq_zero_iff.mpr fun y => ⟨2,by decide,killed y⟩
  have zero : Module.finrank ℤ ((plus s) ⧸ tr.range)=0 := by simp [Module.finrank,rank0]
  have fixedrank := tr.range.finrank_quotient_add_finrank
  rw [zero,zero_add] at fixedrank
  have split := tr.ker.finrank_quotient_add_finrank
  rw [tr.quotKerEquivRange.finrank_eq,ker,fixedrank] at split
  exact split.symm

/-- A quadratic twisting isomorphism exchanges the fixed and anti-fixed subgroups. -/
noncomputable def antiEquiv {T : Type*} [AddCommGroup T] (t : T →ₗ[ℤ] T) (s : M →ₗ[ℤ] M)
    (j : T ≃ₗ[ℤ] M) (anti : ∀ x, j (t x)= -s (j x)) : plus t ≃ₗ[ℤ] minus s where
  toFun := fun x => ⟨j x, (minus_iff s _).mpr (by
    have h := anti x.val
    rw [(plus_iff t _).mp x.property] at h
    exact neg_eq_iff_eq_neg.mp h.symm)⟩
  invFun := fun y => ⟨j.symm y, (plus_iff t _).mpr (by
    apply j.injective
    rw [anti,j.apply_symm_apply,(minus_iff s _).mp y.property,neg_neg])⟩
  left_inv := fun x => Subtype.ext (j.symm_apply_apply x.val)
  right_inv := fun y => Subtype.ext (j.apply_symm_apply y.val)
  map_add' := fun x y => Subtype.ext (j.map_add x.val y.val)
  map_smul' := fun r x => Subtype.ext (j.map_smul r x.val)

#print axioms antiEquiv
#print axioms rank_split
end BSDQuadratic
