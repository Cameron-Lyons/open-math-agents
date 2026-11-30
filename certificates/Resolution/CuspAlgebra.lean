import Mathlib

/-! The affine cusp over any field: its polynomial model is finite and
becomes an isomorphism after inverting the conductor element X². -/
namespace CuspModel
open Polynomial
variable (k : Type*) [Field k]

/-- The coordinate algebra k + X² k[X] of the cusp parametrized by (X²,X³). -/
def cusp : Subalgebra k k[X] where
  carrier := {p | p.coeff 1 = 0}
  algebraMap_mem' a := by simp
  mul_mem' := by intro a b ha hb; change (a*b).coeff 1 = 0; rw [mul_coeff_one]; simp_all
  add_mem' := by intro a b ha hb; change (a+b).coeff 1 = 0; simp_all

@[simp] theorem mem_cusp (p : k[X]) : p ∈ cusp k ↔ p.coeff 1 = 0 := Iff.rfl

noncomputable def inclusion : cusp k →+* k[X] := (cusp k).val.toRingHom
noncomputable def conductor : cusp k := ⟨X^2,by simp [mem_cusp,coeff_X_pow]⟩

theorem conductor_nonzero : conductor k ≠ 0 := by
  intro h
  have e := congrArg (fun v : cusp k => (v : k[X])) h
  exact (pow_ne_zero 2 (X_ne_zero : (X:k[X]) ≠ 0)) e

theorem conductor_multiple (p : k[X]) : X^2*p ∈ cusp k := by
  rw [mem_cusp,pow_two,mul_assoc,coeff_X_mul]
  simp

theorem finite_model : Module.Finite (cusp k) k[X] := by
  classical
  refine ⟨⟨{1,X},le_antisymm le_top ?_⟩⟩
  intro p _
  let c := C (p.coeff 1)
  have hc : c ∈ cusp k := by simp [c]
  have hp : p-c*X ∈ cusp k := by simp [c]
  let M := Submodule.span (cusp k) ({1,X} : Set k[X])
  have h1 : (1:k[X]) ∈ M := Submodule.subset_span (by simp)
  have hx : (X:k[X]) ∈ M := Submodule.subset_span (by simp)
  have m1 := M.smul_mem (⟨p-c*X,hp⟩ : cusp k) h1
  have m2 := M.smul_mem (⟨c,hc⟩ : cusp k) hx
  change (p-c*X)*1 ∈ M at m1
  change c*X ∈ M at m2
  simpa using M.add_mem m1 m2

theorem localized_bijective :
    Function.Bijective (Localization.awayMap (inclusion k) (conductor k)) := by
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro a h
    have az : a=0 := Subtype.ext h
    exact ⟨0,by simp [az]⟩
  · apply Localization.awayMap_surjective_iff.mpr
    intro p
    exact ⟨⟨X^2*p,conductor_multiple k p⟩,1,by simp [inclusion,conductor]⟩

#print axioms finite_model
#print axioms localized_bijective
end CuspModel
