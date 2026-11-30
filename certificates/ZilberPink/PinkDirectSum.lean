import PinkAdjoint
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.NormNum

/-! The six allowed adjoint Hodge types already separate at the single torus
point (2,3). Thus the spanning condition is an internal direct sum, even
without assuming finite dimensionality of the representation. -/
namespace PinkDirectSum
open PinkAdjoint DeligneDescent
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Torus V)
abbrev Grade := {b : Bidegree // allowed b}
private def point : Torus := (Units.mk0 (2:ℂ) (by norm_num), Units.mk0 (3:ℂ) (by norm_num))
private def value (b : Grade) : ℂ := character b.1.1 b.1.2 point

private theorem separates : Function.Injective value := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ e
  apply Subtype.ext
  change a = b
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | norm_num [value,point,character] at e

theorem independent : iSupIndep fun b : Grade => space ρ b.val := by
  have h := (Module.End.eigenspaces_iSupIndep (ρ point)).comp separates
  exact h.mono (fun b => iInf_le _ point)

theorem full (hs : supported ρ) (ht : spans ρ) : (⨆ b : Grade, space ρ b.val)=⊤ := by
  apply le_antisymm le_top
  rw [←ht]
  apply iSup_le
  intro b
  by_cases h : allowed b
  · exact le_iSup (fun c : Grade => space ρ c.val) ⟨b,h⟩
  · rw [hs b h]; exact bot_le

theorem internal (hs : supported ρ) (ht : spans ρ) :
    DirectSum.IsInternal (fun b : Grade => space ρ b.val) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent ρ) (full ρ hs ht)

#print axioms independent
#print axioms internal
end
end PinkDirectSum
