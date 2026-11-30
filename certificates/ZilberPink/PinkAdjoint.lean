import DeligneDescent
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Basic

/-! The six adjoint Hodge types and their two filtrations in Pink,
"A Combination of the Conjectures of Mordell–Lang and André–Oort", §2.
The subspaces below are eigenspaces for the explicit torus characters.
Rational descent, an algebraic Lie group and a Shimura domain are separate
ingredients of the definition of a mixed Shimura datum. -/
namespace PinkAdjoint
open DeligneDescent
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
abbrev Torus := ℂˣ × ℂˣ
abbrev Bidegree := ℤ × ℤ
variable (ρ : Representation ℂ Torus V)

def space (b : Bidegree) : Submodule ℂ V :=
  ⨅ z : Torus, Module.End.eigenspace (ρ z) (character b.1 b.2 z : ℂ)

theorem mem_space (b : Bidegree) (x : V) : x ∈ space ρ b ↔
    ∀ z : Torus, ρ z x = (character b.1 b.2 z : ℂ) • x := by
  simp only [space,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]

def allowed (b : Bidegree) : Prop := b=(-1,1) ∨ b=(0,0) ∨ b=(1,-1) ∨
  b=(-1,0) ∨ b=(0,-1) ∨ b=(-1,-1)

def supported : Prop := ∀ b, ¬allowed b → space ρ b=⊥
def spans : Prop := (⨆ b, space ρ b)=⊤
def selected (P : Bidegree → Prop) : Submodule ℂ V := ⨆ b, ⨆ _ : P b, space ρ b
def W (n : ℤ) := selected ρ (fun b => b.1+b.2≤n)
def F (n : ℤ) := selected ρ (fun b => n≤b.1)

private theorem to_selected (P : Bidegree → Prop) (b : Bidegree) (h : P b) :
    space ρ b ≤ selected ρ P := le_iSup_of_le b (le_iSup_of_le h le_rfl)

private theorem selected_le (h : supported ρ) (P : Bidegree → Prop) (S : Submodule ℂ V)
    (inside : ∀ b, allowed b → P b → space ρ b ≤ S) : selected ρ P ≤ S := by
  apply iSup_le
  intro b
  apply iSup_le
  intro hb
  by_cases hA : allowed b
  · exact inside b hA hb
  · rw [h b hA]
    exact bot_le

theorem w_bottom (h : supported ρ) {n : ℤ} (hn : n < -2) : W ρ n=⊥ := by
  apply le_antisymm _ bot_le
  apply selected_le ρ h
  rintro b (rfl|rfl|rfl|rfl|rfl|rfl) hb <;> dsimp at hb <;> omega

theorem w_minus_two (h : supported ρ) : W ρ (-2)=space ρ (-1,-1) := by
  apply le_antisymm _ (to_selected ρ _ _ (by decide))
  apply selected_le ρ h
  rintro b (rfl|rfl|rfl|rfl|rfl|rfl) hb <;> norm_num at hb <;> exact le_rfl

theorem w_minus_one (h : supported ρ) : W ρ (-1) =
    (space ρ (-1,-1) ⊔ space ρ (-1,0)) ⊔ space ρ (0,-1) := by
  apply le_antisymm
  · apply selected_le ρ h
    rintro b (rfl|rfl|rfl|rfl|rfl|rfl) hb <;> norm_num at hb
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
    · exact le_sup_left.trans le_sup_left
  · exact sup_le (sup_le (to_selected ρ _ _ (by decide)) (to_selected ρ _ _ (by decide)))
      (to_selected ρ _ _ (by decide))

theorem w_top (h : supported ρ) (full : spans ρ) {n : ℤ} (hn : 0≤n) : W ρ n=⊤ := by
  apply le_antisymm le_top
  rw [←full]
  apply iSup_le
  intro b
  by_cases hA : allowed b
  · apply to_selected
    rcases hA with h|h|h|h|h|h <;> subst b <;> dsimp <;> omega
  · rw [h b hA]
    exact bot_le

theorem f_one (h : supported ρ) : F ρ 1=space ρ (1,-1) := by
  apply le_antisymm _ (to_selected ρ _ _ (by decide))
  apply selected_le ρ h
  rintro b (rfl|rfl|rfl|rfl|rfl|rfl) hb <;> norm_num at hb <;> exact le_rfl

#print axioms mem_space
#print axioms w_bottom
#print axioms w_minus_two
#print axioms w_minus_one
#print axioms w_top
#print axioms f_one
end
end PinkAdjoint
