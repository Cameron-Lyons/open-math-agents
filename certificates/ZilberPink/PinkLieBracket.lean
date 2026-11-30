import PinkAdjoint
import Mathlib.Algebra.Lie.Ideal

/-! The two filtrations of a bracket-equivariant Deligne torus action are
compatible with the adjoint Lie bracket. At Pink's six allowed types the
weight −1 Lie ideal is nilpotent of class at most two. -/
namespace PinkLieBracket
open PinkAdjoint DeligneDescent
noncomputable section
variable {V : Type*} [LieRing V] [LieAlgebra ℂ V] (ρ : Representation ℂ Torus V)

def equivariant : Prop := ∀ z : Torus, ∀ x y : V, ρ z ⁅x,y⁆ = ⁅ρ z x,ρ z y⁆

private theorem characters_mul (b c : Bidegree) (z : Torus) :
    character b.1 b.2 z * character c.1 c.2 z = character (b.1+c.1) (b.2+c.2) z := by
  change (z.1 ^ (-b.1) * z.2 ^ (-b.2)) * (z.1 ^ (-c.1) * z.2 ^ (-c.2)) =
    z.1 ^ (-(b.1+c.1)) * z.2 ^ (-(b.2+c.2))
  rw [neg_add,neg_add,zpow_add,zpow_add]
  ac_rfl

theorem homogeneous (h : equivariant ρ) (b c : Bidegree) {x y : V}
    (hx : x ∈ space ρ b) (hy : y ∈ space ρ c) : ⁅x,y⁆ ∈ space ρ (b+c) := by
  apply (mem_space ρ _ _).2
  intro z
  rw [h, (mem_space ρ _ _).1 hx z, (mem_space ρ _ _).1 hy z,smul_lie,lie_smul,smul_smul]
  exact congrArg (fun t : ℂ => t • ⁅x,y⁆) (congrArg Units.val (characters_mul b c z))

private theorem selected_ind {D : Bidegree → Prop} {P : V → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hg : ∀ b, D b → ∀ x ∈ space ρ b, P x) {x : V} (hx : x ∈ selected ρ D) : P x := by
  refine Submodule.iSup_induction (motive:=P) (fun b => ⨆ _ : D b, space ρ b) hx ?_ hz ha
  intro b v hv
  exact Submodule.iSup_induction (motive:=P) (fun _ : D b => space ρ b) hv (fun hb => hg b hb) hz ha

private theorem selected_bracket (h : equivariant ρ) {A B C : Bidegree → Prop}
    (hc : ∀ b c, A b → B c → C (b+c)) {x y : V}
    (hx : x ∈ selected ρ A) (hy : y ∈ selected ρ B) : ⁅x,y⁆ ∈ selected ρ C := by
  refine selected_ind ρ (P:=fun v => ⁅v,y⁆ ∈ selected ρ C) (by simp)
    (fun v w hv hw => by simpa only [add_lie] using (selected ρ C).add_mem hv hw) ?_ hx
  intro b hb u hu
  refine selected_ind ρ (P:=fun v => ⁅u,v⁆ ∈ selected ρ C) (by simp)
    (fun v w hv hw => by simpa only [lie_add] using (selected ρ C).add_mem hv hw) ?_ hy
  intro c hc' v hv
  exact (le_iSup_of_le (b+c) (le_iSup_of_le (hc b c hb hc') le_rfl) :
    space ρ (b+c) ≤ selected ρ C) (homogeneous ρ h b c hu hv)

theorem weight_bracket (h : equivariant ρ) {i j : ℤ} {x y : V}
    (hx : x ∈ W ρ i) (hy : y ∈ W ρ j) : ⁅x,y⁆ ∈ W ρ (i+j) := by
  apply selected_bracket ρ h (A:=fun b => b.1+b.2≤ i) (B:=fun b => b.1+b.2≤ j)
    (C:=fun b => b.1+b.2≤ i+j) _ hx hy
  intro b c hb hc
  change b.1+c.1+(b.2+c.2) ≤ i+j
  omega

theorem hodge_bracket (h : equivariant ρ) {i j : ℤ} {x y : V}
    (hx : x ∈ F ρ i) (hy : y ∈ F ρ j) : ⁅x,y⁆ ∈ F ρ (i+j) :=
  selected_bracket ρ h (A:=fun b => i≤b.1) (B:=fun b => j≤b.1)
    (C:=fun b => i+j≤b.1) (fun _ _ hb hc => add_le_add hb hc) hx hy

def weightIdeal (h : equivariant ρ) (hs : supported ρ) (ht : spans ρ) (i : ℤ) : LieIdeal ℂ V where
  __ := W ρ i
  lie_mem {x y} hy := by
    have hx : x ∈ W ρ 0 := by rw [w_top ρ hs ht le_rfl]; exact Submodule.mem_top
    change ⁅x,y⁆ ∈ W ρ i
    change y ∈ W ρ i at hy
    simpa only [zero_add] using weight_bracket ρ h hx hy

theorem central (h : equivariant ρ) (hs : supported ρ) {x y : V}
    (hx : x ∈ W ρ (-1)) (hy : y ∈ W ρ (-2)) : ⁅x,y⁆ = 0 := by
  have hxy := weight_bracket ρ h hx hy
  rw [w_bottom ρ hs (by decide : (-1:ℤ) + (-2) < -2)] at hxy
  exact hxy

theorem two_step (h : equivariant ρ) (hs : supported ρ) {x y z : V}
    (hx : x ∈ W ρ (-1)) (hy : y ∈ W ρ (-1)) (hz : z ∈ W ρ (-1)) : ⁅x,⁅y,z⁆⁆ = 0 := by
  have inner := weight_bracket ρ h (i := -1) (j := -1) (x := y) (y := z) hy hz
  rw [show (-1:ℤ)+(-1) = -2 by decide] at inner
  exact central ρ h hs (x:=x) (y:=⁅y,z⁆) hx inner

#print axioms homogeneous
#print axioms weightIdeal
#print axioms hodge_bracket
#print axioms two_step
end
end PinkLieBracket
