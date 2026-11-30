import research.KotzigSmallTreeOccupancy

/-! # Vertex and colour marginal laws of a joint product field -/
namespace KotzigFieldProjection
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw

theorem colour_mass {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (c p : ℝ) (E : (K → Bool) → Prop) :
    mass (rates (V:=V) c p) (fun w => E (fun k => w (.inl k))) = prob (bitMass c) E := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow K V Bool).symm
  unfold mass prob
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have fac (k : K → Bool) (v : V → Bool) :
      weight (rates c p) (e (k,v)) = bitMass c k * bitMass p v := by
    unfold weight bitMass
    rw [Fintype.prod_sum_type]
    rfl
  have atC (k : K → Bool) (v : V → Bool) : (fun i => e (k,v) (.inl i))=k := rfl
  simp_rw [atC,fac]
  have norm := bit_cylinders (A:=V) p ∅
  simp at norm
  apply sum_congr rfl
  intro k _
  by_cases h : E k <;> simp [h,← mul_sum,norm]

theorem marginals {K V Ω : Type*} [Fintype K] [Fintype V] [Fintype Ω]
    [DecidableEq K] [DecidableEq V] (ρ : Ω → ℝ) (W : Ω → K ⊕ V → Bool) (c p : ℝ)
    (law : HasLaw ρ W (rates c p)) :
    HasLaw ρ (fun w v => W w (.inr v)) (fun _ => p) ∧
    HasLaw ρ (fun w k => W w (.inl k)) (fun _ => c) := by
  constructor
  · intro E
    exact (law _).trans (KotzigSmallTreeOccupancy.vertex_law c p E)
  · intro E
    exact (law _).trans (colour_mass c p E)

end KotzigFieldProjection
