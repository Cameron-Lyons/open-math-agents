import research.KotzigThinning

/-! # Extending an existing random object along a common marginal
Finite gluing of probability spaces. Zero-probability atoms may occur in
either space. All live outcomes agree on the common observation. -/
namespace KotzigFiniteCoupling
open Finset KotzigFinishingLaw
variable {Ω Λ A : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq A]

omit [DecidableEq A] in
private theorem point (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (X : Ω → A) (w : Ω) :
    ρ w ≤ prob ρ (fun v => X v=X w) := by
  classical
  unfold prob
  apply le_trans _ (single_le_sum (fun v _ => ?_) (mem_univ w))
  · simp
  · split <;> simp [nn]

/-- The two projections preserve their entire marginal laws, so this
extension can retain all the other variables on the caller's original space. -/
theorem glue (ρ : Ω → ℝ) (σ : Λ → ℝ) (nn : ∀ w, 0 ≤ ρ w) (pos : ∀ z, 0 ≤ σ z)
    (X : Ω → A) (Y : Λ → A)
    (identical : ∀ a, prob ρ (fun w => X w=a) = prob σ (fun z => Y z=a)) :
    ∃ θ : Ω × Λ → ℝ, (∀ w, 0 ≤ θ w) ∧
      (∀ E, prob θ (fun w => E w.1) = prob ρ E) ∧ (∀ E, prob θ (fun w => E w.2) = prob σ E) ∧
      ∀ w, X w.1 ≠ Y w.2 → θ w=0 := by
  classical
  let m a := prob ρ (fun w => X w=a)
  let θ (w : Ω × Λ) := if X w.1=Y w.2 then ρ w.1*σ w.2/m (X w.1) else 0
  have row (w) : (∑ z, θ (w,z)) = ρ w := by
    have eq : (∑ z, θ (w,z)) = (ρ w/m (X w))*m (X w) := by
      apply Eq.trans _ (congrArg (fun a => (ρ w/m (X w))*a) (identical (X w)).symm)
      unfold prob; rw [mul_sum]
      apply sum_congr rfl
      intro z _
      by_cases e : X w = Y z
      · simp only [θ,e,if_true]; ring
      · simp [θ,e,Ne.symm e]
    rw [eq]
    by_cases zero : m (X w)=0
    · have h := point ρ nn X w
      change ρ w ≤ m (X w) at h
      simp [zero,le_antisymm (h.trans_eq zero) (nn w)]
    · exact div_mul_cancel₀ _ zero
  have col (z) : (∑ w, θ (w,z)) = σ z := by
    have eq : (∑ w, θ (w,z)) = (σ z/m (Y z))*m (Y z) := by
      unfold m prob; rw [mul_sum]
      apply sum_congr rfl
      intro w _
      by_cases e : X w = Y z
      · dsimp only [θ,m,prob]; rw [if_pos e,if_pos e,e]; ring
      · simp [θ,e]
    rw [eq]
    by_cases zero : m (Y z)=0
    · have h := (point σ pos Y z).trans_eq (identical _).symm
      change σ z ≤ m (Y z) at h
      simp [zero,le_antisymm (h.trans_eq zero) (pos z)]
    · exact div_mul_cancel₀ _ zero
  refine ⟨θ,fun w => ?_,fun E => ?_,fun E => ?_,fun w ne => if_neg ne⟩
  · dsimp only [θ]; split
    · exact div_nonneg (mul_nonneg (nn _) (pos _)) ((nn _).trans (point ρ nn X _))
    · rfl
  · unfold prob; rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    by_cases e : E w <;> simp [e,row]
  · unfold prob; rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro z _
    by_cases e : E z <;> simp [e,col]

end KotzigFiniteCoupling
