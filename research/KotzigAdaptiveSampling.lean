import research.KotzigReservoirEnlargement

/-! # Sampling a fresh field whose implementation depends on the old outcome -/
namespace KotzigAdaptiveSampling
open Finset KotzigCoupling KotzigFinishingLaw KotzigThinning
variable {Ω Z A : Type*} [Fintype Ω] [Fintype Z] [Fintype A] [DecidableEq A]

noncomputable def joint (ρ : Ω → ℝ) (σ : Z → ℝ) (w : Ω × Z) := ρ w.1*σ w.2

theorem integrate (ρ : Ω → ℝ) (σ : Z → ℝ) (E : Ω × Z → Prop) :
    prob (joint ρ σ) E = ∑ w, ρ w * prob σ (fun z => E (w,z)) := by
  classical
  unfold prob
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro w _
  rw [mul_sum]; apply sum_congr rfl; intro z _
  by_cases yes : E (w,z) <;> simp [yes,joint]

theorem mask_law (ρ : Ω → ℝ) (σ : Z → ℝ) (X : Ω → A → Bool) (Y : Ω → Z → A → Bool) (q r : A → ℝ)
    (xlaw : HasLaw ρ X q) (ylaw : ∀ w, HasLaw σ (Y w) r) :
    HasLaw (joint ρ σ) (fun w => masked true (X w.1) (Y w.1 w.2)) (fun i => q i*r i) := by
  intro E
  have ref := thin_law ρ X q r xlaw true E
  apply Eq.trans _ (by simpa using ref)
  change prob (joint ρ σ) _ = prob (joint ρ (weight r)) _
  rw [integrate,integrate]; apply sum_congr rfl; intro w _
  exact congrArg (ρ w * ·) (ylaw w (fun z => E (masked true (X w) z)))

/-- The contribution of outcomes satisfying a core condition is at most
the common conditional failure bound. -/
theorem conditional_bound (ρ : Ω → ℝ) (σ : Z → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (norm : ∑ w, ρ w=1) (good : Ω → Prop) (E : Ω × Z → Prop) (b : ℝ) (b0 : 0 ≤ b)
    (bound : ∀ w, good w → prob σ (fun z => E (w,z)) ≤ b) :
    prob (joint ρ σ) (fun w => good w.1 ∧ E w) ≤ b := by
  classical
  rw [integrate]
  calc
    _ ≤ ∑ w, ρ w*b := by
      apply sum_le_sum; intro w _
      apply mul_le_mul_of_nonneg_left _ (nn w)
      by_cases ok : good w
      · simpa [ok] using bound w ok
      · simpa [ok,prob] using b0
    _ = b := by rw [← sum_mul,norm,one_mul]

end KotzigAdaptiveSampling

