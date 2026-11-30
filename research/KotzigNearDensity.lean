import research.KotzigNearEmbeddingFinite
import research.KotzigStarRemainder

/-! # Explicit density budgets using the original tree's retained core -/
namespace KotzigNearDensity

theorem budgets (n N a₁ a₂ a₃ a₄ d k P e η β : ℝ)
    (n0 : 0 < n) (P0 : 0 < P) (e0 : 0 ≤ e) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (β0 : 0 < β) (βP : β < P/4) (βe : β ≤ e/2) (βη : β ≤ η*e)
    (a₁0 : 0 ≤ a₁) (a₂0 : 0 < a₂) (h₁ : a₁ ≤ a₂) (h₂ : a₂ ≤ a₃)
    (h₃ : a₃ ≤ a₄) (h₄ : a₄ ≤ N) (order : N ≤ (1-e)*n)
    (small : d*a₁ ≤ n) (hierarchy : k+2 ≤ P*d/4) (large : 2 ≤ P*n/4)
    (retained : P*n ≤ 2*(n+1-a₂)+(k+2)*a₁) :
    let p := 1-a₂/n
    let p₃ := (a₃-a₂)/n
    let p₅ := (N-a₄)/n
    β < p ∧ p < 1 ∧ P/4 ≤ p ∧
    0 ≤ p₃ ∧ p₃ ≤ 1 ∧ 0 ≤ p₅ ∧ p₅ ≤ 1 ∧
    p₃/2+p₅/2+P/24 ≤ p-β ∧ p₃+p₅+(1-η)*e ≤ p-β := by
  have Nn : N ≤ n := by nlinarith
  have err : (k+2)*a₁ ≤ P*n/4 := by
    have x := mul_le_mul_of_nonneg_right hierarchy a₁0
    have y := mul_le_mul_of_nonneg_left small (show 0 ≤ P/4 by positivity)
    nlinarith
  have lower : P/4 ≤ 1-a₂/n := by
    apply (mul_le_mul_iff_left₀ n0).mp
    rw [sub_mul,div_mul_cancel₀ _ n0.ne']
    nlinarith
  have upper : 1-a₂/n < 1 := by have := div_pos a₂0 n0; linarith
  have s₃ : 0 ≤ (a₃-a₂)/n := div_nonneg (sub_nonneg.mpr h₂) n0.le
  have s₅ : 0 ≤ (N-a₄)/n := div_nonneg (sub_nonneg.mpr h₄) n0.le
  have u₃ : (a₃-a₂)/n ≤ 1 := (div_le_one n0).mpr (by linarith)
  have u₅ : (N-a₄)/n ≤ 1 := (div_le_one n0).mpr (by linarith)
  have sum : (a₃-a₂)/n+(N-a₄)/n ≤ (1-a₂/n)-e := by
    apply (mul_le_mul_iff_left₀ n0).mp
    rw [add_mul,sub_mul,sub_mul,div_mul_cancel₀ _ n0.ne',div_mul_cancel₀ _ n0.ne',
      div_mul_cancel₀ _ n0.ne']
    nlinarith
  refine ⟨βP.trans_le lower,upper,lower,s₃,u₃,s₅,u₅,?_,?_⟩
  · nlinarith
  · nlinarith

end KotzigNearDensity
