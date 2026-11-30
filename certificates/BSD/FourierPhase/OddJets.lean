import Mathlib

/-! An entire complex function is even exactly when its central odd coefficients vanish. -/
namespace BSDPhase
open Filter
open scoped Topology

theorem even_of_odd_jets {F : ℂ → ℂ} (entire : ∀ z, AnalyticAt ℂ F z)
    (jets : ∀ k : ℕ, Odd k → iteratedDeriv k F 0 = 0) :
    ∀ z, F (-z) = F z := by
  let R := fun z : ℂ => F (-z)
  have ar (z : ℂ) : AnalyticAt ℂ R z := (entire _).comp (by fun_prop : AnalyticAt ℂ (fun t : ℂ => -t) z)
  have az : AnalyticAt ℂ (R-F) 0 := (ar 0).sub (entire 0)
  have top : analyticOrderAt (R-F) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero az).mpr
    intro k _
    rw [iteratedDeriv_sub (ar 0).contDiffAt (entire 0).contDiffAt]
    change iteratedDeriv k (fun z : ℂ => F (-z)) 0 - iteratedDeriv k F 0 = 0
    rw [iteratedDeriv_comp_neg,neg_zero,smul_eq_mul]
    rcases Nat.even_or_odd k with h | h
    · simp [h.neg_one_pow]
    · simp [jets k h]
  have germ : R =ᶠ[𝓝 0] F := (analyticOrderAt_eq_top.mp top).mono (fun z h => sub_eq_zero.mp h)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => ar z) (fun z _ => entire z) germ)

theorem odd_jets_of_even {F : ℂ → ℂ} (h : ∀ z, F (-z) = F z) (k : ℕ)
    (odd : Odd k) : iteratedDeriv k F 0 = 0 := by
  have q := congrArg (fun G : ℂ → ℂ => iteratedDeriv k G 0) (funext h)
  change iteratedDeriv k (fun z => F (-z)) 0 = iteratedDeriv k F 0 at q
  rw [iteratedDeriv_comp_neg,neg_zero,smul_eq_mul,odd.neg_one_pow,neg_one_mul] at q
  linear_combination -q / 2

#print axioms even_of_odd_jets
#print axioms odd_jets_of_even
end BSDPhase
