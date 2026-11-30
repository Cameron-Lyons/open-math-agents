import FiniteJet

/-! Central Taylor jets of an analytic L-function and its reflection-symmetric completion. -/
namespace BSDJet
open Filter
open scoped Topology

/-- Reflection determines all derivatives of the parity opposite to the sign. -/
theorem forced_zero {F : ℂ → ℂ} {ε : ℂ}
    (reflection : (fun s : ℂ => F (2-s)) =ᶠ[𝓝 1] (fun s => ε * F s))
    (k : ℕ) (mismatch : (-1 : ℂ)^k ≠ ε) : iteratedDeriv k F 1 = 0 := by
  have h := reflection.iteratedDeriv_eq k
  rw [iteratedDeriv_comp_const_sub,iteratedDeriv_const_mul_field] at h
  norm_num only [show (2:ℂ)-1=1 by norm_num,smul_eq_mul] at h
  exact (mul_eq_zero.mp (show ((-1 : ℂ)^k-ε)*iteratedDeriv k F 1=0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr mismatch)

/-- Multiplication by a nonvanishing local analytic factor preserves the
length of every vanishing jet, including a locally zero germ. -/
theorem unit_jet {L U : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hU : AnalyticAt ℂ U 1)
    (nonzero : U 1 ≠ 0) (j : ℕ) :
    (∀ k < j, iteratedDeriv k L 1 = 0) ↔
    (∀ k < j, iteratedDeriv k (U*L) 1 = 0) := by
  rw [←natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hL,
    ←natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hU.mul hL),
    analyticOrderAt_mul hU hL,hU.analyticOrderAt_eq_zero.mpr nonzero,zero_add]

theorem signed_jet {L U : ℂ → ℂ} {ε : ℂ} (hL : AnalyticAt ℂ L 1)
    (hU : AnalyticAt ℂ U 1) (hu : U 1 ≠ 0)
    (symm : (fun s : ℂ => (U*L) (2-s)) =ᶠ[𝓝 1] (fun s => ε * (U*L) s)) (j : ℕ) :
    (∀ k < j, iteratedDeriv k L 1 = 0) ↔
    ∀ k < j, (-1 : ℂ)^k = ε → iteratedDeriv k (U*L) 1 = 0 := by
  rw [unit_jet hL hU hu]
  exact ⟨fun h k hk _ => h k hk, fun h k hk => by
    by_cases p : (-1 : ℂ)^k = ε
    · exact h k hk p
    · exact forced_zero symm k p⟩

#print axioms signed_jet
end BSDJet
