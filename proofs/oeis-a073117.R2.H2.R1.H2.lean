import OMAReductions.R_oeis_a073117_R2_H2_R1

/-!
# Eventual monotonicity of the A073117 orbit

We prove `OMA.R_oeis_a073117_R2_H2_R1.H2`: for any integers `a >= 0` and `u`,
the sequence `b a u` is nondecreasing on all indices (taking `N = 0`).
Indeed, `b a u 1 = b a u 0`, and for every `k : ℕ` we have `((k + 1 : ℕ) : ℤ) + a > 0`,
so the Euclidean remainder `b a u (k + 1) % (((k + 1 : ℕ) : ℤ) + a)` is nonnegative by
`Int.emod_nonneg`, yielding `b a u n <= b a u (n + 1)` at every step.
-/

namespace OMA.P_oeis_a073117_R2_H2_R1_H2

open OMA.S_oeis_a073117

private lemma step_le {a u : ℤ} (ha : 0 ≤ a) (n : ℕ) : b a u n ≤ b a u (n + 1) := by
  cases n with
  | zero =>
    simp [b]
  | succ k =>
    change b a u (k + 1) ≤ b a u (k + 1) + b a u (k + 1) % (((k + 1 : ℕ) : ℤ) + a)
    have hne : ((k + 1 : ℕ) : ℤ) + a ≠ 0 := by omega
    have hrem : 0 ≤ b a u (k + 1) % (((k + 1 : ℕ) : ℤ) + a) := Int.emod_nonneg _ hne
    omega

theorem main : OMA.R_oeis_a073117_R2_H2_R1.H2 := by
  intro a u ha
  refine ⟨0, fun i j _ hij => ?_⟩
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (step_le ha _)

end OMA.P_oeis_a073117_R2_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a073117_R2_H2_R1.H2 :=
  OMA.P_oeis_a073117_R2_H2_R1_H2.main
