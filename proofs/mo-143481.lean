import OMAStatements.S_mo_143481
import Mathlib

open OMA.S_mo_143481

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  refine ⟨⟨fun S hS => hS.1, fun x hx S hS => hS.2 x (hx S hS)⟩, fun S hS r hr => hr S hS,
    fun r => ⟨fun hr => ?_, ?_⟩⟩
  · refine hr {r | ∃ n : ℕ, (n : ℝ) = r} ⟨⟨0, Nat.cast_zero⟩, ?_⟩
    rintro x ⟨n, rfl⟩
    exact ⟨n + 1, Nat.cast_succ n⟩
  · rintro ⟨n, rfl⟩
    show ∀ S : Set ℝ, IsHereditary S → (n : ℝ) ∈ S
    intro S hS
    induction n with
    | zero => simpa using hS.1
    | succ k ih =>
      first
        | (rw [Nat.cast_succ]; exact hS.2 _ ih)
        | simpa using hS.2 _ ih
