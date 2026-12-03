import OMAStatements.S_mo_376132
import Mathlib

/-!
The zero solution and both zero components satisfy the two equations on any
choice of the subdomain. Its support is empty, so its restriction to the
outer interval is a smooth compactly supported test function, in particular
an element of the requested zero-boundary Sobolev space. The midpoint of the
chosen inner interval witnesses the failure of the proposed identification.

Source: https://mathoverflow.net/questions/376132
Credit: @Genbox (statement), @Cameron-Lyons (proof).
-/

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · simp
  · simp
  · simp
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro h
    have hmem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [h] at hmem
    exact (lt_irrefl (0 : ℝ)) hmem
