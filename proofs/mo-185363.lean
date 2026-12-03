import OMAStatements.S_mo_185363

namespace OMA.S_mo_185363
open MeasureTheory Set Metric
noncomputable section

private theorem ball_full (x : Pt) {r : ℝ} (hr : 0 < r) : ball x r = univ := by
  ext y
  simp [Metric.mem_ball, Subsingleton.elim y x, hr]

private theorem no_estimate (N C : ℝ) : ¬ estimate N C univ 1 := by
  simp [estimate,field,gamma,μ]

end
end OMA.S_mo_185363

open OMA.S_mo_185363 MeasureTheory Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_185363.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [formProperties,form]
  · intro f
    have eqn : field (f ()) = f := funext fun x => congrArg f (Subsingleton.elim () x)
    refine ⟨f (), eqn, ?_, ?_, ?_⟩
    · rw [← eqn]; exact continuous_const
    · exact HasCompactSupport.of_compactSpace _
    · rw [← eqn]; unfold field μ; exact memLp_const _
  · intro u v
    simp [form,gamma]
  · intro u
    simp [form, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  · intro x y
    have same : y = x := Subsingleton.elim _ _
    have s : {d : ℝ | ∃ u : ℝ, (∀ z : Pt, gamma u u z ≤ 1) ∧ d = |field u x - field u y|} = {0} := by
      ext d
      simp [field,gamma]
    rw [intrinsic, s, csSup_singleton, same, dist_self]
  · intro x r hr
    refine ⟨(Set.toFinite _).isCompact, ?_, ?_⟩
    · rw [ball_full x hr, ball_full x (by positivity : 0 < 2*r)]
    · intro u
      rw [ball_full x hr, ball_full x (by positivity : 0 < 2*r)]
      simp [field,gamma,μ,Measure.real]
  · intro N _ C
    refine ⟨⟨1,HasCompactSupport.of_compactSpace _,no_estimate N C⟩, ?_⟩
    intro k
    refine ⟨k+1, ?_⟩
    simpa using no_estimate N C
