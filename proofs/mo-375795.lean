import OMAStatements.S_mo_375795

-- Credit: @Cameron-Lyons
open OMA.S_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  apply exists_congr
  intro b
  unfold feasible cnf blackCount
  apply and_congr <;> apply forall_congr' <;> intro t <;> apply forall_congr' <;> intro ht <;>
    cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> decide
