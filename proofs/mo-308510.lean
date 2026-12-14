import OMAStatements.S_mo_308510
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_308510.main := by
  intro C _ _ X Y
  exact (inferInstance : Quiver.IsThin C) X Y
