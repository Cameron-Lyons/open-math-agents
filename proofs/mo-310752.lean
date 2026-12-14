import OMAStatements.S_mo_310752
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_310752.main := by
  intro C _ J _ _ T _
  have h1 : HasColimitsOfShape J (Monad.Algebra T) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Monad.forget T)
  exact ⟨h1, inferInstance⟩
