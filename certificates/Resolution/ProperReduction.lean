import Compactification

/-! Reduction to proper varieties using a dimension-preserving compactification.
The compactification input is Nagata's theorem followed by taking the reduced
closure of the dense open. The other input only concerns proper varieties. -/
namespace ResolutionOpen
open AlgebraicGeometry CategoryTheory
universe u

def CompactificationInput : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s],
    topologicalKrullDim X ≤ 3 →
      ∃ (Z : Scheme.{u}) (p : Z ⟶ Spec (.of k)) (j : X ⟶ Z),
        IsOpenImmersion j ∧ (j ≫ p) = s ∧ IsIntegral Z ∧ IsProper p ∧ topologicalKrullDim Z ≤ 3

def ProperResolutionInput : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsProper p], topologicalKrullDim Z ≤ 3 → Scheme.HasResolution p

theorem resolution_from_proper (compactify : CompactificationInput.{u})
    (properCase : ProperResolutionInput.{u}) :
    type_of% @AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.{u} := by
  intro k field perfect X s integral finiteType qc separated dim
  obtain ⟨Z,p,j,hj,hcomp,hZ,hp,hdim⟩ := compactify k s dim
  rw [←hcomp]
  exact open_immersion p j (properCase k p hdim)

#print axioms resolution_from_proper
end ResolutionOpen
