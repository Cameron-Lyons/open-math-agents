import OMAStatements.S_mo_104584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hff hcov
  have hfield : ∀ i, IsField (A i) := by
    intro i
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
    intro a ha
    by_contra hne
    have hnu : a ∈ nonunits (A i) := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      exact hne ⟨b, hb⟩
    obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hnu
    refine (hff i).submodule_ne_top hm ?_
    rw [eq_top_iff]
    intro y _
    have ha0 : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
    have hy : a • ((a : F)⁻¹ * y) = y := by
      show (a : F) * ((a : F)⁻¹ * y) = y
      rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [← hy]
    exact Submodule.smul_mem_smul ham Submodule.mem_top
  refine ⟨hfield, ⟨fun x => ?_⟩⟩
  obtain ⟨i, hi⟩ := hcov x
  have hft : Algebra.FiniteType k (A i) := (Subalgebra.fg_iff_finiteType (A i)).1 (hfg i)
  have hfin : Module.Finite k (A i) :=
    @finite_of_finite_type_of_isJacobsonRing k (A i) _ (hfield i).toField (A i).algebra _ hft
  have hint : IsIntegral k (⟨x, hi⟩ : A i) := IsIntegral.of_finite k _
  have hint' : IsIntegral k x := hint.map (A i).val
  exact hint'.isAlgebraic
