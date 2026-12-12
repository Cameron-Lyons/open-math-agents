import OMAStatements.S_mo_86992
open OMA.S_mo_86992

open MeasureTheory ProbabilityTheory

lemma OMA.mo86992_leb_apply (s : Set I) :
    leb s = volume ((Subtype.val : I → ℝ) '' s) := by
  unfold leb
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply _ _

instance OMA.mo86992_leb_prob : IsProbabilityMeasure leb := by
  constructor
  rw [OMA.mo86992_leb_apply, Set.image_univ, Subtype.range_coe]
  show volume (Set.Ioo (0 : ℝ) 1) = 1
  simp [Real.volume_Ioo]

lemma OMA.mo86992_leb_singleton (y : I) : leb {y} = 0 := by
  rw [OMA.mo86992_leb_apply]
  simp

lemma OMA.mo86992_exists_nonmeas : ∃ S : Set I, ¬ MeasurableSet S := by
  by_contra h
  have h : ∀ S : Set I, MeasurableSet S := fun S => by
    by_contra hS
    exact h ⟨S, hS⟩
  have hb : (inferInstance : MeasurableSpace I) =
      MeasurableSpace.generateFrom (TopologicalSpace.countableBasis I) := by
    rw [BorelSpace.measurable_eq (α := I)]
    exact (TopologicalSpace.isBasis_countableBasis I).borel_eq_generateFrom
  have h1 := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := TopologicalSpace.countableBasis I)
    ((TopologicalSpace.countable_countableBasis I).le_aleph0.trans
      Cardinal.aleph0_le_continuum)
  have h2 : {t | @MeasurableSet I (MeasurableSpace.generateFrom
      (TopologicalSpace.countableBasis I)) t} = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    show @MeasurableSet I (MeasurableSpace.generateFrom
      (TopologicalSpace.countableBasis I)) t
    rw [← hb]
    exact h t
  rw [h2, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_Ioo_real (by norm_num)] at h1
  exact absurd h1 (not_le.mpr (Cardinal.cantor _))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86992.main) := by
  intro h
  obtain ⟨S, hS⟩ := OMA.mo86992_exists_nonmeas
  classical
  have hm := h leb
    (leb.compProd (Kernel.const I leb))
    (Kernel.const I leb)
    (fun y x => if x = y ∧ y ∈ S then 2 else 1)
    inferInstance inferInstance inferInstance rfl
    (by
      intro y
      refine ⟨?_, ?_, ?_⟩
      · by_cases hy : y ∈ S
        · simp only [hy, and_true]
          exact Measurable.ite (measurableSet_eq) measurable_const measurable_const
        · simp only [hy, and_false, if_false]
          exact measurable_const
      · intro x
        split_ifs <;> norm_num
      · rw [Kernel.const_apply]
        have hae : ∀ᵐ x ∂leb, x ≠ y := by
          rw [ae_iff]
          simpa using OMA.mo86992_leb_singleton y
        have : (fun x => ENNReal.ofReal (if x = y ∧ y ∈ S then (2:ℝ) else 1))
            =ᵐ[leb] (1 : I → ENNReal) := by
          filter_upwards [hae] with x hx
          simp [hx]
        rw [withDensity_congr_ae this, withDensity_one])
  have hd : Measurable (fun y : I => (y, y)) :=
    measurable_id.prodMk measurable_id
  have h3 := (hm.comp hd) (measurableSet_singleton (2 : ℝ))
  apply hS
  convert h3 using 1
  ext y
  by_cases hy : y ∈ S <;> simp [hy]
