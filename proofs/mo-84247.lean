import OMAStatements.S_mo_84247

open Complex HurwitzZeta Filter OMA.S_mo_84247
open scoped Topology

private lemma relative_eq (s : ℂ) (hs : s ≠ 1) :
    relative s = (2 - (2 : ℂ)^s) * riemannZeta s := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) hs
  have hz : ZMod.toAddCircle (1 : ZMod 2) = ((1/2 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, ZMod.val_one_eq_one_mod]
    norm_num
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  have hp : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  simp [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction,
    ZMod.LFunction, huniv, hp, hz, MulChar.map_zero] at h
  have h2 : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [Complex.cpow_neg] at h
  unfold relative
  field_simp [h2] at h
  linear_combination -h

theorem OMA.solution : type_of% @OMA.S_mo_84247.main := by
  refine ⟨?_,?_,relative_eq,?_,?_⟩
  · intro s hs
    have h₁ := hasSum_hurwitzZeta_of_one_lt_re (a := 1) (by simp) hs
    have h₂ := hasSum_hurwitzZeta_of_one_lt_re (a := 1/2) (by constructor <;> norm_num) hs
    simpa [relative, AddCircle.coe_period, hurwitzZeta_zero] using h₁.sub h₂
  · unfold relative
    simpa [hurwitzZeta_zero] using
      differentiable_hurwitzZeta_sub_hurwitzZeta 0 ((1/2 : ℝ) : UnitAddCircle)
  · intro k
    have hk : -(k : ℂ) ≠ 1 := by
      intro eq
      have hr := congrArg Complex.re eq
      simp at hr
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    simpa [Complex.cpow_neg] using relative_eq (-(k : ℂ)) hk
  · have hD : HasDerivAt (fun s : ℂ => 2 - (2 : ℂ)^s) (-2 * Complex.log 2) 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id (1 : ℂ)).const_cpow (c := (2 : ℂ)) (.inl (by norm_num : (2:ℂ) ≠ 0))).const_sub 2
    have ht := hD.tendsto_slope.mul riemannZeta_residue_one
    have hlim : Tendsto relative (𝓝[≠] 1) (𝓝 (-2 * Complex.log 2)) := by
      refine (by simpa using ht : Tendsto _ _ (𝓝 (-2 * Complex.log 2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hn : s ≠ 1 := hs
      simp [slope_def_field, relative_eq s hn, field]
    have hcont : Continuous relative := by
      unfold relative
      simpa [hurwitzZeta_zero] using
        (differentiable_hurwitzZeta_sub_hurwitzZeta 0 ((1/2 : ℝ) : UnitAddCircle)).continuous
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
