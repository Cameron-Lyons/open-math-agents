import OMAStatements.S_mo_49474

open Complex Filter OMA.S_mo_49474
open scoped Topology

private lemma tau_ne : τ ≠ 0 := by
  unfold τ
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private lemma denom_ne (n : ℕ) : ((n+3:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)

private lemma h_ne (n : ℕ) : h n ≠ 0 := div_ne_zero tau_ne (denom_ne n)

private lemma small_mode (n k : ℕ) (hk : 0 < k) (hkn : k < n+3) :
    exp ((k : ℂ)*h n) ≠ 1 := by
  intro eq
  obtain ⟨m,hm⟩ := exp_eq_one_iff.mp eq
  change (k : ℂ)*(τ / ((n+3:ℕ):ℂ)) = m*τ at hm
  have hd : ((n+3:ℕ):ℂ) ≠ 0 := denom_ne n
  have he : (k : ℂ) = m * ((n+3:ℕ):ℂ) := by
    apply mul_right_cancel₀ tau_ne
    field_simp [hd] at hm
    linear_combination hm
  have he' : (k : ℤ) = m * ((n+3:ℕ):ℤ) := by exact_mod_cast he
  have hmpos : 1 ≤ m := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (show m ≤ 0 by omega) (show (0:ℤ) ≤ (n+3:ℕ) by positivity)
    omega
  have := mul_le_mul_of_nonneg_right hmpos (show (0:ℤ) ≤ (n+3:ℕ) by positivity)
  omega

private lemma no_resonance (n : ℕ) :
    exp (h n) ≠ 1 ∧ exp (2*h n) ≠ 1 ∧ exp (τ+h n) ≠ 1 := by
  have h1 : exp (h n) ≠ 1 := by simpa using small_mode n 1 (by decide) (by omega)
  have h2 : exp (2*h n) ≠ 1 := by simpa using small_mode n 2 (by decide) (by omega)
  exact ⟨h1,h2,by simpa [exp_add,τ] using h1⟩

private noncomputable def prim (w : ℂ) (b : Bool) (z : ℂ) :=
  ((exp (w*z)-1)/w)^2 + if b then exp ((τ+w)*z)-1 else 0

private lemma simple (n : ℕ) (b : Bool) (z : ℂ) : fractional n b z = prim (h n) b z := by
  obtain ⟨h1,h2,h3⟩ := no_resonance n
  have cancel (w : ℂ) (hw : exp w ≠ 1) :
      (exp w-1)*term w z = wave w z-1 := by
    unfold term
    field_simp [sub_ne_zero.mpr hw]
  unfold fractional prim
  simp only
  rw [show 2*(exp (h n)-1)*term (h n) z = 2*((exp (h n)-1)*term (h n) z) by ring,
    cancel _ h1,cancel _ h2]
  have ww : exp (2*h n*z) = exp (h n*z) ^ 2 := by
    rw [show 2*h n*z = h n*z+h n*z by ring,exp_add,pow_two]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,cancel _ h3,ww,wave] <;> ring

private lemma increment (n : ℕ) (b : Bool) (z : ℂ) :
    prim (h n) b (z+1) - prim (h n) b z = input n b z := by
  have ww : exp (2*h n*z) = exp (h n*z)^2 := by
    rw [show 2*h n*z = h n*z+h n*z by ring,exp_add,pow_two]
  have ee : exp (2*h n) = exp (h n)^2 := by rw [two_mul,exp_add,pow_two]
  cases b <;> simp only [prim,input,ww,ee,wave,mul_add,mul_one,exp_add,
    Bool.false_eq_true,if_false,if_true] <;> ring

private lemma base_period (n : ℕ) (w : ℂ) (k : ℕ) (hk : w * ((n+3:ℕ):ℂ) = k*τ) :
    Function.Periodic (wave w) ((n+3:ℕ):ℂ) := by
  intro z
  rw [wave,mul_add,exp_add,hk]; simp only [τ,exp_nat_mul_two_pi_mul_I,mul_one,wave]

private lemma input_period (n : ℕ) (b : Bool) :
    Function.Periodic (input n b) ((n+3:ℕ):ℂ) := by
  have hd : ((n+3:ℕ):ℂ) ≠ 0 := denom_ne n
  have hu : h n * ((n+3:ℕ):ℂ) = τ := div_mul_cancel₀ τ hd
  have h1 := base_period n (h n) 1 (by simpa only [Nat.cast_one,one_mul] using hu)
  have h2 := base_period n (2*h n) 2 (by rw [mul_assoc,hu]; norm_num)
  have h3 := base_period n (τ+h n) (n+4) (by rw [add_mul,hu]; push_cast; ring)
  intro z
  simp only [input,h1 z,h2 z,h3 z]

private noncomputable def extPrim (b : Bool) (v : ℂ × ℂ) : ℂ :=
  (v.2 * dslope exp 0 (v.1*v.2))^2 + if b then exp ((τ+v.1)*v.2)-1 else 0

private lemma ext_cont (b : Bool) : Continuous (extPrim b) := by
  have hc : Continuous (dslope exp 0) := by
    rw [← continuousOn_univ,continuousOn_dslope Filter.univ_mem]
    exact ⟨continuous_exp.continuousOn, differentiable_exp 0⟩
  change Continuous (fun v => extPrim b v)
  cases b <;> simp only [extPrim,Bool.false_eq_true,if_false,if_true] <;> fun_prop

private lemma ext_eq (n : ℕ) (b : Bool) (z : ℂ) :
    extPrim b (h n,z) = prim (h n) b z := by
  have ht := sub_smul_dslope exp 0 (h n*z)
  simp only [sub_zero,smul_eq_mul,exp_zero] at ht
  have hdiv : z*dslope exp 0 (h n*z) = (exp (h n*z)-1)/h n :=
    (eq_div_iff (h_ne n)).2 (by linear_combination ht)
  simp [extPrim,prim,hdiv]

private lemma ext_at_zero (b : Bool) (z : ℂ) : extPrim b (0,z) = limitSum b z := by
  simp [extPrim,limitSum,dslope_same,Complex.deriv_exp]

private lemma h_lim : Tendsto h atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 3).2 (tendsto_const_div_atTop_nhds_zero_nat τ)

private lemma parameter_limit (f : ℂ × ℂ → ℂ) (hc : Continuous f) :
    TendstoLocallyUniformly (fun n z => f (h n,z)) (fun z => f (0,z)) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.2
  intro z
  have hv : Tendsto (fun p : ℕ × ℂ => (h p.1,p.2)) (atTop ×ˢ 𝓝 z) (𝓝 (0,z)) :=
    (h_lim.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hz : Tendsto (fun p : ℕ × ℂ => ((0:ℂ),p.2)) (atTop ×ˢ 𝓝 z) (𝓝 (0,z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  exact (((hc.continuousAt.tendsto.comp hz).prodMk_nhds
    (hc.continuousAt.tendsto.comp hv))).mono_right (nhds_le_uniformity _)

theorem OMA.solution : type_of% @OMA.S_mo_49474.main := by
  refine ⟨no_resonance,?_,?_,?_,?_⟩
  · intro n b
    refine ⟨?_,input_period n b,?_⟩
    · change Differentiable ℂ (fun z => input n b z)
      cases b <;> simp only [input,wave,Bool.false_eq_true,if_false,if_true] <;> fun_prop
    · intro z
      simpa only [simple] using increment n b z
  · intro b
    constructor
    · let D := fun v : ℂ × ℂ => extPrim b (v.1,v.2+1) - extPrim b v
      have hc : Continuous D := ((ext_cont b).comp (continuous_fst.prodMk
        (continuous_snd.add_const 1))).sub (ext_cont b)
      have eq0 (z : ℂ) : D (0,z) = 2*z+1 := by
        dsimp [D]
        rw [ext_at_zero,ext_at_zero]
        cases b <;> simp [limitSum,mul_add,exp_add,τ] <;> ring
      have eqn (n : ℕ) (z : ℂ) : D (h n,z) = input n b z := by
        dsimp [D]; rw [ext_eq,ext_eq,increment]
      simpa only [eq0,eqn] using parameter_limit D hc
    · change TendstoLocallyUniformly (fun n z => fractional n b z) _ _
      simpa only [ext_eq,ext_at_zero,simple] using parameter_limit _ (ext_cont b)
  · intro P hp
    have hh := hp 0
    dsimp at hh
    linear_combination hh / 2
  · have hh : τ * (1/2:ℂ) = (Real.pi : ℂ)*I := by unfold τ; ring
    simp only [limitSum,Bool.false_eq_true,if_false,if_true,hh,Complex.exp_pi_mul_I]
    norm_num
