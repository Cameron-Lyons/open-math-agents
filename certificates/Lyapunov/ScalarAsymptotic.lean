import ScalarNormalForm

/-! # Stability, attraction and a strict quadratic Lyapunov function in scalar normal form -/
namespace ScalarNormalForm
open Real Filter
open scoped Topology

def UniformStable (g : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ s t, s ≤ t → ∀ x, |x| < δ → |orbit g c s x t| < ε

def LocallyAttracting (g : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ r > (0:ℝ), ∀ s x, |x| < r → Tendsto (orbit g c s x) atTop (𝓝 0)

theorem uniformStable_of_expStable {g : ℝ → ℝ} {c : ℝ} (he : ExpStable g c) :
    UniformStable g c := by
  obtain ⟨K,hK,α,hα,hd⟩ := he
  intro ε hε
  refine ⟨ε/K,div_pos hε hK,?_⟩
  intro s t ht x hx
  have h₁ : exp (-α*(t-s)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht))
  calc |orbit g c s x t| ≤ K * exp (-α*(t-s)) * |x| := hd _ _ ht _
       _ ≤ K * 1 * |x| := by gcongr
       _ < ε := by simpa [mul_comm] using (lt_div_iff₀ hK).mp hx

theorem all_attract_of_expStable {g : ℝ → ℝ} {c : ℝ} (he : ExpStable g c) (s x : ℝ) :
    Tendsto (orbit g c s x) atTop (𝓝 0) := by
  obtain ⟨K,hK,α,hα,hd⟩ := he
  have htime : Tendsto (fun t : ℝ => t-s) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
  have hdec := tendsto_exp_atBot.comp (htime.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hg : Tendsto (fun t => K * exp (-α*(t-s)) * |x|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using (hdec.const_mul K).mul_const |x|
  exact squeeze_zero_norm' (eventually_ge_atTop s |>.mono fun t ht => hd _ _ ht _) hg

theorem locallyAttracting_iff {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) (c : ℝ) :
    LocallyAttracting g c ↔ c < 0 := by
  constructor
  · rintro ⟨r,hr,h⟩
    by_contra! hc
    let x := r/2
    have hx : 0 < x := half_pos hr
    have hh := h 0 x (show |x| < r by rw [abs_of_pos hx]; exact half_lt_self hr)
    have hlo : 0 < exp (-2*M) * x := mul_pos (exp_pos _) hx
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_order.mp hh).2 _ hlo)
    let t := max T 0
    have ht : 0 ≤ t := le_max_right _ _
    have hupper := hT t (le_max_left _ _)
    have harg : -2*M ≤ c*(t-0)+g t-g 0 := by
      obtain ⟨hl,_⟩ := abs_le.mp (hg t)
      obtain ⟨_,hu⟩ := abs_le.mp (hg 0)
      nlinarith [mul_nonneg hc ht]
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (exp_le_exp.mpr harg) hx.le)) hupper
  · intro hc
    exact ⟨1,zero_lt_one,fun s x _ => all_attract_of_expStable ((expStable_iff hg c).mpr hc) s x⟩

theorem uniformStable_iff {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) (c : ℝ) :
    UniformStable g c ↔ c ≤ 0 := by
  constructor
  · intro hs
    by_contra! hc
    obtain ⟨δ,hδ,h⟩ := hs 1 zero_lt_one
    let x := δ/2
    have hx : 0 < x := half_pos hδ
    let t := max 0 ((2*M - log x + 1)/c)
    have ht : 0 ≤ t := le_max_left _ _
    have hlarge : 2*M - log x + 1 ≤ t*c :=
      (div_le_iff₀ hc).mp (le_max_right _ _)
    have hsmall := h 0 t ht x (by rw [abs_of_pos hx]; exact half_lt_self hδ)
    rw [orbit,abs_mul,abs_of_pos (exp_pos _),abs_of_pos hx] at hsmall
    have hxexp : exp (c*(t-0)+g t-g 0) * x = exp (c*(t-0)+g t-g 0 + log x) := by
      rw [exp_add,exp_log hx]
    rw [hxexp,exp_lt_one_iff] at hsmall
    obtain ⟨hl,_⟩ := abs_le.mp (hg t)
    obtain ⟨_,hu⟩ := abs_le.mp (hg 0)
    nlinarith
  · intro hc ε hε
    refine ⟨ε / exp (2*M),div_pos hε (exp_pos _),?_⟩
    intro s t ht x hx
    have harg : c*(t-s)+g t-g s ≤ 2*M := by
      obtain ⟨_,hu⟩ := abs_le.mp (hg t)
      obtain ⟨hl,_⟩ := abs_le.mp (hg s)
      linarith [mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr ht)]
    rw [orbit,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr harg) (abs_nonneg x)).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ (exp_pos _)).mp hx)

theorem stability_classification {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) (c : ℝ) :
    (UniformStable g c ∧ LocallyAttracting g c) ↔ c < 0 := by
  constructor
  · exact fun h => (locallyAttracting_iff hg c).mp h.2
  · intro hc
    exact ⟨uniformStable_of_expStable ((expStable_iff hg c).mpr hc), (locallyAttracting_iff hg c).mpr hc⟩

/-- The scalar on the left of the inequality below is the time derivative
of the displayed energy along every differentiable solution (energy_derivative). -/
theorem strict_classical_criterion {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) (c : ℝ) :
    (UniformStable g c ∧ LocallyAttracting g c) ↔
      ∀ t x : ℝ, x ≠ 0 → 2*c*energy g t x < 0 := by
  rw [stability_classification hg]
  constructor
  · intro hc t x hx
    exact mul_neg_of_neg_of_pos (by linarith) (energy_positive g t hx)
  · intro h
    have h₁ := h 0 1 one_ne_zero
    by_contra! hc
    exact (not_lt_of_ge (mul_nonneg (by linarith : 0 ≤ 2*c) (energy_positive g 0 one_ne_zero).le)) h₁

#print axioms all_attract_of_expStable
#print axioms uniformStable_iff
#print axioms stability_classification
#print axioms strict_classical_criterion
end ScalarNormalForm
