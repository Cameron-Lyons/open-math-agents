import OMAStatements.S_mo_266396
import Mathlib

/-!
Source: https://mathoverflow.net/questions/266396

The four entries have min-max |rU| - |V|. For two independent standard normals
the two absolute first moments agree. In the finite example they are 1 and 1/2.
Second moments agree in every direction. Hoeffding's lemma gives a common
subgaussian parameter because the centered entries stay in [-4,4].
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_266396

private theorem discrete_mean (a b : ℝ) :
    (∫ w, linear a b (coordinates w) ∂discreteLaw) = 0 := by
  rw [discreteLaw, PMF.integral_eq_sum, Fintype.sum_prod_type]
  norm_num [PMF.uniformOfFintype_apply, Sample, Fin.sum_univ_succ, coordinates, linear]
  simp only [Fin.ext_iff, Fin.val_succ]
  norm_num
  ring

private theorem discrete_second (a b : ℝ) :
    (∫ w, (linear a b (coordinates w))^2 ∂discreteLaw) = a^2 + b^2 := by
  rw [discreteLaw, PMF.integral_eq_sum, Fintype.sum_prod_type]
  norm_num [PMF.uniformOfFintype_apply, Sample, Fin.sum_univ_succ, coordinates, linear]
  simp only [Fin.ext_iff, Fin.val_succ]
  norm_num
  ring

private theorem normal_l2 : MemLp (fun x : ℝ => x) 2 normal :=
  memLp_id_gaussianReal' _ (by norm_num)

private theorem normal_mean : (∫ x, x ∂normal) = 0 := integral_id_gaussianReal

private theorem normal_second : (∫ x, x^2 ∂normal) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [normal, integral_id_gaussianReal] using h

private theorem gaussian_moments (a b : ℝ) :
    (∫ z, linear a b z ∂gaussianLaw) = 0 ∧
    (∫ z, (linear a b z)^2 ∂gaussianLaw) = a^2 + b^2 := by
  let _ : IsProbabilityMeasure normal := by unfold normal; infer_instance
  have h₁ : Integrable (fun x : ℝ => x) normal := normal_l2.integrable (by norm_num)
  have h₂ := normal_l2.integrable_sq
  constructor
  · unfold gaussianLaw linear
    rw [integral_add ((h₁.comp_fst normal).const_mul a) ((h₁.comp_snd normal).const_mul b),
      integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x),
      integral_fun_snd (fun x : ℝ => x)]
    simp [normal_mean]
  · have expand (z : ℝ × ℝ) : (linear a b z)^2 = (a^2 * z.1^2 + (2*a*b) * (z.1*z.2))
        + b^2 * z.2^2 := by simp only [linear]; ring
    unfold gaussianLaw
    simp only [expand]
    have u := (h₂.comp_fst normal).const_mul (a^2)
    have v := (h₁.mul_prod h₁).const_mul (2*a*b)
    have w := (h₂.comp_snd normal).const_mul (b^2)
    rw [integral_add (u.fun_add v) w, integral_add u v, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun x : ℝ => x^2),
      integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
    simp [normal_mean, normal_second]

private theorem minmax_eq (r : ℝ) (hr : 0 ≤ r) (z : ℝ × ℝ) :
    minmax r z = r * |z.1| - |z.2| := by
  simp only [minmax, entry, Bool.false_eq_true, if_false, if_true, max_add_add_right,
    ← abs_eq_max_neg, abs_mul, abs_of_nonneg hr, min_add_add_left]
  by_cases h : 0 ≤ z.2
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]; ring
  · rw [abs_of_neg (lt_of_not_ge h), min_eq_left (by linarith)]; ring

private theorem entry_mean (r : ℝ) (i j : Bool) :
    (∫ w, entry r i j (coordinates w) ∂discreteLaw) = 0 := by
  cases i <;> cases j <;>
    first
    | simpa [linear, entry] using discrete_mean r 1
    | simpa [linear, entry] using discrete_mean (-r) 1
    | simpa [linear, entry] using discrete_mean r (-1)
    | simpa [linear, entry] using discrete_mean (-r) (-1)

private theorem subgaussian (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 2) (i j : Bool) :
    HasSubgaussianMGF (fun w => entry r i j (coordinates w)) 16 discreteLaw := by
  let _ : IsProbabilityMeasure discreteLaw := by unfold discreteLaw; infer_instance
  have bounded (w : Sample) : entry r i j (coordinates w) ∈ Set.Icc (-4) 4 := by
    rcases w with ⟨u,v⟩
    simp only [entry, coordinates, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (Measurable.of_discrete.aemeasurable (f := fun w => entry r i j (coordinates w)))
    (Filter.Eventually.of_forall bounded) (entry_mean r i j)
  convert h using 1
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_266396.main := by
  constructor
  · intro a b
    obtain ⟨h₁,h₂⟩ := gaussian_moments a b
    exact ⟨discrete_mean a b, h₁, discrete_second a b, h₂⟩
  · intro r hr hr'
    have h0 : 0 ≤ r := by linarith
    refine ⟨subgaussian r hr hr', ?_, ?_⟩
    · simp only [minmax_eq r h0]
      rw [discreteLaw, PMF.integral_eq_sum, Fintype.sum_prod_type]
      norm_num [PMF.uniformOfFintype_apply, Sample, Fin.sum_univ_succ, coordinates]
      simp only [Fin.ext_iff, Fin.val_succ]
      norm_num
      ring
    · let _ : IsProbabilityMeasure normal := by unfold normal; infer_instance
      have hi : Integrable (fun x : ℝ => |x|) normal :=
        (normal_l2.integrable (by norm_num)).abs
      simp only [minmax_eq r h0, gaussianLaw]
      rw [integral_sub ((hi.comp_fst normal).const_mul r) (hi.comp_snd normal), integral_const_mul,
        integral_fun_fst, integral_fun_snd]
      simp
      ring
