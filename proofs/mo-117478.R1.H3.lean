import OMAReductions.R_mo_117478_R1

/-!
# Almost-Optimizers Restricted to Tangent Caps (`mo-117478.R1.H3`)

Given the sharp Gagliardo–Nirenberg constant `c` on `ℝ³`, any `C ∈ admissible exterior`,
and any `r < c`, we construct integrable densities `f, m, e` on `ℝ³` satisfying:
- `0 < den (∫_{half} m) (∫_{half} e)`,
- `(2 * r) * den (∫_{half} m) (∫_{half} e) < ∫_{half} f`, and
- `∀ n, ∫_{cap n} f ≤ C * den (∫_{cap n} m) (∫_{cap n} e)`.

Proof overview:
1. A compactly supported smooth bump function shows `0 < c`, so `r' := max r 0`
   satisfies `0 ≤ r' < c`. Hence there is a smooth compactly supported `u : Space → ℝ`
   with `r' * den (∫ u^2) (∫ ‖∇u‖^2) < ∫ u^4`.
2. Let `Hgt t = {x | t < x 0}` and `Hlt t = {x | x 0 < t}`. The half-space integrals
   of `u^2` and `‖∇u‖^2` vary continuously with `t` (dominated convergence, using
   `volume {x | x 0 = t} = 0`). By the intermediate value theorem there exists `t₀`
   balancing `D := den (∫_{Hgt t₀} u^2) (∫_{Hgt t₀} ‖∇u‖^2) = den (∫_{Hlt t₀} u^2) (∫_{Hlt t₀} ‖∇u‖^2)`.
3. Since `u` has compact support, vanishing of `D` forces `u = 0` on `Hgt t₀` and hence
   `D = den (∫ u^2) (∫ ‖∇u‖^2) > 0`, contradiction; thus `0 < D`. Two applications of
   Cauchy–Schwarz give `4 * D ≤ den (∫ u^2) (∫ ‖∇u‖^2)`, so at least one of the two
   half-spaces satisfies `∫ u^4 > 2 * r' * D`.
4. Shifting (or reflecting and shifting) that half-space onto `half = {x | 0 < x 0}`
   produces a smooth compactly supported `v` whose densities `f = v^4`, `m = v^2`,
   `e = ‖∇v‖^2` satisfy the strict half-space bound.
5. For each `n`, setting `λ = n + 1` and `w y = v (λ • (y - e₀))` maps `exterior` onto
   `cap n`, and the homogeneity of `den` cancels the Jacobian factor `λ⁻³` identically.
-/

open MeasureTheory Filter Topology OMA.S_mo_117478

namespace OMA.P_mo_117478_R1_H3

private noncomputable def e0 : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma e0_apply_zero : e0 0 = 1 := by
  simp [e0]

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma inner_e0_left (x : Space) : @inner ℝ Space _ e0 x = x 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

private lemma den_nonneg (m e : ℝ) : 0 ≤ den m e := by
  unfold den
  positivity

private lemma den_pos {m e : ℝ} (hm : 0 < m) (he : 0 < e) : 0 < den m e := by
  unfold den
  positivity

private lemma four_mul_den_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (heq : den a₁ b₁ = den a₂ b₂) :
    4 * den a₁ b₁ ≤ den (a₁ + a₂) (b₁ + b₂) := by
  set x₁ := Real.sqrt (Real.sqrt a₁)
  set x₂ := Real.sqrt (Real.sqrt a₂)
  set y₁ := Real.sqrt (Real.sqrt b₁)
  set y₂ := Real.sqrt (Real.sqrt b₂)
  have hx₁ : 0 ≤ x₁ := Real.sqrt_nonneg _
  have hx₂ : 0 ≤ x₂ := Real.sqrt_nonneg _
  have hy₁ : 0 ≤ y₁ := Real.sqrt_nonneg _
  have hy₂ : 0 ≤ y₂ := Real.sqrt_nonneg _
  have hx₁2 : x₁ ^ 2 = Real.sqrt a₁ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx₂2 : x₂ ^ 2 = Real.sqrt a₂ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy₁2 : y₁ ^ 2 = Real.sqrt b₁ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy₂2 : y₂ ^ 2 = Real.sqrt b₂ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hx₁4 : x₁ ^ 4 = a₁ := by
    calc
      x₁ ^ 4 = (x₁ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt a₁) ^ 2 := by rw [hx₁2]
      _ = a₁ := Real.sq_sqrt ha₁
  have hx₂4 : x₂ ^ 4 = a₂ := by
    calc
      x₂ ^ 4 = (x₂ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt a₂) ^ 2 := by rw [hx₂2]
      _ = a₂ := Real.sq_sqrt ha₂
  have hy₁4 : y₁ ^ 4 = b₁ := by
    calc
      y₁ ^ 4 = (y₁ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt b₁) ^ 2 := by rw [hy₁2]
      _ = b₁ := Real.sq_sqrt hb₁
  have hy₂4 : y₂ ^ 4 = b₂ := by
    calc
      y₂ ^ 4 = (y₂ ^ 2) ^ 2 := by ring
      _ = (Real.sqrt b₂) ^ 2 := by rw [hy₂2]
      _ = b₂ := Real.sq_sqrt hb₂
  have hden1 : den a₁ b₁ = (x₁ * y₁ ^ 3) ^ 2 := by
    unfold den
    rw [← hx₁2, ← hy₁2]
    ring
  have hden2 : den a₂ b₂ = (x₂ * y₂ ^ 3) ^ 2 := by
    unfold den
    rw [← hx₂2, ← hy₂2]
    ring
  have hS_eq : x₁ * y₁ ^ 3 = x₂ * y₂ ^ 3 := by
    have hsq : (x₁ * y₁ ^ 3) ^ 2 = (x₂ * y₂ ^ 3) ^ 2 := by rw [← hden1, ← hden2, heq]
    nlinarith [mul_nonneg hx₁ (pow_nonneg hy₁ 3), mul_nonneg hx₂ (pow_nonneg hy₂ 3)]
  set S := x₁ * y₁ ^ 3
  have hcs1 : (2 * S) ^ 2 ≤ (x₁ ^ 2 * y₁ ^ 2 + x₂ ^ 2 * y₂ ^ 2) * (y₁ ^ 4 + y₂ ^ 4) := by
    have h2S : 2 * S = x₁ * y₁ ^ 3 + x₂ * y₂ ^ 3 := by linarith
    rw [h2S]
    nlinarith [sq_nonneg (x₁ * y₁ * y₂ ^ 2 - x₂ * y₂ * y₁ ^ 2)]
  have hcs2 : (x₁ ^ 2 * y₁ ^ 2 + x₂ ^ 2 * y₂ ^ 2) ^ 2 ≤ (x₁ ^ 4 + x₂ ^ 4) * (y₁ ^ 4 + y₂ ^ 4) := by
    nlinarith [sq_nonneg (x₁ ^ 2 * y₂ ^ 2 - x₂ ^ 2 * y₁ ^ 2)]
  have h4 : (2 * S) ^ 4 ≤ (a₁ + a₂) * (b₁ + b₂) ^ 3 := by
    rw [← hx₁4, ← hx₂4, ← hy₁4, ← hy₂4]
    have hnn1 : 0 ≤ (2 * S) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (y₁ ^ 4 + y₂ ^ 4) ^ 2 := sq_nonneg _
    have hpow : (2 * S) ^ 4 ≤ ((x₁ ^ 2 * y₁ ^ 2 + x₂ ^ 2 * y₂ ^ 2) * (y₁ ^ 4 + y₂ ^ 4)) ^ 2 := by
      have : ((2 * S) ^ 2) ^ 2 ≤ ((x₁ ^ 2 * y₁ ^ 2 + x₂ ^ 2 * y₂ ^ 2) * (y₁ ^ 4 + y₂ ^ 4)) ^ 2 :=
        pow_le_pow_left₀ hnn1 hcs1 2
      linarith
    have hpow2 : (x₁ ^ 2 * y₁ ^ 2 + x₂ ^ 2 * y₂ ^ 2) ^ 2 * (y₁ ^ 4 + y₂ ^ 4) ^ 2 ≤
        ((x₁ ^ 4 + x₂ ^ 4) * (y₁ ^ 4 + y₂ ^ 4)) * (y₁ ^ 4 + y₂ ^ 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hcs2 hnn2
    nlinarith
  have hden_sum_sq : (den (a₁ + a₂) (b₁ + b₂)) ^ 2 = (a₁ + a₂) * (b₁ + b₂) ^ 3 := by
    unfold den
    rw [mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm 3 2, pow_mul,
      Real.sq_sqrt (by linarith)]
  have hsq_le : (4 * den a₁ b₁) ^ 2 ≤ (den (a₁ + a₂) (b₁ + b₂)) ^ 2 := by
    rw [hden_sum_sq, hden1]
    have : (4 * (x₁ * y₁ ^ 3) ^ 2) ^ 2 = (2 * S) ^ 4 := by ring
    linarith
  have hnn_lhs : 0 ≤ 4 * den a₁ b₁ := by
    have := den_nonneg a₁ b₁
    linarith
  have hnn_rhs : 0 ≤ den (a₁ + a₂) (b₁ + b₂) := den_nonneg _ _
  nlinarith

private def Hgt (t : ℝ) : Set Space := {x | t < x 0}
private def Hlt (t : ℝ) : Set Space := {x | x 0 < t}

private lemma isOpen_Hgt (t : ℝ) : IsOpen (Hgt t) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)

private lemma isOpen_Hlt (t : ℝ) : IsOpen (Hlt t) :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const

private lemma isOpen_half : IsOpen half := by
  simpa [half, Hgt] using isOpen_Hgt 0

private lemma isOpen_cap (n : ℕ) : IsOpen (cap n) := by
  have hcont : Continuous (fun x : Space => 2 * x 0 + (1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2) := by
    fun_prop
  exact isOpen_lt continuous_const hcont

private lemma isOpen_exterior : IsOpen exterior :=
  isOpen_lt continuous_const continuous_norm

private lemma volume_hyperplane_zero : volume ({x : Space | x 0 = 0}) = 0 := by
  let ker0 : Submodule ℝ Space :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  have hset : ({x : Space | x 0 = 0} : Set Space) = (ker0 : Set Space) := by
    ext x
    simp [ker0]
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : e0 ∈ ker0 := by
    rw [htop]
    trivial
  have h0 : e0 0 = 0 := hmem
  have h1 : e0 0 = 1 := e0_apply_zero
  linarith

private lemma volume_hyperplane (t : ℝ) : volume ({x : Space | x 0 = t}) = 0 := by
  have hpre : ({x : Space | x 0 = t} : Set Space) =
      (fun x : Space => x + (-(t • e0))) ⁻¹' {x : Space | x 0 = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, e0_apply_zero, mul_one]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add_right]
  exact volume_hyperplane_zero

private lemma integral_Hgt_add_Hlt {g : Space → ℝ} (hg : Integrable g) (t : ℝ) :
    (∫ x in Hgt t, g x) + (∫ x in Hlt t, g x) = ∫ x, g x := by
  have hdisj : Disjoint (Hgt t) (Hlt t) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Hgt, Hlt, Set.mem_ofPred_eq] at h1 h2
    linarith
  rw [← setIntegral_union hdisj (isOpen_Hlt t).measurableSet hg.integrableOn hg.integrableOn]
  have hae : (Hgt t ∪ Hlt t : Set Space) =ᵐ[volume] Set.univ := by
    rw [MeasureTheory.ae_eq_univ]
    have hsub : (Hgt t ∪ Hlt t)ᶜ ⊆ {x : Space | x 0 = t} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_union, Hgt, Hlt, Set.mem_ofPred_eq,
        not_or, not_lt] at hx ⊢
      linarith
    exact measure_mono_null hsub (volume_hyperplane t)
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ]

private lemma continuous_integral_Hgt {g : Space → ℝ} (hg : Integrable g) :
    Continuous (fun t : ℝ => ∫ x in Hgt t, g x) := by
  rw [continuous_iff_seqContinuous]
  intro u t hu
  have heq : (fun n => ∫ x in Hgt (u n), g x) = (fun n => ∫ x, (Hgt (u n)).indicator g x) :=
    funext fun n => (integral_indicator (isOpen_Hgt (u n)).measurableSet).symm
  have heq0 : (∫ x in Hgt t, g x) = ∫ x, (Hgt t).indicator g x :=
    (integral_indicator (isOpen_Hgt t).measurableSet).symm
  change Tendsto (fun n => ∫ x in Hgt (u n), g x) atTop (𝓝 (∫ x in Hgt t, g x))
  rw [heq, heq0]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) ?_ hg.norm ?_ ?_
  · intro n
    exact hg.aestronglyMeasurable.indicator (isOpen_Hgt (u n)).measurableSet
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Hgt (u n)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · have hne : ∀ᵐ x : Space ∂volume, x 0 ≠ t := by
      rw [ae_iff]
      simpa [not_not] using volume_hyperplane t
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hnot : x ∉ Hgt t := by
        simp [Hgt]
        linarith
      have hev : ∀ᶠ n in atTop, x 0 < u n := hu.eventually (Ioi_mem_nhds hlt)
      have hev_eq : ∀ᶠ n in atTop, (Hgt (u n)).indicator g x = (Hgt t).indicator g x := by
        filter_upwards [hev] with n hn
        have hnotn : x ∉ Hgt (u n) := by
          simp [Hgt]
          linarith
        simp [Set.indicator_of_notMem hnotn, Set.indicator_of_notMem hnot]
      exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h => h.symm)
    · have hmem : x ∈ Hgt t := hgt
      have hev : ∀ᶠ n in atTop, u n < x 0 := hu.eventually (Iio_mem_nhds hgt)
      have hev_eq : ∀ᶠ n in atTop, (Hgt (u n)).indicator g x = (Hgt t).indicator g x := by
        filter_upwards [hev] with n hn
        have hmemn : x ∈ Hgt (u n) := hn
        simp [Set.indicator_of_mem hmemn, Set.indicator_of_mem hmem]
      exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h => h.symm)

private lemma continuous_integral_Hlt {g : Space → ℝ} (hg : Integrable g) :
    Continuous (fun t : ℝ => ∫ x in Hlt t, g x) := by
  have hsub : (fun t : ℝ => ∫ x in Hlt t, g x) =
      fun t => (∫ x, g x) - (∫ x in Hgt t, g x) := by
    ext t
    linarith [integral_Hgt_add_Hlt hg t]
  rw [hsub]
  exact continuous_const.sub (continuous_integral_Hgt hg)

private lemma integral_pos_of_continuous_nonneg_of_pos_at {s : Set Space} (hs : IsOpen s)
    {g : Space → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g)
    (hg_nn : ∀ x, 0 ≤ g x) {x₀ : Space} (hx₀ : x₀ ∈ s) (hpos : 0 < g x₀) :
    0 < ∫ x in s, g x := by
  have hopen : IsOpen (s ∩ {x : Space | g x₀ / 2 < g x}) :=
    hs.inter (isOpen_lt continuous_const hg_cont)
  have hmem : x₀ ∈ s ∩ {x : Space | g x₀ / 2 < g x} :=
    ⟨hx₀, by show g x₀ / 2 < g x₀; linarith⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hmem
  have hball_sub : Metric.ball x₀ r ⊆ s := fun x hx => (hr_sub hx).1
  have hball_val : ∀ x ∈ Metric.ball x₀ r, g x₀ / 2 ≤ g x := fun x hx => le_of_lt (hr_sub hx).2
  have hvol_pos : 0 < volume.real (Metric.ball x₀ r) := by
    have hpos_m : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr_pos
    have hlt_top : volume (Metric.ball x₀ r) < ⊤ := measure_ball_lt_top
    exact ENNReal.toReal_pos hpos_m.ne' hlt_top.ne
  have h1 : (g x₀ / 2) * volume.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, g x := by
    calc
      (g x₀ / 2) * volume.real (Metric.ball x₀ r)
          = ∫ _ in Metric.ball x₀ r, (g x₀ / 2) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball x₀ r, g x := by
            refine setIntegral_mono_on ?_ hg_int.integrableOn measurableSet_ball hball_val
            exact integrableOn_const (by exact measure_ball_lt_top.ne)
  have h2 : ∫ x in Metric.ball x₀ r, g x ≤ ∫ x in s, g x :=
    setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nn)
      (Eventually.of_forall hball_sub)
  have h3 : 0 < (g x₀ / 2) * volume.real (Metric.ball x₀ r) := by positivity
  linarith

private lemma exists_radius_of_hasCompactSupport {u : Space → ℝ} (hu : HasCompactSupport u) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space, R ≤ ‖x‖ → u x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hu.isBounded.subset_closedBall (0 : Space)
  refine ⟨max R₀ 1 + 1, by positivity, fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ tsupport u := subset_tsupport u hne
  have hball := hR₀ hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  have : R₀ ≤ max R₀ 1 := le_max_left R₀ 1
  linarith

private lemma fderiv_eq_zero_of_eq_zero_on_open {u : Space → ℝ} {s : Set Space} (hs : IsOpen s)
    (hzero : ∀ x ∈ s, u x = 0) : ∀ x ∈ s, fderiv ℝ u x = 0 := by
  intro x hx
  have hev : u =ᶠ[𝓝 x] (fun _ : Space => (0 : ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, hzero⟩
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

private lemma eq_zero_on_Hgt_of_fderiv_eq_zero {u : Space → ℝ}
    (hu_smooth : ContDiff ℝ ⊤ u) (hu_supp : HasCompactSupport u) (t : ℝ)
    (hf0 : ∀ x ∈ Hgt t, fderiv ℝ u x = 0) : ∀ x ∈ Hgt t, u x = 0 := by
  have hconv : Convex ℝ (Hgt t) := by
    have : Hgt t = {x : Space | t < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap x} := rfl
    rw [this]
    exact convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear t
  have hdiff : DifferentiableOn ℝ u (Hgt t) :=
    (hu_smooth.differentiable (by simp)).differentiableOn
  have hfw : ∀ x ∈ Hgt t, fderivWithin ℝ u (Hgt t) x = 0 := by
    intro x hx
    rw [fderivWithin_of_isOpen (isOpen_Hgt t) hx]
    exact hf0 x hx
  obtain ⟨R, hRpos, hR⟩ := exists_radius_of_hasCompactSupport hu_supp
  let y : Space := (max (t + 1) R) • e0
  have hy_mem : y ∈ Hgt t := by
    show t < y 0
    simp [y, e0_apply_zero]
  have hy_zero : u y = 0 := by
    apply hR
    have hnn : 0 ≤ max (t + 1) R := le_trans hRpos.le (le_max_right (t + 1) R)
    rw [norm_smul, Real.norm_of_nonneg hnn, norm_e0, mul_one]
    exact le_max_right (t + 1) R
  intro x hx
  have hconst := hconv.is_const_of_fderivWithin_eq_zero hdiff hfw hx hy_mem
  rw [hconst, hy_zero]

private lemma cap_iff_exterior (n : ℕ) (y : Space) :
    (((n : ℝ) + 1) • y) ∈ cap n ↔ y + e0 ∈ exterior := by
  set lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  have hnorm_sq : ‖y + e0‖ ^ 2 = ‖y‖ ^ 2 + 2 * y 0 + 1 := by
    rw [@norm_add_sq_real Space _ _ y e0, norm_e0, real_inner_comm, inner_e0_left]
    ring
  have hcap : (lam • y) ∈ cap n ↔ 0 < 2 * y 0 + ‖y‖ ^ 2 := by
    change 0 < 2 * (lam • y) 0 + (1 / lam) * ‖lam • y‖ ^ 2 ↔ 0 < 2 * y 0 + ‖y‖ ^ 2
    have hsmul0 : (lam • y) 0 = lam * y 0 := rfl
    have hsmul_norm : ‖lam • y‖ ^ 2 = lam ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    rw [hsmul0, hsmul_norm]
    have hsimp : 2 * (lam * y 0) + (1 / lam) * (lam ^ 2 * ‖y‖ ^ 2) = lam * (2 * y 0 + ‖y‖ ^ 2) := by
      field_simp [hlam.ne']
    rw [hsimp]
    exact mul_pos_iff_of_pos_left hlam
  have hext : y + e0 ∈ exterior ↔ 0 < 2 * y 0 + ‖y‖ ^ 2 := by
    change 1 < ‖y + e0‖ ↔ 0 < 2 * y 0 + ‖y‖ ^ 2
    constructor
    · intro h
      have : 1 < ‖y + e0‖ ^ 2 := by nlinarith [norm_nonneg (y + e0)]
      linarith
    · intro h
      have hsq : 1 < ‖y + e0‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (y + e0)]
  exact hcap.trans hext.symm

private lemma integral_exterior_comp_affine (g : Space → ℝ) (n : ℕ) :
    (∫ y in exterior, g (((n : ℝ) + 1) • (y - e0))) =
      (((n : ℝ) + 1) ^ 3)⁻¹ * ∫ x in cap n, g x := by
  set lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  rw [← integral_indicator isOpen_exterior.measurableSet,
    ← integral_indicator (isOpen_cap n).measurableSet]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : Space => exterior.indicator (fun z => g (lam • (z - e0))) y) e0
  rw [← hshift]
  have hfun : (fun y : Space => exterior.indicator (fun z => g (lam • (z - e0))) (y + e0)) =
      fun y : Space => ((cap n).indicator g) (lam • y) := by
    ext y
    by_cases h : lam • y ∈ cap n
    · have he : y + e0 ∈ exterior := (cap_iff_exterior n y).mp h
      simp [Set.indicator_of_mem h, Set.indicator_of_mem he]
    · have he : y + e0 ∉ exterior := by rwa [← cap_iff_exterior n y]
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem he]
  rw [hfun, Measure.integral_comp_smul_of_nonneg volume ((cap n).indicator g) lam (hR := hlam.le)]
  have hdim : Module.finrank ℝ Space = 3 := by
    simp [Space]
  rw [hdim, smul_eq_mul]

private lemma cap_bound_of_admissible {C : ℝ} (hC : C ∈ admissible exterior)
    {v : Space → ℝ} (hv_smooth : ContDiff ℝ ⊤ v) (hv_supp : HasCompactSupport v) (n : ℕ) :
    (∫ x in cap n, (v x) ^ 4) ≤
      C * den (∫ x in cap n, (v x) ^ 2) (∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2) := by
  set lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  let aff : Space → Space := fun y => lam • (y - e0)
  let w : Space → ℝ := fun y => v (aff y)
  have haff_smooth : ContDiff ℝ ⊤ aff := by
    change ContDiff ℝ ⊤ (fun y : Space => lam • (y - e0))
    fun_prop
  have hw_smooth : ContDiff ℝ ⊤ w := hv_smooth.comp haff_smooth
  have hw_supp : HasCompactSupport w := by
    let eHomeo : Space ≃ₜ Space :=
      (Homeomorph.subRight e0).trans (Homeomorph.smulOfNeZero lam hlam.ne')
    have hcomp : w = v ∘ eHomeo := rfl
    rw [hcomp]
    exact hv_supp.comp_homeomorph eHomeo
  have hfderiv_w : ∀ y : Space, ‖fderiv ℝ w y‖ ^ 2 = lam ^ 2 * ‖fderiv ℝ v (aff y)‖ ^ 2 := by
    intro y
    have h1 : HasFDerivAt (fun z : Space => z - e0) (ContinuousLinearMap.id ℝ Space) y :=
      (hasFDerivAt_id y).sub_const e0
    have h2 : HasFDerivAt aff (lam • ContinuousLinearMap.id ℝ Space) y :=
      h1.const_smul lam
    have h3 : HasFDerivAt v (fderiv ℝ v (aff y)) (aff y) :=
      (hv_smooth.differentiable (by simp) (aff y)).hasFDerivAt
    have h4 : HasFDerivAt w ((fderiv ℝ v (aff y)).comp (lam • ContinuousLinearMap.id ℝ Space)) y :=
      h3.comp y h2
    rw [h4.fderiv]
    have hlin : (fderiv ℝ v (aff y)).comp (lam • ContinuousLinearMap.id ℝ Space) =
        lam • fderiv ℝ v (aff y) := by
      ext z
      simp
    rw [hlin, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
  have hbound := hC.2 w hw_smooth hw_supp
  have hI4 : (∫ y in exterior, (w y) ^ 4) = (lam ^ 3)⁻¹ * ∫ x in cap n, (v x) ^ 4 :=
    integral_exterior_comp_affine (fun x => (v x) ^ 4) n
  have hI2 : (∫ y in exterior, (w y) ^ 2) = (lam ^ 3)⁻¹ * ∫ x in cap n, (v x) ^ 2 :=
    integral_exterior_comp_affine (fun x => (v x) ^ 2) n
  have hIE : (∫ y in exterior, ‖fderiv ℝ w y‖ ^ 2) =
      lam⁻¹ * ∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2 := by
    have hrew : (fun y => ‖fderiv ℝ w y‖ ^ 2) =
        fun y => lam ^ 2 * ‖fderiv ℝ v (lam • (y - e0))‖ ^ 2 := by
      ext y
      exact hfderiv_w y
    rw [hrew, integral_const_mul, integral_exterior_comp_affine (fun x => ‖fderiv ℝ v x‖ ^ 2) n]
    have hmul : lam ^ 2 * (lam ^ 3)⁻¹ = lam⁻¹ := by
      field_simp [hlam.ne']
    rw [← mul_assoc, hmul]
  rw [hI4, hI2, hIE] at hbound
  have hM_nn : 0 ≤ ∫ x in cap n, (v x) ^ 2 :=
    setIntegral_nonneg (isOpen_cap n).measurableSet fun x _ => sq_nonneg _
  have hE_nn : 0 ≤ ∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2 :=
    setIntegral_nonneg (isOpen_cap n).measurableSet fun x _ => sq_nonneg _
  have hden_scale :
      den ((lam ^ 3)⁻¹ * ∫ x in cap n, (v x) ^ 2) (lam⁻¹ * ∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2) =
        (lam ^ 3)⁻¹ * den (∫ x in cap n, (v x) ^ 2) (∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2) := by
    unfold den
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), mul_pow]
    have hsq : Real.sqrt ((lam ^ 3)⁻¹) * (Real.sqrt lam⁻¹) ^ 3 = (lam ^ 3)⁻¹ := by
      have hsq2 : (Real.sqrt ((lam ^ 3)⁻¹) * (Real.sqrt lam⁻¹) ^ 3) ^ 2 = ((lam ^ 3)⁻¹) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 3 2, pow_mul,
          Real.sq_sqrt (by positivity)]
        field_simp [hlam.ne']
      have hnn1 : 0 ≤ Real.sqrt ((lam ^ 3)⁻¹) * (Real.sqrt lam⁻¹) ^ 3 := by positivity
      have hnn2 : 0 ≤ (lam ^ 3)⁻¹ := by positivity
      nlinarith
    calc
      Real.sqrt (lam ^ 3)⁻¹ * Real.sqrt (∫ x in cap n, v x ^ 2) *
          (Real.sqrt lam⁻¹ ^ 3 * Real.sqrt (∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2) ^ 3)
          = (Real.sqrt (lam ^ 3)⁻¹ * Real.sqrt lam⁻¹ ^ 3) *
              (Real.sqrt (∫ x in cap n, v x ^ 2) *
                Real.sqrt (∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2) ^ 3) := by ring
      _ = (lam ^ 3)⁻¹ * (Real.sqrt (∫ x in cap n, v x ^ 2) *
              Real.sqrt (∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2) ^ 3) := by rw [hsq]
  rw [hden_scale] at hbound
  have hpos_inv : (0 : ℝ) < (lam ^ 3)⁻¹ := by positivity
  have hbound' : (lam ^ 3)⁻¹ * (∫ x in cap n, (v x) ^ 4) ≤
      (lam ^ 3)⁻¹ * (C * den (∫ x in cap n, (v x) ^ 2) (∫ x in cap n, ‖fderiv ℝ v x‖ ^ 2)) := by
    linarith
  exact le_of_mul_le_mul_left hbound' hpos_inv

private lemma integrable_densities {v : Space → ℝ}
    (hv_smooth : ContDiff ℝ ⊤ v) (hv_supp : HasCompactSupport v) :
    Integrable (fun x => (v x) ^ 4) ∧
    Integrable (fun x => (v x) ^ 2) ∧
    Integrable (fun x => ‖fderiv ℝ v x‖ ^ 2) := by
  have hv_cont : Continuous v := hv_smooth.continuous
  have h4 : Integrable (fun x => (v x) ^ 4) :=
    ((continuous_pow 4).comp hv_cont).integrable_of_hasCompactSupport
      (hv_supp.comp_left (g := fun y : ℝ => y ^ 4) (by norm_num))
  have h2 : Integrable (fun x => (v x) ^ 2) :=
    ((continuous_pow 2).comp hv_cont).integrable_of_hasCompactSupport
      (hv_supp.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
  have hfd_cont : Continuous (fderiv ℝ v) := hv_smooth.continuous_fderiv (by simp)
  have hf_cont : Continuous (fun x => ‖fderiv ℝ v x‖ ^ 2) :=
    (continuous_pow 2).comp hfd_cont.norm
  have hf_supp : HasCompactSupport (fun x => ‖fderiv ℝ v x‖ ^ 2) :=
    (hv_supp.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have he : Integrable (fun x => ‖fderiv ℝ v x‖ ^ 2) :=
    hf_cont.integrable_of_hasCompactSupport hf_supp
  exact ⟨h4, h2, he⟩

end OMA.P_mo_117478_R1_H3

open OMA.P_mo_117478_R1_H3 in
theorem OMA.solution : OMA.R_mo_117478_R1.H3 := by
  intro c hc C hC r hr
  by_cases hr0 : r < 0
  · let B : Set Space := Metric.ball e0 (1 / 2)
    have hB_meas : MeasurableSet B := measurableSet_ball
    have hB_sub : B ⊆ half := by
      intro x hx
      show 0 < x 0
      have hdist : ‖x - e0‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
      have hcoord : |x 0 - 1| ≤ ‖x - e0‖ := by
        have h := PiLp.norm_apply_le (x - e0) (0 : Fin 3)
        simpa [e0_apply_zero] using h
      rw [abs_le] at hcoord
      linarith
    have hB_lt_top : volume B < ⊤ := measure_ball_lt_top
    have hB_pos : 0 < volume.real B :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume e0 (by norm_num)).ne' hB_lt_top.ne
    let m : Space → ℝ := B.indicator (fun _ => (1 : ℝ))
    have hm_int : Integrable m :=
      (integrableOn_const hB_lt_top.ne).integrable_indicator hB_meas
    have hm_half : (∫ x in half, m x) = volume.real B := by
      rw [← integral_indicator isOpen_half.measurableSet]
      have hind : half.indicator m = B.indicator (fun _ => (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ B
        · simp [m, Set.indicator_of_mem hx, Set.indicator_of_mem (hB_sub hx)]
        · by_cases hx' : x ∈ half
          · simp [m, Set.indicator_of_notMem hx, Set.indicator_of_mem hx']
          · simp [m, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hind, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hD_pos : 0 < den (∫ x in half, m x) (∫ x in half, m x) := by
      rw [hm_half]
      exact den_pos hB_pos hB_pos
    refine ⟨fun _ => 0, m, m, integrable_zero _ _ _, hm_int, hm_int, hD_pos, ?_, ?_⟩
    · simp only [integral_zero]
      nlinarith
    · intro n
      simp only [integral_zero]
      exact mul_nonneg hC.1 (den_nonneg _ _)
  · push Not at hr0
    have hnot_adm : r ∉ admissible Set.univ := fun h => not_le_of_gt hr (hc.2 h)
    have hex : ∃ u : Space → ℝ, ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧
        r * den (∫ x in Set.univ, (u x) ^ 2) (∫ x in Set.univ, ‖fderiv ℝ u x‖ ^ 2) <
          ∫ x in Set.univ, (u x) ^ 4 := by
      by_contra hno
      push Not at hno
      exact hnot_adm ⟨hr0, hno⟩
    obtain ⟨u, hu_smooth, hu_supp, hu_strict⟩ := hex
    simp only [Measure.restrict_univ] at hu_strict
    let F : Space → ℝ := fun x => (u x) ^ 4
    let M : Space → ℝ := fun x => (u x) ^ 2
    let E : Space → ℝ := fun x => ‖fderiv ℝ u x‖ ^ 2
    obtain ⟨hF_int, hM_int, hE_int⟩ := integrable_densities hu_smooth hu_supp
    have hM_cont : Continuous M := (continuous_pow 2).comp hu_smooth.continuous
    have hE_cont : Continuous E := (continuous_pow 2).comp (hu_smooth.continuous_fderiv (by simp)).norm
    have hF_pos : 0 < ∫ x, F x := by
      have hnn : 0 ≤ r * den (∫ x, M x) (∫ x, E x) := mul_nonneg hr0 (den_nonneg _ _)
      linarith
    have hu_ne_zero : ∃ x₀ : Space, u x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∫ x, F x = 0 := by
        have : F = fun _ => 0 := by ext x; simp [F, hall x]
        rw [this, integral_zero]
      linarith
    obtain ⟨x₀, hx₀⟩ := hu_ne_zero
    have hM_pos : 0 < ∫ x, M x := by
      have h := integral_pos_of_continuous_nonneg_of_pos_at isOpen_univ
        hM_cont hM_int (fun x => sq_nonneg _) (Set.mem_univ x₀)
        (sq_pos_of_ne_zero hx₀)
      simpa [Measure.restrict_univ] using h
    have hE_pos : 0 < ∫ x, E x := by
      by_contra hle
      push Not at hle
      have hnn : 0 ≤ ∫ x, E x := integral_nonneg fun x => sq_nonneg _
      have h0 : ∫ x, E x = 0 := le_antisymm hle hnn
      have hf0 : ∀ x : Space, fderiv ℝ u x = 0 := by
        intro x
        by_contra hne
        have hpos := integral_pos_of_continuous_nonneg_of_pos_at isOpen_univ
          hE_cont hE_int (fun y => sq_nonneg _)
          (Set.mem_univ x) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
        simp only [Measure.restrict_univ] at hpos
        linarith
      obtain ⟨R, hRpos, hR⟩ := exists_radius_of_hasCompactSupport hu_supp
      have hconst := is_const_of_fderiv_eq_zero (hu_smooth.differentiable (by simp)) hf0 x₀ (R • e0)
      have hzero : u (R • e0) = 0 := by
        apply hR
        rw [norm_smul, Real.norm_of_nonneg hRpos.le, norm_e0, mul_one]
      exact hx₀ (hconst.trans hzero)
    have hD_total_pos : 0 < den (∫ x, M x) (∫ x, E x) := den_pos hM_pos hE_pos
    let dGt : ℝ → ℝ := fun t => den (∫ x in Hgt t, M x) (∫ x in Hgt t, E x)
    let dLt : ℝ → ℝ := fun t => den (∫ x in Hlt t, M x) (∫ x in Hlt t, E x)
    let Φ : ℝ → ℝ := fun t => dLt t - dGt t
    have hΦ_cont : Continuous Φ := by
      have h1 : Continuous dLt :=
        (Real.continuous_sqrt.comp (continuous_integral_Hlt hM_int)).mul
          ((Real.continuous_sqrt.comp (continuous_integral_Hlt hE_int)).pow 3)
      have h2 : Continuous dGt :=
        (Real.continuous_sqrt.comp (continuous_integral_Hgt hM_int)).mul
          ((Real.continuous_sqrt.comp (continuous_integral_Hgt hE_int)).pow 3)
      exact h1.sub h2
    obtain ⟨R, hRpos, hR⟩ := exists_radius_of_hasCompactSupport hu_supp
    have hcoord_le_norm : ∀ x : Space, |x 0| ≤ ‖x‖ := fun x =>
      PiLp.norm_apply_le x (0 : Fin 3)
    have hu_zero_Hlt_negR : ∀ x ∈ Hlt (-R), u x = 0 := by
      intro x hx
      apply hR
      have h1 : x 0 < -R := hx
      have h2 := hcoord_le_norm x
      rw [abs_le] at h2
      linarith
    have hu_zero_Hgt_R : ∀ x ∈ Hgt R, u x = 0 := by
      intro x hx
      apply hR
      have h1 : R < x 0 := hx
      have h2 := hcoord_le_norm x
      rw [abs_le] at h2
      linarith
    have hM_lt_negR : ∫ x in Hlt (-R), M x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [M, hu_zero_Hlt_negR x hx]
    have hE_lt_negR : ∫ x in Hlt (-R), E x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        simp [E, fderiv_eq_zero_of_eq_zero_on_open (isOpen_Hlt (-R)) hu_zero_Hlt_negR x hx]
    have hM_gt_R : ∫ x in Hgt R, M x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [M, hu_zero_Hgt_R x hx]
    have hE_gt_R : ∫ x in Hgt R, E x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        simp [E, fderiv_eq_zero_of_eq_zero_on_open (isOpen_Hgt R) hu_zero_Hgt_R x hx]
    have hΦ_negR : Φ (-R) < 0 := by
      have hM_gt : ∫ x in Hgt (-R), M x = ∫ x, M x := by
        linarith [integral_Hgt_add_Hlt hM_int (-R), hM_lt_negR]
      have hE_gt : ∫ x in Hgt (-R), E x = ∫ x, E x := by
        linarith [integral_Hgt_add_Hlt hE_int (-R), hE_lt_negR]
      simp only [Φ, dLt, dGt, hM_lt_negR, hE_lt_negR, hM_gt, hE_gt, den, Real.sqrt_zero,
        zero_mul]
      linarith [show 0 < Real.sqrt (∫ x, M x) * Real.sqrt (∫ x, E x) ^ 3 from hD_total_pos]
    have hΦ_R : 0 < Φ R := by
      have hM_lt : ∫ x in Hlt R, M x = ∫ x, M x := by
        linarith [integral_Hgt_add_Hlt hM_int R, hM_gt_R]
      have hE_lt : ∫ x in Hlt R, E x = ∫ x, E x := by
        linarith [integral_Hgt_add_Hlt hE_int R, hE_gt_R]
      simp only [Φ, dLt, dGt, hM_gt_R, hE_gt_R, hM_lt, hE_lt, den, Real.sqrt_zero,
        zero_mul, sub_zero]
      exact hD_total_pos
    have hmem_zero : (0 : ℝ) ∈ Set.Icc (Φ (-R)) (Φ R) := ⟨hΦ_negR.le, hΦ_R.le⟩
    obtain ⟨t₀, _ht₀_mem, ht₀_zero⟩ :=
      intermediate_value_Icc (show (-R : ℝ) ≤ R by linarith) hΦ_cont.continuousOn hmem_zero
    have hd_eq : dGt t₀ = dLt t₀ := by
      simp only [Φ] at ht₀_zero
      linarith
    set D : ℝ := dGt t₀
    have hM_gt_nn : 0 ≤ ∫ x in Hgt t₀, M x :=
      setIntegral_nonneg (isOpen_Hgt t₀).measurableSet fun x _ => sq_nonneg _
    have hM_lt_nn : 0 ≤ ∫ x in Hlt t₀, M x :=
      setIntegral_nonneg (isOpen_Hlt t₀).measurableSet fun x _ => sq_nonneg _
    have hE_gt_nn : 0 ≤ ∫ x in Hgt t₀, E x :=
      setIntegral_nonneg (isOpen_Hgt t₀).measurableSet fun x _ => sq_nonneg _
    have hE_lt_nn : 0 ≤ ∫ x in Hlt t₀, E x :=
      setIntegral_nonneg (isOpen_Hlt t₀).measurableSet fun x _ => sq_nonneg _
    have hD_pos : 0 < D := by
      rcases eq_or_lt_of_le (den_nonneg (∫ x in Hgt t₀, M x) (∫ x in Hgt t₀, E x)) with h0 | hpos
      · exfalso
        have h0' : Real.sqrt (∫ x in Hgt t₀, M x) * (Real.sqrt (∫ x in Hgt t₀, E x)) ^ 3 = 0 := h0.symm
        have hM_or_E : ∫ x in Hgt t₀, M x = 0 ∨ ∫ x in Hgt t₀, E x = 0 := by
          rcases mul_eq_zero.mp h0' with h1 | h2
          · left
            exact (Real.sqrt_eq_zero hM_gt_nn).mp h1
          · right
            exact (Real.sqrt_eq_zero hE_gt_nn).mp (eq_zero_of_pow_eq_zero h2)
        have hu_zero_gt : ∀ x ∈ Hgt t₀, u x = 0 := by
          rcases hM_or_E with hM0 | hE0
          · intro x hx
            by_contra hne
            have hpos := integral_pos_of_continuous_nonneg_of_pos_at (isOpen_Hgt t₀)
              hM_cont hM_int (fun y => sq_nonneg _) hx (sq_pos_of_ne_zero hne)
            linarith
          · refine eq_zero_on_Hgt_of_fderiv_eq_zero hu_smooth hu_supp t₀ fun x hx => ?_
            by_contra hne
            have hpos := integral_pos_of_continuous_nonneg_of_pos_at (isOpen_Hgt t₀)
              hE_cont hE_int (fun y => sq_nonneg _)
              hx (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
            linarith
        have hM_gt0 : ∫ x in Hgt t₀, M x = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [M, hu_zero_gt x hx]
        have hE_gt0 : ∫ x in Hgt t₀, E x = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
            simp [E, fderiv_eq_zero_of_eq_zero_on_open (isOpen_Hgt t₀) hu_zero_gt x hx]
        have hM_lt_eq : ∫ x in Hlt t₀, M x = ∫ x, M x := by
          linarith [integral_Hgt_add_Hlt hM_int t₀, hM_gt0]
        have hE_lt_eq : ∫ x in Hlt t₀, E x = ∫ x, E x := by
          linarith [integral_Hgt_add_Hlt hE_int t₀, hE_gt0]
        have hdlt_pos : 0 < dLt t₀ := by
          simp only [dLt, hM_lt_eq, hE_lt_eq]
          exact hD_total_pos
        linarith
      · exact hpos
    have h4D : 4 * D ≤ den (∫ x, M x) (∫ x, E x) := by
      have hsumM := integral_Hgt_add_Hlt hM_int t₀
      have hsumE := integral_Hgt_add_Hlt hE_int t₀
      rw [← hsumM, ← hsumE]
      exact four_mul_den_le hM_gt_nn hM_lt_nn hE_gt_nn hE_lt_nn hd_eq
    have hsumF := integral_Hgt_add_Hlt hF_int t₀
    have hgt_or_lt : 2 * r * D < ∫ x in Hgt t₀, F x ∨ 2 * r * D < ∫ x in Hlt t₀, F x := by
      by_contra hboth
      push Not at hboth
      have h1 : 4 * r * D ≤ r * den (∫ x, M x) (∫ x, E x) := by
        have := mul_le_mul_of_nonneg_left h4D hr0
        linarith
      linarith
    rcases hgt_or_lt with hwin_gt | hwin_lt
    · let v : Space → ℝ := fun x => u (x + t₀ • e0)
      have hv_smooth : ContDiff ℝ ⊤ v := hu_smooth.comp (contDiff_id.add contDiff_const)
      have hv_supp : HasCompactSupport v := hu_supp.comp_homeomorph (Homeomorph.addRight (t₀ • e0))
      obtain ⟨hf_int, hm_int, he_int⟩ := integrable_densities hv_smooth hv_supp
      have hfderiv_v : ∀ x : Space, fderiv ℝ v x = fderiv ℝ u (x + t₀ • e0) := by
        intro x
        have h1 : HasFDerivAt (fun y : Space => y + t₀ • e0) (ContinuousLinearMap.id ℝ Space) x :=
          (hasFDerivAt_id x).add_const (t₀ • e0)
        have h2 : HasFDerivAt u (fderiv ℝ u (x + t₀ • e0)) (x + t₀ • e0) :=
          (hu_smooth.differentiable (by simp) (x + t₀ • e0)).hasFDerivAt
        have hcomp : HasFDerivAt v ((fderiv ℝ u (x + t₀ • e0)).comp (ContinuousLinearMap.id ℝ Space)) x :=
          h2.comp x h1
        simpa using hcomp.fderiv
      have hshift_half : ∀ g : Space → ℝ,
          (∫ x in half, g (x + t₀ • e0)) = ∫ x in Hgt t₀, g x := by
        intro g
        rw [← integral_indicator isOpen_half.measurableSet,
          ← integral_indicator (isOpen_Hgt t₀).measurableSet]
        have htr := integral_add_right_eq_self (μ := volume) ((Hgt t₀).indicator g) (t₀ • e0)
        rw [← htr]
        congr 1
        ext x
        have hiff : x ∈ half ↔ x + t₀ • e0 ∈ Hgt t₀ := by
          change 0 < x 0 ↔ t₀ < (x + t₀ • e0) 0
          simp [e0_apply_zero]
        by_cases hx : x ∈ half
        · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
      have hI4 : (∫ x in half, (v x) ^ 4) = ∫ x in Hgt t₀, F x := hshift_half F
      have hI2 : (∫ x in half, (v x) ^ 2) = ∫ x in Hgt t₀, M x := hshift_half M
      have hIE : (∫ x in half, ‖fderiv ℝ v x‖ ^ 2) = ∫ x in Hgt t₀, E x := by
        have : (fun x => ‖fderiv ℝ v x‖ ^ 2) = fun x => E (x + t₀ • e0) := by
          ext x; simp [E, hfderiv_v x]
        rw [this]
        exact hshift_half E
      refine ⟨fun x => (v x) ^ 4, fun x => (v x) ^ 2, fun x => ‖fderiv ℝ v x‖ ^ 2,
        hf_int, hm_int, he_int, ?_, ?_, fun n => cap_bound_of_admissible hC hv_smooth hv_supp n⟩
      · rw [hI2, hIE]
        exact hD_pos
      · rw [hI4, hI2, hIE]
        exact hwin_gt
    · let v : Space → ℝ := fun x => u (t₀ • e0 - x)
      have hv_smooth : ContDiff ℝ ⊤ v := hu_smooth.comp (contDiff_const.sub contDiff_id)
      have hv_supp : HasCompactSupport v :=
        hu_supp.comp_homeomorph ((Homeomorph.neg Space).trans (Homeomorph.addLeft (t₀ • e0)))
      obtain ⟨hf_int, hm_int, he_int⟩ := integrable_densities hv_smooth hv_supp
      have hfderiv_v : ∀ x : Space, ‖fderiv ℝ v x‖ = ‖fderiv ℝ u (t₀ • e0 - x)‖ := by
        intro x
        have h1 : HasFDerivAt (fun y : Space => t₀ • e0 - y) (-ContinuousLinearMap.id ℝ Space) x := by
          simpa [sub_eq_add_neg] using (hasFDerivAt_id x).neg.const_add (t₀ • e0)
        have h2 : HasFDerivAt u (fderiv ℝ u (t₀ • e0 - x)) (t₀ • e0 - x) :=
          (hu_smooth.differentiable (by simp) (t₀ • e0 - x)).hasFDerivAt
        have hcomp : HasFDerivAt v ((fderiv ℝ u (t₀ • e0 - x)).comp (-ContinuousLinearMap.id ℝ Space)) x :=
          h2.comp x h1
        rw [hcomp.fderiv]
        have hlin : (fderiv ℝ u (t₀ • e0 - x)).comp (-ContinuousLinearMap.id ℝ Space) =
            -fderiv ℝ u (t₀ • e0 - x) := by
          ext z
          simp
        rw [hlin, norm_neg]
      have hrefl_half : ∀ g : Space → ℝ,
          (∫ x in half, g (t₀ • e0 - x)) = ∫ x in Hlt t₀, g x := by
        intro g
        rw [← integral_indicator isOpen_half.measurableSet,
          ← integral_indicator (isOpen_Hlt t₀).measurableSet]
        have htr : (∫ x, (Hlt t₀).indicator g (t₀ • e0 - x)) = ∫ x, (Hlt t₀).indicator g x := by
          simpa [sub_eq_add_neg] using integral_sub_left_eq_self ((Hlt t₀).indicator g) volume (t₀ • e0)
        rw [← htr]
        congr 1
        ext x
        have hiff : x ∈ half ↔ t₀ • e0 - x ∈ Hlt t₀ := by
          change 0 < x 0 ↔ (t₀ • e0 - x) 0 < t₀
          simp [e0_apply_zero]
        by_cases hx : x ∈ half
        · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
      have hI4 : (∫ x in half, (v x) ^ 4) = ∫ x in Hlt t₀, F x := hrefl_half F
      have hI2 : (∫ x in half, (v x) ^ 2) = ∫ x in Hlt t₀, M x := hrefl_half M
      have hIE : (∫ x in half, ‖fderiv ℝ v x‖ ^ 2) = ∫ x in Hlt t₀, E x := by
        have : (fun x => ‖fderiv ℝ v x‖ ^ 2) = fun x => E (t₀ • e0 - x) := by
          ext x; simp [E, hfderiv_v x]
        rw [this]
        exact hrefl_half E
      refine ⟨fun x => (v x) ^ 4, fun x => (v x) ^ 2, fun x => ‖fderiv ℝ v x‖ ^ 2,
        hf_int, hm_int, he_int, ?_, ?_, fun n => cap_bound_of_admissible hC hv_smooth hv_supp n⟩
      · rw [hI2, hIE]
        change 0 < dLt t₀
        linarith
      · rw [hI4, hI2, hIE]
        change (2 * r) * dLt t₀ < ∫ x in Hlt t₀, F x
        rw [← hd_eq]
        exact hwin_lt
