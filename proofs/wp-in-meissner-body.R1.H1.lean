import OMAReductions.R_wp_in_meissner_body_R1

/-!
# Bodies of revolution of constant width 1 (Campi-Colesanti-Gronchi theorem)

We prove `OMA.R_wp_in_meissner_body_R1.H1`: every three-dimensional body of revolution
of constant width `1` has Lebesgue volume at least `meissnerVolume`.

In fact, we prove the sharp Campi-Colesanti-Gronchi lower bound: every axisymmetric body
of constant width `1` has volume at least `(2 / 3 - π / 6) * π` (the volume of the
revolved Reuleaux triangle), and then verify numerically that
`meissnerVolume ≤ (2 / 3 - π / 6) * π`.

Proof outline:
1. Translate the axis point to the origin and apply a Householder linear isometry sending
   the axis unit vector `u` to `e₀ = (1, 0, 0)`. Both `IsConstantWidthOne` and `volume`
   are invariant under Euclidean isometries.
2. For every angle `θ ∈ [0, π/2]`, strict convexity / Cauchy-Schwarz on opposite support
   hyperplanes yields support points `p(θ) = (x(θ), r(θ), 0)` and
   `p(π - θ) = (x(π - θ), r(π - θ), 0)` in `K` satisfying the exact relations
   `x(θ) - x(π - θ) = cos θ`, `r(θ) + r(π - θ) = sin θ`, `0 ≤ r(θ), r(π - θ) ≤ 1/2`,
   monotonicity of `x` and `r`, and tangent bounds on `Δx` and `Δx'`.
3. Disjoint open cylinders inscribed in `K` along a uniform angular grid
   `θ_k = k * π / (6 * M * K)` up to `b = π/2 - π / (6 * M)` lower-bound `(volume K).toReal / π`
   by a finite Riemann-Stieltjes sum.
4. Writing `u_k = (r(θ_k) - r(π - θ_k)) / 2`, we have `|u_k| ≤ (1/2) min(sin θ_k, 1 - sin θ_k)`.
   Discrete summation by parts together with `cos(θ - h) - 2 cos θ + cos(θ + h) ≤ 0` and
   elementary antiderivatives `G`, `H₁`, `H₂` yields
   `(2 / 3 - π / 6) - cos b - C_M / K ≤ (volume K).toReal / π`.
5. Letting `K → ∞` and then `M → ∞` proves `(2 / 3 - π / 6) * π ≤ (volume K).toReal`,
   which exceeds `meissnerVolume`.
-/

namespace OMA.P_wp_in_meissner_body_R1_H1

open MeasureTheory
open OMA.S_wp_in_meissner_body
open OMA.R_wp_in_meissner_body_R1
open scoped Classical

/- Part 1: Numerical comparison `meissnerVolume ≤ (2 / 3 - π / 6) * π`. -/

private lemma meissnerVolume_le_reuleaux :
    meissnerVolume ≤ (2 / 3 - Real.pi / 6) * Real.pi := by
  have hcos1 : |Real.cos (61 / 200 : ℝ) - (1 - (61 / 200 : ℝ) ^ 2 / 2)| ≤
      |(61 / 200 : ℝ)| ^ 4 * (5 / 96) := Real.cos_bound (by norm_num)
  have hcos1_lb : (95303 / 100000 : ℝ) < Real.cos (61 / 200 : ℝ) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 61 / 200)] at hcos1
    linarith [(abs_le.mp hcos1).1]
  have hcos2_lb : (8165 / 10000 : ℝ) < Real.cos (61 / 100 : ℝ) := by
    have h2 : (61 / 100 : ℝ) = 2 * (61 / 200 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]
    nlinarith
  have hcos4_gt : (1 / 3 : ℝ) < Real.cos (61 / 50 : ℝ) := by
    have h2 : (61 / 50 : ℝ) = 2 * (61 / 100 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]
    nlinarith
  have harccos_gt : (61 / 50 : ℝ) < Real.arccos (1 / 3 : ℝ) := by
    have hpi : (61 / 50 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hlt := Real.strictAntiOn_arccos
      ⟨by norm_num, by norm_num⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hcos4_gt
    rwa [Real.arccos_cos (by norm_num) hpi] at hlt
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hcoef : Real.pi / 6 ≤ Real.sqrt 3 / 4 * Real.arccos (1 / 3 : ℝ) := by
    nlinarith [harccos_gt, hsqrt3_gt, hsqrt3_pos, hpi_lt]
  unfold meissnerVolume
  exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le

/- Part 2: Euclidean isometries, Householder reflection, and rotational symmetries. -/

private lemma isometry_decomp (g : E ≃ᵢ E) (x : E) :
    g x = g 0 + g.toRealAffineIsometryEquiv.linearIsometryEquiv x := by
  have h1 := g.toRealAffineIsometryEquiv.map_vsub x 0
  change g.toRealAffineIsometryEquiv.linearIsometryEquiv (x - 0) = g x - g 0 at h1
  rw [sub_zero] at h1
  exact eq_add_of_sub_eq' h1.symm

private lemma volume_isometry_image (g : E ≃ᵢ E) (K : Set E) :
    volume (g '' K) = volume K := by
  let L : E ≃ₗᵢ[ℝ] E := g.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hcomp : g '' K = (fun y : E => g 0 + y) '' (L '' K) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, (isometry_decomp g x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, isometry_decomp g x⟩
  have htrans : volume ((fun y : E => g 0 + y) '' (L '' K)) = volume (L '' K) := by
    rw [Set.image_add_left, measure_preimage_add]
  have hlin : L '' K = L.symm ⁻¹' K := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy, L.symm_apply_apply],
      fun hy => ⟨L.symm y, hy, L.apply_symm_apply y⟩⟩
  rw [hcomp, htrans, hlin]
  exact L.symm.measurePreserving.measure_preimage_emb
    L.symm.toHomeomorph.measurableEmbedding K

private lemma sSup_sub_sInf_add_left (c : ℝ) {S : Set ℝ}
    (hne : S.Nonempty) (hcpt : IsCompact S) :
    sSup ((fun t : ℝ => c + t) '' S) - sInf ((fun t : ℝ => c + t) '' S) =
      sSup S - sInf S := by
  have hcpt_img : IsCompact ((fun t : ℝ => c + t) '' S) :=
    hcpt.image (continuous_const.add continuous_id)
  have hsup : sSup ((fun t : ℝ => c + t) '' S) = c + sSup S := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_right (le_csSup hcpt.bddAbove ht) c
    · have hle : sSup S ≤ sSup ((fun t : ℝ => c + t) '' S) - c := by
        refine csSup_le hne (fun t ht => ?_)
        have hmem : c + t ∈ (fun s : ℝ => c + s) '' S := ⟨t, ht, rfl⟩
        linarith [le_csSup hcpt_img.bddAbove hmem]
      linarith
  have hinf : sInf ((fun t : ℝ => c + t) '' S) = c + sInf S := by
    apply le_antisymm
    · have hle : sInf ((fun t : ℝ => c + t) '' S) - c ≤ sInf S := by
        refine le_csInf hne (fun t ht => ?_)
        have hmem : c + t ∈ (fun s : ℝ => c + s) '' S := ⟨t, ht, rfl⟩
        linarith [csInf_le hcpt_img.bddBelow hmem]
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_right (csInf_le hcpt.bddBelow ht) c
  rw [hsup, hinf]
  ring

private lemma isConstantWidthOne_isometry_image (g : E ≃ᵢ E) {K : Set E}
    (hK : IsConstantWidthOne K) : IsConstantWidthOne (g '' K) := by
  rcases hK with ⟨hne, hcpt, hconv, hwidth⟩
  let L : E ≃ₗᵢ[ℝ] E := g.toRealAffineIsometryEquiv.linearIsometryEquiv
  refine ⟨hne.image g, hcpt.image g.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
    rw [isometry_decomp g x, isometry_decomp g y, isometry_decomp g (a • x + b • y),
      map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hab, one_smul]
  · intro u hu
    have himg : (fun z : E => inner ℝ u z) '' (g '' K) =
        (fun t : ℝ => inner ℝ u (g 0) + t) ''
          ((fun x : E => inner ℝ (L.symm u) x) '' K) := by
      ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨inner ℝ (L.symm u) x, ⟨x, hx, rfl⟩, ?_⟩
        rw [isometry_decomp g x, inner_add_right]
        have hinner : inner ℝ u (L x) = inner ℝ (L.symm u) x := by
          conv_lhs => rw [← L.apply_symm_apply u]
          exact L.inner_map_map (L.symm u) x
        rw [hinner]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
        rw [isometry_decomp g x, inner_add_right]
        have hinner : inner ℝ u (L x) = inner ℝ (L.symm u) x := by
          conv_lhs => rw [← L.apply_symm_apply u]
          exact L.inner_map_map (L.symm u) x
        rw [hinner]
    rw [himg, sSup_sub_sInf_add_left _ (hne.image _)
      (hcpt.image (continuous_const.inner continuous_id'))]
    exact hwidth (L.symm u) (by rw [L.symm.norm_map, hu])

private noncomputable def e0 : E := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma exists_linearIsometryEquiv_map_e0 {u : E} (hu : ‖u‖ = 1) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L u = e0 := by
  by_cases hue : u = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ E, by simp [hue]⟩
  · let v : E := u - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hue
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let f : E →ₗ[ℝ] E :=
      { toFun := fun x => x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_div, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, inner_smul_right]
          rw [show 2 * (r * inner ℝ v x) / ‖v‖ ^ 2 = r * (2 * inner ℝ v x / ‖v‖ ^ 2) by ring,
            mul_smul, ← smul_sub] }
    have hf_inv : ∀ x : E, f (f x) = x := by
      intro x
      dsimp [f]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (inner ℝ v x - 2 * inner ℝ v x / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ v x / ‖v‖ ^ 2) := by
        field_simp [hv_sq_pos.ne']
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x : E, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [f]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x v]
        field_simp [hv_sq_pos.ne']
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let L : E ≃ₗᵢ[ℝ] E :=
      { toLinearEquiv := LinearEquiv.ofLinearMap f f (LinearMap.ext hf_inv) (LinearMap.ext hf_inv)
        norm_map' := hf_norm }
    refine ⟨L, ?_⟩
    change u - (2 * inner ℝ v u / ‖v‖ ^ 2) • v = e0
    have hvu : 2 * inner ℝ v u = ‖v‖ ^ 2 := by
      dsimp [v]
      rw [norm_sub_sq_real, hu, norm_e0, inner_sub_left, real_inner_self_eq_norm_sq, hu,
        real_inner_comm e0 u]
      ring
    rw [hvu, div_self hv_sq_pos.ne', one_smul]
    dsimp [v]
    abel

private noncomputable def vec3 (a b c : ℝ) : E :=
  WithLp.toLp 2 ![a, b, c]

@[simp] private lemma vec3_0 (a b c : ℝ) : (vec3 a b c) 0 = a := rfl
@[simp] private lemma vec3_1 (a b c : ℝ) : (vec3 a b c) 1 = b := rfl
@[simp] private lemma vec3_2 (a b c : ℝ) : (vec3 a b c) 2 = c := rfl

private lemma inner_eq_sum3 (x y : E) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_eq_sum3 (x : E) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
  ring

private lemma ext3 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private noncomputable def reflY : E ≃ₗᵢ[ℝ] E :=
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x => vec3 (x 0) (-(x 1)) (x 2)
      map_add' := fun x y => by apply ext3 <;> (simp; try ring)
      map_smul' := fun r x => by apply ext3 <;> (simp; try ring) }
  { toLinearEquiv := LinearEquiv.ofLinearMap f f
      (LinearMap.ext fun x => by apply ext3 <;> simp [f])
      (LinearMap.ext fun x => by apply ext3 <;> simp [f])
    norm_map' := fun x => by
      change ‖f x‖ = ‖x‖
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum3, norm_sq_eq_sum3]
        simp [f]
      nlinarith [norm_nonneg (f x), norm_nonneg x] }

@[simp] private lemma reflY_apply (x : E) : reflY x = vec3 (x 0) (-(x 1)) (x 2) := rfl

private lemma reflY_e0 : reflY e0 = e0 := by
  apply ext3 <;> simp [e0]

private noncomputable def reflZ : E ≃ₗᵢ[ℝ] E :=
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x => vec3 (x 0) (x 1) (-(x 2))
      map_add' := fun x y => by apply ext3 <;> (simp; try ring)
      map_smul' := fun r x => by apply ext3 <;> (simp; try ring) }
  { toLinearEquiv := LinearEquiv.ofLinearMap f f
      (LinearMap.ext fun x => by apply ext3 <;> simp [f])
      (LinearMap.ext fun x => by apply ext3 <;> simp [f])
    norm_map' := fun x => by
      change ‖f x‖ = ‖x‖
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum3, norm_sq_eq_sum3]
        simp [f]
      nlinarith [norm_nonneg (f x), norm_nonneg x] }

@[simp] private lemma reflZ_apply (x : E) : reflZ x = vec3 (x 0) (x 1) (-(x 2)) := rfl

private lemma reflZ_e0 : reflZ e0 = e0 := by
  apply ext3 <;> simp [e0]

private noncomputable def rotYZ (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : E ≃ₗᵢ[ℝ] E :=
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x => vec3 (x 0) (c * x 1 - s * x 2) (s * x 1 + c * x 2)
      map_add' := fun x y => by apply ext3 <;> simp <;> ring
      map_smul' := fun r x => by apply ext3 <;> simp <;> ring }
  let g : E →ₗ[ℝ] E :=
    { toFun := fun x => vec3 (x 0) (c * x 1 + s * x 2) (-s * x 1 + c * x 2)
      map_add' := fun x y => by apply ext3 <;> simp <;> ring
      map_smul' := fun r x => by apply ext3 <;> simp <;> ring }
  { toLinearEquiv := LinearEquiv.ofLinearMap f g
      (LinearMap.ext fun x => by
        apply ext3
        · rfl
        · change c * (c * x 1 + s * x 2) - s * (-s * x 1 + c * x 2) = x 1
          linear_combination x 1 * hcs
        · change s * (c * x 1 + s * x 2) + c * (-s * x 1 + c * x 2) = x 2
          linear_combination x 2 * hcs)
      (LinearMap.ext fun x => by
        apply ext3
        · rfl
        · change c * (c * x 1 - s * x 2) + s * (s * x 1 + c * x 2) = x 1
          linear_combination x 1 * hcs
        · change -s * (c * x 1 - s * x 2) + c * (s * x 1 + c * x 2) = x 2
          linear_combination x 2 * hcs)
    norm_map' := fun x => by
      change ‖f x‖ = ‖x‖
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_sum3, norm_sq_eq_sum3]
        change (x 0) ^ 2 + (c * x 1 - s * x 2) ^ 2 + (s * x 1 + c * x 2) ^ 2 =
          (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
        linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * hcs
      nlinarith [norm_nonneg (f x), norm_nonneg x] }

@[simp] private lemma rotYZ_apply (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (x : E) :
    rotYZ c s hcs x = vec3 (x 0) (c * x 1 - s * x 2) (s * x 1 + c * x 2) := rfl

private lemma rotYZ_e0 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : rotYZ c s hcs e0 = e0 := by
  apply ext3 <;> simp [e0]

/- Part 3: Cylinder volume via `splitE : E ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2)`. -/

private noncomputable def splitE : E ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma splitE_measurePreserving : MeasurePreserving splitE volume volume := by
  unfold splitE
  refine MeasurePreserving.trans (μb := (volume : Measure (ℝ × (Fin 2 → ℝ)))) ?_ ?_
  · exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  · exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))

private lemma splitE_fst (p : E) : (splitE p).1 = p 0 := rfl

private lemma splitE_snd_norm_sq (p : E) :
    ‖(splitE p).2‖ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  change p 1 * p 1 + p 2 * p 2 = (p 1) ^ 2 + (p 2) ^ 2
  ring

private def cyl (a b ρ : ℝ) : Set E :=
  splitE ⁻¹' (Set.Ioo a b ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ)

private lemma measurableSet_cyl (a b ρ : ℝ) : MeasurableSet (cyl a b ρ) :=
  (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet).preimage splitE.measurable

private lemma mem_cyl_iff (a b ρ : ℝ) (hρ : 0 ≤ ρ) (p : E) :
    p ∈ cyl a b ρ ↔ a < p 0 ∧ p 0 < b ∧ (p 1) ^ 2 + (p 2) ^ 2 < ρ ^ 2 := by
  simp only [cyl, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, Metric.mem_ball,
    dist_zero_right, splitE_fst]
  constructor
  · rintro ⟨⟨ha, hb⟩, hnorm⟩
    refine ⟨ha, hb, ?_⟩
    rw [← splitE_snd_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg (splitE p).2]) hnorm
  · rintro ⟨ha, hb, hsq⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    rw [← splitE_snd_norm_sq] at hsq
    nlinarith [norm_nonneg (splitE p).2]

private lemma volume_ball_fin2 (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) =
      ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hgamma : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by
    have h2 : ((2 : ℕ) / 2 + 1 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_nat_eq_factorial 1]
    norm_num
  rw [hgamma, Real.sq_sqrt Real.pi_pos.le, div_one, ← ENNReal.ofReal_pow hρ,
    ← ENNReal.ofReal_mul (sq_nonneg ρ), mul_comm]

private lemma volume_cyl (a b ρ : ℝ) (hab : a ≤ b) (hρ : 0 ≤ ρ) :
    volume (cyl a b ρ) = ENNReal.ofReal (Real.pi * (ρ ^ 2 * (b - a))) := by
  unfold cyl
  rw [splitE_measurePreserving.measure_preimage_emb splitE.measurableEmbedding,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, volume_ball_fin2 ρ hρ,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  congr 1
  ring

/- Part 4: Normalized axisymmetric constant-width-1 body and support geometry. -/

private structure AxisymBody where
  K : Set E
  hK : IsConstantWidthOne K
  hrot : ∀ g : E ≃ₗᵢ[ℝ] E, g e0 = e0 → g '' K = K

namespace AxisymBody

variable (B : AxisymBody)

private lemma volume_lt_top : volume B.K < ⊤ := by
  exact B.hK.2.1.measure_lt_top

private lemma dist_le_one {p q : E} (hp : p ∈ B.K) (hq : q ∈ B.K) : ‖p - q‖ ≤ 1 := by
  by_cases hpq : p = q
  · simp [hpq]
  · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    let v : E := ‖p - q‖⁻¹ • (p - q)
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hwidth := B.hK.2.2.2 v hv
    have hcpt := B.hK.2.1.image (continuous_const.inner continuous_id : Continuous fun z : E => inner ℝ v z)
    have hle_sup := le_csSup hcpt.bddAbove ⟨p, hp, rfl⟩
    have hge_inf := csInf_le hcpt.bddBelow ⟨q, hq, rfl⟩
    have hdiff : inner ℝ v p - inner ℝ v q = ‖p - q‖ := by
      rw [← inner_sub_right, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    linarith

private lemma mem_reflY {p : E} (hp : p ∈ B.K) : reflY p ∈ B.K := by
  rw [← B.hrot reflY reflY_e0]
  exact ⟨p, hp, rfl⟩

private lemma mem_reflZ {p : E} (hp : p ∈ B.K) : reflZ p ∈ B.K := by
  rw [← B.hrot reflZ reflZ_e0]
  exact ⟨p, hp, rfl⟩

private lemma mem_rotYZ {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {p : E} (hp : p ∈ B.K) :
    rotYZ c s hcs p ∈ B.K := by
  rw [← B.hrot (rotYZ c s hcs) (rotYZ_e0 c s hcs)]
  exact ⟨p, hp, rfl⟩

private lemma mem_disk_of_mem {a y : ℝ} (hy : 0 ≤ y) (hmem : vec3 a y 0 ∈ B.K)
    {p : E} (hp0 : p 0 = a) (hsq : (p 1) ^ 2 + (p 2) ^ 2 ≤ y ^ 2) : p ∈ B.K := by
  let ρ : ℝ := Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_le : ρ ≤ y := by nlinarith
  have hneg : vec3 a (-y) 0 ∈ B.K := by
    have h := B.mem_reflY hmem
    have heq : reflY (vec3 a y 0) = vec3 a (-y) 0 := by apply ext3 <;> simp [reflY]
    rwa [heq] at h
  have hρ_mem : vec3 a ρ 0 ∈ B.K := by
    by_cases hy0 : y = 0
    · have hρ0 : ρ = 0 := by linarith
      have heq : vec3 a ρ 0 = vec3 a y 0 := by rw [hρ0, hy0]
      rwa [heq]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      let t : ℝ := (y + ρ) / (2 * y)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      have hcomb := B.hK.2.2.1 hmem hneg ht0 ht1 (by ring)
      have heq : t • vec3 a y 0 + (1 - t) • vec3 a (-y) 0 = vec3 a ρ 0 := by
        apply ext3
        · simp [vec3]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_1]
          dsimp [t]
          field_simp [hy_pos.ne']
          ring
        · simp [vec3]
      rwa [heq] at hcomb
  by_cases hρ0 : ρ = 0
  · have h1 : p 1 = 0 := by nlinarith
    have h2 : p 2 = 0 := by nlinarith
    have heq : p = vec3 a ρ 0 := by apply ext3 <;> simp [hp0, h1, h2, hρ0]
    rwa [heq]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
    let c : ℝ := p 1 / ρ
    let s : ℝ := p 2 / ρ
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      field_simp [hρ_pos.ne']
      linarith [hρ_sq]
    have hrot := B.mem_rotYZ hcs hρ_mem
    have heq : rotYZ c s hcs (vec3 a ρ 0) = p := by
      apply ext3
      · simp [hp0]
      · simp only [rotYZ_apply, vec3_1, vec3_2, mul_zero, sub_zero]
        dsimp [c]
        field_simp [hρ_pos.ne']
      · simp only [rotYZ_apply, vec3_1, vec3_2, mul_zero, add_zero]
        dsimp [s]
        field_simp [hρ_pos.ne']
    rwa [heq] at hrot

private noncomputable def dir (θ : ℝ) : E := vec3 (Real.cos θ) (Real.sin θ) 0

private lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  have hsq : ‖dir θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum3]
    simp only [dir, vec3_0, vec3_1, vec3_2, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (dir θ)]

private lemma exists_support_pair (θ : ℝ) :
    ∃ p ∈ B.K, p 2 = 0 ∧
      (∀ z ∈ B.K, inner ℝ (dir θ) z ≤ inner ℝ (dir θ) p) ∧
      p - dir θ ∈ B.K ∧
      (∀ z ∈ B.K, inner ℝ (dir θ) (p - dir θ) ≤ inner ℝ (dir θ) z) := by
  have hcont : Continuous (fun z : E => inner ℝ (dir θ) z) :=
    continuous_const.inner continuous_id
  have hne : ((fun z : E => inner ℝ (dir θ) z) '' B.K).Nonempty := B.hK.1.image _
  have hcpt : IsCompact ((fun z : E => inner ℝ (dir θ) z) '' B.K) := B.hK.2.1.image hcont
  obtain ⟨p0, hp0, hp0_eq⟩ := hcpt.sSup_mem hne
  obtain ⟨q0, hq0, hq0_eq⟩ := hcpt.sInf_mem hne
  dsimp only at hp0_eq hq0_eq
  have hwidth := B.hK.2.2.2 (dir θ) (norm_dir θ)
  have hdiff_inner : inner ℝ (dir θ) (p0 - q0) = 1 := by
    rw [inner_sub_right, hp0_eq, hq0_eq, hwidth]
  have hdist : ‖p0 - q0‖ ≤ 1 := B.dist_le_one hp0 hq0
  have hpq : p0 - q0 = dir θ := by
    have hsq : ‖(p0 - q0) - dir θ‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_dir θ, ← real_inner_comm (p0 - q0) (dir θ), hdiff_inner]
      nlinarith [norm_nonneg (p0 - q0)]
    have h0 : ‖(p0 - q0) - dir θ‖ = 0 := by nlinarith [norm_nonneg ((p0 - q0) - dir θ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let p : E := (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • reflZ p0
  have hp_mem : p ∈ B.K := B.hK.2.2.1 hp0 (B.mem_reflZ hp0) (by norm_num) (by norm_num) (by norm_num)
  have hp2 : p 2 = 0 := by
    simp [p]
  have hp_inner : inner ℝ (dir θ) p = sSup ((fun z : E => inner ℝ (dir θ) z) '' B.K) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have href : inner ℝ (dir θ) (reflZ p0) = inner ℝ (dir θ) p0 := by
      rw [inner_eq_sum3, inner_eq_sum3]
      simp [dir]
    rw [href, hp0_eq]
    ring
  have hp_max : ∀ z ∈ B.K, inner ℝ (dir θ) z ≤ inner ℝ (dir θ) p := by
    intro z hz
    rw [hp_inner]
    exact le_csSup hcpt.bddAbove ⟨z, hz, rfl⟩
  have hq_mem : p - dir θ ∈ B.K := by
    have hq_eq : q0 = p0 - dir θ := by rw [← hpq]; abel
    have hq_mem' : (1 / 2 : ℝ) • q0 + (1 / 2 : ℝ) • reflZ q0 ∈ B.K :=
      B.hK.2.2.1 hq0 (B.mem_reflZ hq0) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • q0 + (1 / 2 : ℝ) • reflZ q0 = p - dir θ := by
      rw [hq_eq]
      apply ext3 <;> simp [p, reflZ, dir] <;> ring
    rwa [hcomb] at hq_mem'
  have hq_min : ∀ z ∈ B.K, inner ℝ (dir θ) (p - dir θ) ≤ inner ℝ (dir θ) z := by
    intro z hz
    have hval : inner ℝ (dir θ) (p - dir θ) = sInf ((fun z : E => inner ℝ (dir θ) z) '' B.K) := by
      rw [inner_sub_right, hp_inner, real_inner_self_eq_norm_sq, norm_dir θ]
      linarith
    rw [hval]
    exact csInf_le hcpt.bddBelow ⟨z, hz, rfl⟩
  exact ⟨p, hp_mem, hp2, hp_max, hq_mem, hq_min⟩

private noncomputable def ptR (θ : ℝ) : E :=
  if θ = 0 then
    let p := Classical.choose (B.exists_support_pair 0)
    (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • reflY p
  else
    Classical.choose (B.exists_support_pair θ)

private lemma ptR_spec (θ : ℝ) :
    B.ptR θ ∈ B.K ∧ (B.ptR θ) 2 = 0 ∧
      (∀ z ∈ B.K, inner ℝ (dir θ) z ≤ inner ℝ (dir θ) (B.ptR θ)) ∧
      B.ptR θ - dir θ ∈ B.K ∧
      (∀ z ∈ B.K, inner ℝ (dir θ) (B.ptR θ - dir θ) ≤ inner ℝ (dir θ) z) := by
  unfold ptR
  by_cases h0 : θ = 0
  · subst h0
    simp only [↓reduceIte]
    have hs := Classical.choose_spec (B.exists_support_pair 0)
    set p := Classical.choose (B.exists_support_pair 0)
    rcases hs with ⟨hp_mem, hp2, hp_max, hq_mem, hq_min⟩
    have hpm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • reflY p ∈ B.K :=
      B.hK.2.2.1 hp_mem (B.mem_reflY hp_mem) (by norm_num) (by norm_num) (by norm_num)
    have hpm2 : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • reflY p) 2 = 0 := by
      simp [hp2]
    have hinner : inner ℝ (dir 0) ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • reflY p) =
        inner ℝ (dir 0) p := by
      rw [inner_eq_sum3, inner_eq_sum3]
      simp [dir]
      ring
    have hqm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • reflY p - dir 0 ∈ B.K := by
      have hcomb : (1 / 2 : ℝ) • (p - dir 0) + (1 / 2 : ℝ) • reflY (p - dir 0) ∈ B.K :=
        B.hK.2.2.1 hq_mem (B.mem_reflY hq_mem) (by norm_num) (by norm_num) (by norm_num)
      have heq : (1 / 2 : ℝ) • (p - dir 0) + (1 / 2 : ℝ) • reflY (p - dir 0) =
          (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • reflY p - dir 0 := by
        apply ext3 <;> (simp [dir]; try ring)
      rwa [heq] at hcomb
    refine ⟨hpm, hpm2, fun z hz => by rw [hinner]; exact hp_max z hz, hqm, fun z hz => ?_⟩
    rw [inner_sub_right, hinner, ← inner_sub_right]
    exact hq_min z hz
  · simp only [h0, ↓reduceIte]
    exact Classical.choose_spec (B.exists_support_pair θ)

private noncomputable def ptL (θ : ℝ) : E := reflY (B.ptR θ - dir θ)

private lemma ptL_spec (θ : ℝ) :
    B.ptL θ ∈ B.K ∧ (B.ptL θ) 2 = 0 ∧
      (∀ z ∈ B.K, inner ℝ (dir (Real.pi - θ)) z ≤ inner ℝ (dir (Real.pi - θ)) (B.ptL θ)) := by
  have hs := B.ptR_spec θ
  rcases hs with ⟨_, hp2, _, hq_mem, hq_min⟩
  refine ⟨B.mem_reflY hq_mem, ?_, ?_⟩
  · simp [ptL, dir, hp2]
  · intro z hz
    have h1 : inner ℝ (dir (Real.pi - θ)) z = -inner ℝ (dir θ) (reflY z) := by
      rw [inner_eq_sum3, inner_eq_sum3]
      simp only [dir, reflY_apply, Real.cos_pi_sub, Real.sin_pi_sub, vec3_0, vec3_1, vec3_2]
      ring
    have h2 : inner ℝ (dir (Real.pi - θ)) (B.ptL θ) = -inner ℝ (dir θ) (B.ptR θ - dir θ) := by
      rw [inner_eq_sum3, inner_eq_sum3]
      simp only [dir, ptL, reflY_apply, Real.cos_pi_sub, Real.sin_pi_sub, vec3_0, vec3_1, vec3_2]
      ring
    rw [h1, h2]
    exact neg_le_neg (hq_min (reflY z) (B.mem_reflY hz))

private noncomputable def xR (θ : ℝ) : ℝ := (B.ptR θ) 0
private noncomputable def rR (θ : ℝ) : ℝ := (B.ptR θ) 1
private noncomputable def xL (θ : ℝ) : ℝ := (B.ptL θ) 0
private noncomputable def rL (θ : ℝ) : ℝ := (B.ptL θ) 1

private lemma xR_sub_xL (θ : ℝ) : B.xR θ - B.xL θ = Real.cos θ := by
  simp [xR, xL, ptL, reflY, dir]

private lemma rR_add_rL (θ : ℝ) : B.rR θ + B.rL θ = Real.sin θ := by
  simp [rR, rL, ptL, reflY, dir]

private lemma rR_zero : B.rR 0 = 0 := by
  simp [rR, ptR, reflY]

private lemma rL_zero : B.rL 0 = 0 := by
  have h := B.rR_add_rL 0
  rw [B.rR_zero, Real.sin_zero, zero_add] at h
  exact h

private lemma rR_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) : 0 ≤ B.rR θ := by
  by_cases ht : θ = 0
  · subst ht; rw [B.rR_zero]
  · have hpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm ht)) (by linarith [Real.pi_pos])
    have hs := B.ptR_spec θ
    have hle := hs.2.2.1 (reflY (B.ptR θ)) (B.mem_reflY hs.1)
    rw [inner_eq_sum3, inner_eq_sum3] at hle
    simp only [dir, reflY_apply, vec3_0, vec3_1, vec3_2, zero_mul, add_zero] at hle
    change Real.cos θ * B.xR θ + Real.sin θ * (-B.rR θ) ≤
      Real.cos θ * B.xR θ + Real.sin θ * B.rR θ at hle
    nlinarith

private lemma rL_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) : 0 ≤ B.rL θ := by
  by_cases ht : θ = 0
  · subst ht; rw [B.rL_zero]
  · have hpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm ht)) (by linarith [Real.pi_pos])
    have hs := B.ptL_spec θ
    have hle := hs.2.2 (reflY (B.ptL θ)) (B.mem_reflY hs.1)
    rw [inner_eq_sum3, inner_eq_sum3] at hle
    simp only [dir, reflY_apply, Real.cos_pi_sub, Real.sin_pi_sub, vec3_0, vec3_1, vec3_2,
      zero_mul, add_zero] at hle
    change -Real.cos θ * B.xL θ + Real.sin θ * (-B.rL θ) ≤
      -Real.cos θ * B.xL θ + Real.sin θ * B.rL θ at hle
    nlinarith

private lemma rR_le_half (θ : ℝ) : B.rR θ ≤ 1 / 2 := by
  have hs := B.ptR_spec θ
  have hd := B.dist_le_one hs.1 (B.mem_reflY hs.1)
  have hsq : ‖B.ptR θ - reflY (B.ptR θ)‖ ^ 2 = (2 * B.rR θ) ^ 2 := by
    rw [norm_sq_eq_sum3]
    simp only [PiLp.sub_apply, reflY_apply, vec3_0, vec3_1, vec3_2, sub_self, sub_neg_eq_add]
    change 0 ^ 2 + (B.rR θ + B.rR θ) ^ 2 + 0 ^ 2 = (2 * B.rR θ) ^ 2
    ring
  nlinarith [norm_nonneg (B.ptR θ - reflY (B.ptR θ))]

private lemma rL_le_half (θ : ℝ) : B.rL θ ≤ 1 / 2 := by
  have hs := B.ptL_spec θ
  have hd := B.dist_le_one hs.1 (B.mem_reflY hs.1)
  have hsq : ‖B.ptL θ - reflY (B.ptL θ)‖ ^ 2 = (2 * B.rL θ) ^ 2 := by
    rw [norm_sq_eq_sum3]
    simp only [PiLp.sub_apply, reflY_apply, vec3_0, vec3_1, vec3_2, sub_self, sub_neg_eq_add]
    change 0 ^ 2 + (B.rL θ + B.rL θ) ^ 2 + 0 ^ 2 = (2 * B.rL θ) ^ 2
    ring
  nlinarith [norm_nonneg (B.ptL θ - reflY (B.ptL θ))]

private lemma step_R {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 < θ2) (h2 : θ2 < Real.pi / 2) :
    0 ≤ B.xR θ1 - B.xR θ2 ∧ 0 ≤ B.rR θ2 - B.rR θ1 ∧
      (B.rR θ2 - B.rR θ1) * Real.tan θ1 ≤ B.xR θ1 - B.xR θ2 ∧
      B.xR θ1 - B.xR θ2 ≤ (B.rR θ2 - B.rR θ1) * Real.tan θ2 := by
  have hs1 := B.ptR_spec θ1
  have hs2 := B.ptR_spec θ2
  have hle1 := hs1.2.2.1 (B.ptR θ2) hs2.1
  have hle2 := hs2.2.2.1 (B.ptR θ1) hs1.1
  rw [inner_eq_sum3, inner_eq_sum3] at hle1 hle2
  simp only [dir, vec3_0, vec3_1, vec3_2, zero_mul, add_zero] at hle1 hle2
  have hc1 : 0 < Real.cos θ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos θ2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hs_1 : 0 ≤ Real.sin θ1 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs_2 : 0 < Real.sin θ2 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_diff : 0 < Real.sin (θ2 - θ1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hdet : Real.sin θ2 * Real.cos θ1 - Real.cos θ2 * Real.sin θ1 = Real.sin (θ2 - θ1) := by
    rw [Real.sin_sub]
  set dx := B.xR θ1 - B.xR θ2
  set dr := B.rR θ2 - B.rR θ1
  have hi1 : dr * Real.sin θ1 ≤ dx * Real.cos θ1 := by
    change Real.cos θ1 * B.xR θ2 + Real.sin θ1 * B.rR θ2 ≤
      Real.cos θ1 * B.xR θ1 + Real.sin θ1 * B.rR θ1 at hle1
    linarith
  have hi2 : dx * Real.cos θ2 ≤ dr * Real.sin θ2 := by
    change Real.cos θ2 * B.xR θ1 + Real.sin θ2 * B.rR θ1 ≤
      Real.cos θ2 * B.xR θ2 + Real.sin θ2 * B.rR θ2 at hle2
    linarith
  have hdx : 0 ≤ dx := by
    have hmul : 0 ≤ dx * Real.sin (θ2 - θ1) := by
      rw [← hdet]
      nlinarith
    exact nonneg_of_mul_nonneg_left hmul hsin_diff
  have hdr : 0 ≤ dr := by
    have hmul : 0 ≤ dr * Real.sin (θ2 - θ1) := by
      rw [← hdet]
      nlinarith
    exact nonneg_of_mul_nonneg_left hmul hsin_diff
  have htan1 : dr * Real.tan θ1 ≤ dx := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_le_iff₀ hc1]
    exact hi1
  have htan2 : dx ≤ dr * Real.tan θ2 := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hc2]
    exact hi2
  exact ⟨hdx, hdr, htan1, htan2⟩

private lemma step_L {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 < θ2) (h2 : θ2 < Real.pi / 2) :
    0 ≤ B.xL θ2 - B.xL θ1 ∧ 0 ≤ B.rL θ2 - B.rL θ1 ∧
      (B.rL θ2 - B.rL θ1) * Real.tan θ1 ≤ B.xL θ2 - B.xL θ1 ∧
      B.xL θ2 - B.xL θ1 ≤ (B.rL θ2 - B.rL θ1) * Real.tan θ2 := by
  have hs1 := B.ptL_spec θ1
  have hs2 := B.ptL_spec θ2
  have hle1 := hs1.2.2 (B.ptL θ2) hs2.1
  have hle2 := hs2.2.2 (B.ptL θ1) hs1.1
  rw [inner_eq_sum3, inner_eq_sum3] at hle1 hle2
  simp only [dir, Real.cos_pi_sub, Real.sin_pi_sub, vec3_0, vec3_1, vec3_2,
    zero_mul, add_zero] at hle1 hle2
  have hc1 : 0 < Real.cos θ1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos θ2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hs_1 : 0 ≤ Real.sin θ1 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs_2 : 0 < Real.sin θ2 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_diff : 0 < Real.sin (θ2 - θ1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hdet : Real.sin θ2 * Real.cos θ1 - Real.cos θ2 * Real.sin θ1 = Real.sin (θ2 - θ1) := by
    rw [Real.sin_sub]
  set dx := B.xL θ2 - B.xL θ1
  set dr := B.rL θ2 - B.rL θ1
  have hi1 : dr * Real.sin θ1 ≤ dx * Real.cos θ1 := by
    change -Real.cos θ1 * B.xL θ2 + Real.sin θ1 * B.rL θ2 ≤
      -Real.cos θ1 * B.xL θ1 + Real.sin θ1 * B.rL θ1 at hle1
    linarith
  have hi2 : dx * Real.cos θ2 ≤ dr * Real.sin θ2 := by
    change -Real.cos θ2 * B.xL θ1 + Real.sin θ2 * B.rL θ1 ≤
      -Real.cos θ2 * B.xL θ2 + Real.sin θ2 * B.rL θ2 at hle2
    linarith
  have hdx : 0 ≤ dx := by
    have hmul : 0 ≤ dx * Real.sin (θ2 - θ1) := by
      rw [← hdet]
      nlinarith
    exact nonneg_of_mul_nonneg_left hmul hsin_diff
  have hdr : 0 ≤ dr := by
    have hmul : 0 ≤ dr * Real.sin (θ2 - θ1) := by
      rw [← hdet]
      nlinarith
    exact nonneg_of_mul_nonneg_left hmul hsin_diff
  have htan1 : dr * Real.tan θ1 ≤ dx := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_le_iff₀ hc1]
    exact hi1
  have htan2 : dx ≤ dr * Real.tan θ2 := by
    rw [Real.tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hc2]
    exact hi2
  exact ⟨hdx, hdr, htan1, htan2⟩

private lemma cylR_subset {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 < θ2) (h2 : θ2 < Real.pi / 2) :
    cyl (B.xR θ2) (B.xR θ1) (B.rR θ1) ⊆ B.K := by
  have hr1 : 0 ≤ B.rR θ1 := B.rR_nonneg h0 (by linarith)
  have hstep := B.step_R h0 h12 h2
  intro p hp
  rw [mem_cyl_iff _ _ _ hr1] at hp
  rcases hp with ⟨hx1, hx2, hsq⟩
  have hlen : 0 < B.xR θ1 - B.xR θ2 := by linarith
  let t : ℝ := (p 0 - B.xR θ2) / (B.xR θ1 - B.xR θ2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hlen.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hlen).mpr (by linarith)
    linarith
  have hs1 := B.ptR_spec θ1
  have hs2 := B.ptR_spec θ2
  let ystar : ℝ := t * B.rR θ1 + (1 - t) * B.rR θ2
  have hystar_ge : B.rR θ1 ≤ ystar := by
    dsimp [ystar]
    nlinarith [hstep.2.1]
  have hcomb : t • B.ptR θ1 + (1 - t) • B.ptR θ2 ∈ B.K :=
    B.hK.2.2.1 hs1.1 hs2.1 ht0 ht1 (by ring)
  have heq : t • B.ptR θ1 + (1 - t) • B.ptR θ2 = vec3 (p 0) ystar 0 := by
    apply ext3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_0]
      change t * B.xR θ1 + (1 - t) * B.xR θ2 = p 0
      dsimp [t]
      field_simp [hlen.ne']
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_1]
      rfl
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_2, hs1.2.1, hs2.2.1,
        mul_zero, add_zero]
  rw [heq] at hcomb
  exact B.mem_disk_of_mem (le_trans hr1 hystar_ge) hcomb rfl (by nlinarith)

private lemma cylL_subset {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 < θ2) (h2 : θ2 < Real.pi / 2) :
    cyl (B.xL θ1) (B.xL θ2) (B.rL θ1) ⊆ B.K := by
  have hr1 : 0 ≤ B.rL θ1 := B.rL_nonneg h0 (by linarith)
  have hstep := B.step_L h0 h12 h2
  intro p hp
  rw [mem_cyl_iff _ _ _ hr1] at hp
  rcases hp with ⟨hx1, hx2, hsq⟩
  have hlen : 0 < B.xL θ2 - B.xL θ1 := by linarith
  let t : ℝ := (p 0 - B.xL θ1) / (B.xL θ2 - B.xL θ1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hlen.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hlen).mpr (by linarith)
    linarith
  have hs1 := B.ptL_spec θ1
  have hs2 := B.ptL_spec θ2
  let ystar : ℝ := t * B.rL θ2 + (1 - t) * B.rL θ1
  have hystar_ge : B.rL θ1 ≤ ystar := by
    dsimp [ystar]
    nlinarith [hstep.2.1]
  have hcomb : t • B.ptL θ2 + (1 - t) • B.ptL θ1 ∈ B.K :=
    B.hK.2.2.1 hs2.1 hs1.1 ht0 ht1 (by ring)
  have heq : t • B.ptL θ2 + (1 - t) • B.ptL θ1 = vec3 (p 0) ystar 0 := by
    apply ext3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_0]
      change t * B.xL θ2 + (1 - t) * B.xL θ1 = p 0
      dsimp [t]
      field_simp [hlen.ne']
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_1]
      rfl
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3_2, hs1.2.1, hs2.2.1,
        mul_zero, add_zero]
  rw [heq] at hcomb
  exact B.mem_disk_of_mem (le_trans hr1 hystar_ge) hcomb rfl (by nlinarith)

private lemma xR_antitone {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 ≤ θ2) (h2 : θ2 < Real.pi / 2) :
    B.xR θ2 ≤ B.xR θ1 := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · linarith [(B.step_R h0 hlt h2).1]

private lemma xL_monotone {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 ≤ θ2) (h2 : θ2 < Real.pi / 2) :
    B.xL θ1 ≤ B.xL θ2 := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · linarith [(B.step_L h0 hlt h2).1]

private lemma sum_cyl_le_vol {N : ℕ} {h : ℝ} (hh : 0 < h)
    (hb : (N : ℝ) * h < Real.pi / 2) :
    ∑ k ∈ Finset.range N,
      (B.rR (k * h) ^ 2 * (B.xR (k * h) - B.xR ((k + 1) * h)) +
       B.rL (k * h) ^ 2 * (B.xL ((k + 1) * h) - B.xL (k * h))) ≤
      (volume B.K).toReal / Real.pi := by
  let θ : ℕ → ℝ := fun k => (k : ℝ) * h
  have hθ_lt : ∀ k ≤ N, θ k < Real.pi / 2 := by
    intro k hk
    have : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
    linarith
  have hθ_nn : ∀ k, 0 ≤ θ k := fun k => mul_nonneg (Nat.cast_nonneg k) hh.le
  have hθ_succ : ∀ k, θ k < θ (k + 1) := by
    intro k
    dsimp [θ]
    push_cast
    linarith
  let SR : ℕ → Set E := fun k => cyl (B.xR (θ (k + 1))) (B.xR (θ k)) (B.rR (θ k))
  let SL : ℕ → Set E := fun k => cyl (B.xL (θ k)) (B.xL (θ (k + 1))) (B.rL (θ k))
  have hSR_sub : ∀ k ∈ Finset.range N, SR k ⊆ B.K := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact B.cylR_subset (hθ_nn k) (hθ_succ k) (hθ_lt (k + 1) hk')
  have hSL_sub : ∀ k ∈ Finset.range N, SL k ⊆ B.K := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact B.cylL_subset (hθ_nn k) (hθ_succ k) (hθ_lt (k + 1) hk')
  have hSR_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) SR := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hri := B.rR_nonneg (hθ_nn i) (le_of_lt (hθ_lt i (le_of_lt hi')))
    have hrj := B.rR_nonneg (hθ_nn j) (le_of_lt (hθ_lt j (le_of_lt hj')))
    rw [mem_cyl_iff _ _ _ hri] at hpi
    rw [mem_cyl_iff _ _ _ hrj] at hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : θ (i + 1) ≤ θ j := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hh.le
      have hx := B.xR_antitone (hθ_nn (i + 1)) hle (hθ_lt j (le_of_lt hj'))
      linarith [hpi.1, hpj.2.1]
    · have hle : θ (j + 1) ≤ θ i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hh.le
      have hx := B.xR_antitone (hθ_nn (j + 1)) hle (hθ_lt i (le_of_lt hi'))
      linarith [hpj.1, hpi.2.1]
  have hSL_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) SL := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hri := B.rL_nonneg (hθ_nn i) (le_of_lt (hθ_lt i (le_of_lt hi')))
    have hrj := B.rL_nonneg (hθ_nn j) (le_of_lt (hθ_lt j (le_of_lt hj')))
    rw [mem_cyl_iff _ _ _ hri] at hpi
    rw [mem_cyl_iff _ _ _ hrj] at hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : θ (i + 1) ≤ θ j := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hh.le
      have hx := B.xL_monotone (hθ_nn (i + 1)) hle (hθ_lt j (le_of_lt hj'))
      linarith [hpi.2.1, hpj.1]
    · have hle : θ (j + 1) ≤ θ i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hh.le
      have hx := B.xL_monotone (hθ_nn (j + 1)) hle (hθ_lt i (le_of_lt hi'))
      linarith [hpj.2.1, hpi.1]
  have hRL_disj : Disjoint (⋃ k ∈ Finset.range N, SR k) (⋃ k ∈ Finset.range N, SL k) := by
    rw [Set.disjoint_left]
    intro p hpR hpL
    simp only [Set.mem_iUnion] at hpR hpL
    rcases hpR with ⟨i, hi, hpi⟩
    rcases hpL with ⟨j, hj, hpj⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hri := B.rR_nonneg (hθ_nn i) (le_of_lt (hθ_lt i (le_of_lt hi')))
    have hrj := B.rL_nonneg (hθ_nn j) (le_of_lt (hθ_lt j (le_of_lt hj')))
    rw [mem_cyl_iff _ _ _ hri] at hpi
    rw [mem_cyl_iff _ _ _ hrj] at hpj
    have hRle : B.xR (θ N) ≤ B.xR (θ (i + 1)) :=
      B.xR_antitone (hθ_nn (i + 1))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') hh.le) (hθ_lt N le_rfl)
    have hLle : B.xL (θ (j + 1)) ≤ B.xL (θ N) :=
      B.xL_monotone (hθ_nn (j + 1))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') hh.le) (hθ_lt N le_rfl)
    have hcos : 0 ≤ Real.cos (θ N) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_nn N, Real.pi_pos], le_of_lt (hθ_lt N le_rfl)⟩
    have hgap : B.xL (θ N) ≤ B.xR (θ N) := by linarith [B.xR_sub_xL (θ N)]
    linarith [hpi.1, hpj.2.1]
  have hmeasR : MeasurableSet (⋃ k ∈ Finset.range N, SR k) :=
    Finset.measurableSet_biUnion _ (fun k _ => measurableSet_cyl _ _ _)
  have hmeasL : MeasurableSet (⋃ k ∈ Finset.range N, SL k) :=
    Finset.measurableSet_biUnion _ (fun k _ => measurableSet_cyl _ _ _)
  have hunion_sub : (⋃ k ∈ Finset.range N, SR k) ∪ (⋃ k ∈ Finset.range N, SL k) ⊆ B.K := by
    refine Set.union_subset ?_ ?_
    · exact Set.iUnion₂_subset hSR_sub
    · exact Set.iUnion₂_subset hSL_sub
  have hvol_le :
      (∑ k ∈ Finset.range N, volume (SR k)) + (∑ k ∈ Finset.range N, volume (SL k)) ≤
        volume B.K := by
    rw [← measure_biUnion_finset hSR_disj (fun k _ => measurableSet_cyl _ _ _),
        ← measure_biUnion_finset hSL_disj (fun k _ => measurableSet_cyl _ _ _),
        ← measure_union hRL_disj hmeasL]
    exact measure_mono hunion_sub
  have htermR : ∀ k ∈ Finset.range N,
      volume (SR k) = ENNReal.ofReal (Real.pi * (B.rR (θ k) ^ 2 * (B.xR (θ k) - B.xR (θ (k + 1))))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hst := B.step_R (hθ_nn k) (hθ_succ k) (hθ_lt (k + 1) hk')
    exact volume_cyl _ _ _ (by linarith [hst.1]) (B.rR_nonneg (hθ_nn k) (le_of_lt (hθ_lt k (le_of_lt hk'))))
  have htermL : ∀ k ∈ Finset.range N,
      volume (SL k) = ENNReal.ofReal (Real.pi * (B.rL (θ k) ^ 2 * (B.xL (θ (k + 1)) - B.xL (θ k)))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hst := B.step_L (hθ_nn k) (hθ_succ k) (hθ_lt (k + 1) hk')
    exact volume_cyl _ _ _ (by linarith [hst.1]) (B.rL_nonneg (hθ_nn k) (le_of_lt (hθ_lt k (le_of_lt hk'))))
  have hnn_sum : ∀ k ∈ Finset.range N,
      0 ≤ Real.pi * (B.rR (θ k) ^ 2 * (B.xR (θ k) - B.xR (θ (k + 1)))) ∧
      0 ≤ Real.pi * (B.rL (θ k) ^ 2 * (B.xL (θ (k + 1)) - B.xL (θ k))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hstR := B.step_R (hθ_nn k) (hθ_succ k) (hθ_lt (k + 1) hk')
    have hstL := B.step_L (hθ_nn k) (hθ_succ k) (hθ_lt (k + 1) hk')
    exact ⟨mul_nonneg Real.pi_pos.le (mul_nonneg (sq_nonneg _) hstR.1),
           mul_nonneg Real.pi_pos.le (mul_nonneg (sq_nonneg _) hstL.1)⟩
  rw [Finset.sum_congr rfl htermR, Finset.sum_congr rfl htermL,
      ← ENNReal.ofReal_sum_of_nonneg (fun k hk => (hnn_sum k hk).1),
      ← ENNReal.ofReal_sum_of_nonneg (fun k hk => (hnn_sum k hk).2),
      ← ENNReal.ofReal_add
        (Finset.sum_nonneg (fun k hk => (hnn_sum k hk).1))
        (Finset.sum_nonneg (fun k hk => (hnn_sum k hk).2))] at hvol_le
  have hreal_le :
      (∑ k ∈ Finset.range N, Real.pi * (B.rR (θ k) ^ 2 * (B.xR (θ k) - B.xR (θ (k + 1))))) +
      (∑ k ∈ Finset.range N, Real.pi * (B.rL (θ k) ^ 2 * (B.xL (θ (k + 1)) - B.xL (θ k)))) ≤
      (volume B.K).toReal := by
    have h := ENNReal.toReal_mono B.volume_lt_top.ne hvol_le
    rwa [ENNReal.toReal_ofReal (add_nonneg
      (Finset.sum_nonneg (fun k hk => (hnn_sum k hk).1))
      (Finset.sum_nonneg (fun k hk => (hnn_sum k hk).2)))] at h
  rw [← Finset.sum_add_distrib] at hreal_le
  have hfac :
      ∑ k ∈ Finset.range N,
        (Real.pi * (B.rR (θ k) ^ 2 * (B.xR (θ k) - B.xR (θ (k + 1)))) +
         Real.pi * (B.rL (θ k) ^ 2 * (B.xL (θ (k + 1)) - B.xL (θ k)))) =
      Real.pi * ∑ k ∈ Finset.range N,
        (B.rR (k * h) ^ 2 * (B.xR (k * h) - B.xR ((k + 1) * h)) +
         B.rL (k * h) ^ 2 * (B.xL ((k + 1) * h) - B.xL (k * h))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [θ, Nat.cast_add, Nat.cast_one]
    ring
  rw [hfac] at hreal_le
  exact (le_div_iff₀' Real.pi_pos).mpr hreal_le

end AxisymBody

/- Part 5: Elementary calculus and telescoping inequalities on `[0, b]`. -/

private noncomputable def Gfn (t : ℝ) : ℝ := Real.cos t - Real.cos t ^ 3 / 3
private noncomputable def H1fn (t : ℝ) : ℝ := 1 / Real.cos t + Real.cos t
private noncomputable def H2fn (t : ℝ) : ℝ :=
  Real.cos t + 2 * t + 2 * (1 - Real.sin t) / Real.cos t

private lemma sin_sub_sin_le {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ Real.pi / 2) :
    0 ≤ Real.sin t2 - Real.sin t1 ∧ Real.sin t2 - Real.sin t1 ≤ t2 - t1 := by
  have hmono : Real.sin t1 ≤ Real.sin t2 :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h12
  refine ⟨by linarith, ?_⟩
  have hlip := Real.abs_sin_sub_sin_le t2 t1
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.sin t2 - Real.sin t1),
      abs_of_nonneg (by linarith : 0 ≤ t2 - t1)] at hlip
  exact hlip

private lemma cos_sub_cos_nonneg {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ Real.pi / 2) :
    0 ≤ Real.cos t1 - Real.cos t2 := by
  have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h12
  linarith

private lemma tan_sub_tan_le {t1 t2 b : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2b : t2 ≤ b)
    (hb : b < Real.pi / 2) :
    0 ≤ Real.tan t2 - Real.tan t1 ∧
      Real.tan t2 - Real.tan t1 ≤ (t2 - t1) / Real.cos b ^ 2 := by
  have hc1 : 0 < Real.cos t1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos t2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb⟩
  have hdiff : Real.tan t2 - Real.tan t1 = Real.sin (t2 - t1) / (Real.cos t2 * Real.cos t1) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hc1.ne', hc2.ne']
  have hsin_nn : 0 ≤ Real.sin (t2 - t1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (t2 - t1) ≤ t2 - t1 := Real.sin_le (by linarith)
  have hc1_ge : Real.cos b ≤ Real.cos t1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) (by linarith)
  have hc2_ge : Real.cos b ≤ Real.cos t2 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) h2b
  rw [hdiff]
  refine ⟨div_nonneg hsin_nn (mul_pos hc2 hc1).le, ?_⟩
  calc Real.sin (t2 - t1) / (Real.cos t2 * Real.cos t1)
      ≤ (t2 - t1) / (Real.cos t2 * Real.cos t1) :=
        div_le_div_of_nonneg_right hsin_le (mul_pos hc2 hc1).le
    _ ≤ (t2 - t1) / (Real.cos b ^ 2) := by
        apply div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hcb)
        rw [sq]
        exact mul_le_mul hc2_ge hc1_ge hcb.le hc2.le

private lemma cos_second_diff_nonpos (θ h : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    Real.cos (θ - h) - 2 * Real.cos θ + Real.cos (θ + h) ≤ 0 := by
  have hadd : Real.cos (θ - h) + Real.cos (θ + h) = 2 * Real.cos θ * Real.cos h := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hcθ : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hch : Real.cos h ≤ 1 := Real.cos_le_one h
  nlinarith

private lemma G_step {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ Real.pi / 2) :
    (Gfn t1 - Gfn t2) - 2 * (t2 - t1) * (Real.cos t1 - Real.cos t2) ≤
      Real.sin t1 ^ 2 * (Real.cos t1 - Real.cos t2) := by
  have hc_diff : 0 ≤ Real.cos t1 - Real.cos t2 := cos_sub_cos_nonneg h0 h12 h2
  have hc1 : 0 ≤ Real.cos t1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 ≤ Real.cos t2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩
  have hG : Gfn t1 - Gfn t2 =
      (Real.cos t1 - Real.cos t2) * (1 - (Real.cos t1 ^ 2 + Real.cos t1 * Real.cos t2 + Real.cos t2 ^ 2) / 3) := by
    unfold Gfn
    ring
  have hsq : Real.cos t2 ^ 2 ≤ (Real.cos t1 ^ 2 + Real.cos t1 * Real.cos t2 + Real.cos t2 ^ 2) / 3 := by
    nlinarith
  have hG_le : Gfn t1 - Gfn t2 ≤ Real.sin t2 ^ 2 * (Real.cos t1 - Real.cos t2) := by
    rw [hG]
    have hs2 : Real.sin t2 ^ 2 = 1 - Real.cos t2 ^ 2 := by linarith [Real.sin_sq_add_cos_sq t2]
    rw [hs2]
    nlinarith
  have hsin_diff : Real.sin t2 - Real.sin t1 ≤ t2 - t1 := (sin_sub_sin_le h0 h12 h2).2
  have hsin_sum : Real.sin t2 + Real.sin t1 ≤ 2 := by
    linarith [Real.sin_le_one t1, Real.sin_le_one t2]
  have hsin_nn : 0 ≤ Real.sin t2 - Real.sin t1 := (sin_sub_sin_le h0 h12 h2).1
  have hsin_sq_diff : Real.sin t2 ^ 2 - Real.sin t1 ^ 2 ≤ 2 * (t2 - t1) := by
    have : Real.sin t2 ^ 2 - Real.sin t1 ^ 2 = (Real.sin t2 - Real.sin t1) * (Real.sin t2 + Real.sin t1) := by
      ring
    rw [this]
    nlinarith
  nlinarith

private lemma H1_step {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 < Real.pi / 2) :
    Real.sin t2 ^ 2 * (1 / Real.cos t2 - 1 / Real.cos t1) ≤
      (H1fn t2 - H1fn t1) + 2 * (t2 - t1) * (1 / Real.cos t2 - 1 / Real.cos t1) := by
  have hc1 : 0 < Real.cos t1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos t2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hc_le : Real.cos t2 ≤ Real.cos t1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h12
  have hinv_diff : 0 ≤ 1 / Real.cos t2 - 1 / Real.cos t1 := by
    have : 1 / Real.cos t1 ≤ 1 / Real.cos t2 := one_div_le_one_div_of_le hc2 hc_le
    linarith
  have hH1 : H1fn t2 - H1fn t1 =
      (1 / Real.cos t2 - 1 / Real.cos t1) * (1 - Real.cos t1 * Real.cos t2) := by
    unfold H1fn
    field_simp [hc1.ne', hc2.ne']
    ring
  have hprod : Real.cos t1 * Real.cos t2 ≤ Real.cos t1 ^ 2 := by nlinarith
  have hsin1 : Real.sin t1 ^ 2 = 1 - Real.cos t1 ^ 2 := by linarith [Real.sin_sq_add_cos_sq t1]
  have hH1_ge : Real.sin t1 ^ 2 * (1 / Real.cos t2 - 1 / Real.cos t1) ≤ H1fn t2 - H1fn t1 := by
    rw [hH1, hsin1]
    nlinarith
  have hsin_diff : Real.sin t2 - Real.sin t1 ≤ t2 - t1 := (sin_sub_sin_le h0 h12 h2.le).2
  have hsin_nn : 0 ≤ Real.sin t2 - Real.sin t1 := (sin_sub_sin_le h0 h12 h2.le).1
  have hsin_sum : Real.sin t2 + Real.sin t1 ≤ 2 := by
    linarith [Real.sin_le_one t1, Real.sin_le_one t2]
  have hsin_sq_diff : Real.sin t2 ^ 2 - Real.sin t1 ^ 2 ≤ 2 * (t2 - t1) := by
    have : Real.sin t2 ^ 2 - Real.sin t1 ^ 2 = (Real.sin t2 - Real.sin t1) * (Real.sin t2 + Real.sin t1) := by
      ring
    rw [this]
    nlinarith
  nlinarith

private lemma hasDerivAt_H2fn {t : ℝ} (hc : Real.cos t ≠ 0) :
    HasDerivAt H2fn ((1 - Real.sin t) ^ 2 * (Real.sin t / Real.cos t ^ 2)) t := by
  have h1 : HasDerivAt (fun x => Real.cos x) (-Real.sin t) t := Real.hasDerivAt_cos t
  have h2 : HasDerivAt (fun x => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h3_num : HasDerivAt (fun x => 2 * (1 - Real.sin x)) (2 * (-Real.cos t)) t :=
    ((Real.hasDerivAt_sin t).const_sub (1 : ℝ)).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun x => 2 * (1 - Real.sin x) / Real.cos x)
      ((2 * (-Real.cos t) * Real.cos t - 2 * (1 - Real.sin t) * (-Real.sin t)) / Real.cos t ^ 2) t :=
    h3_num.div (Real.hasDerivAt_cos t) hc
  have hsum : HasDerivAt H2fn
      ((-Real.sin t + 2) +
        (2 * (-Real.cos t) * Real.cos t - 2 * (1 - Real.sin t) * (-Real.sin t)) / Real.cos t ^ 2) t :=
    (h1.add h2).add h3
  have hval :
      (-Real.sin t + 2) +
        (2 * (-Real.cos t) * Real.cos t - 2 * (1 - Real.sin t) * (-Real.sin t)) / Real.cos t ^ 2 =
      (1 - Real.sin t) ^ 2 * (Real.sin t / Real.cos t ^ 2) := by
    have hpyth : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    field_simp [hc]
    linear_combination -Real.sin t * hpyth
  rwa [hval] at hsum

private lemma H2_step {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 < Real.pi / 2) :
    (1 - Real.sin t2) ^ 2 * (1 / Real.cos t2 - 1 / Real.cos t1) ≤ H2fn t2 - H2fn t1 := by
  let c : ℝ := (1 - Real.sin t2) ^ 2
  let ψ : ℝ → ℝ := fun t => H2fn t - c / Real.cos t
  have hmono : MonotoneOn ψ (Set.Icc t1 t2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t1 t2)
    · apply ContinuousOn.sub
      · unfold H2fn
        refine ((Real.continuous_cos.continuousOn.add
          (continuous_const.mul continuous_id).continuousOn).add ?_)
        apply ContinuousOn.div
        · exact (continuous_const.mul (continuous_const.sub Real.continuous_sin)).continuousOn
        · exact Real.continuous_cos.continuousOn
        · intro t ht
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩).ne'
      · apply ContinuousOn.div continuousOn_const Real.continuous_cos.continuousOn
        intro t ht
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩).ne'
    · intro t ht
      rw [interior_Icc] at ht
      have hct : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩).ne'
      have hd1 := hasDerivAt_H2fn hct
      have hd2 : HasDerivAt (fun x => c / Real.cos x) (c * (Real.sin t / Real.cos t ^ 2)) t := by
        have h := (hasDerivAt_const t c).div (Real.hasDerivAt_cos t) hct
        have heq : (0 * Real.cos t - c * -Real.sin t) / Real.cos t ^ 2 =
            c * (Real.sin t / Real.cos t ^ 2) := by ring
        rwa [heq] at h
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hct_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
      have hd1 := hasDerivAt_H2fn hct_pos.ne'
      have hd2 : HasDerivAt (fun x => c / Real.cos x) (c * (Real.sin t / Real.cos t ^ 2)) t := by
        have h := (hasDerivAt_const t c).div (Real.hasDerivAt_cos t) hct_pos.ne'
        have heq : (0 * Real.cos t - c * -Real.sin t) / Real.cos t ^ 2 =
            c * (Real.sin t / Real.cos t ^ 2) := by ring
        rwa [heq] at h
      have hψd : HasDerivAt ψ
          ((1 - Real.sin t) ^ 2 * (Real.sin t / Real.cos t ^ 2) - c * (Real.sin t / Real.cos t ^ 2)) t :=
        hd1.sub hd2
      rw [hψd.deriv]
      have hsin_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      have hsin_le : Real.sin t ≤ Real.sin t2 :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, Real.pi_pos]) h2.le ht.2.le
      have h1s_nn : 0 ≤ 1 - Real.sin t2 := by linarith [Real.sin_le_one t2]
      have hsq_ge : c ≤ (1 - Real.sin t) ^ 2 := by
        dsimp [c]
        nlinarith
      have hfac : 0 ≤ ((1 - Real.sin t) ^ 2 - c) * (Real.sin t / Real.cos t ^ 2) :=
        mul_nonneg (by linarith) (div_nonneg hsin_nn (sq_nonneg _))
      linarith
  have hle := hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  dsimp [ψ, c] at hle
  have hrew : (1 - Real.sin t2) ^ 2 * (1 / Real.cos t2 - 1 / Real.cos t1) =
      (1 - Real.sin t2) ^ 2 / Real.cos t2 - (1 - Real.sin t2) ^ 2 / Real.cos t1 := by ring
  linarith

private lemma H2_monotone {t1 t2 : ℝ} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 < Real.pi / 2) :
    H2fn t1 ≤ H2fn t2 := by
  have h := H2_step h0 h12 h2
  have hc1 : 0 < Real.cos t1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos t2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hc_le : Real.cos t2 ≤ Real.cos t1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h12
  have hinv : 0 ≤ 1 / Real.cos t2 - 1 / Real.cos t1 := by
    have := one_div_le_one_div_of_le hc2 hc_le
    linarith
  nlinarith [sq_nonneg (1 - Real.sin t2)]

private lemma endpoint_combination {b : ℝ} (hb0 : Real.pi / 6 ≤ b) (hb : b < Real.pi / 2) :
    (2 / 3 - Real.pi / 6) - Real.cos b ≤
      (1 / 4) * (Gfn 0 - Gfn b) - (1 / 4) * (H1fn (Real.pi / 6) - H1fn 0) -
        (1 / 4) * (H2fn b - H2fn (Real.pi / 6)) := by
  have hcb_pos : 0 < Real.cos b :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb⟩
  have hsb_nn : 0 ≤ Real.sin b :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hfrac : (1 - Real.sin b) / Real.cos b = Real.cos b / (1 + Real.sin b) := by
    have h1s : (1 : ℝ) + Real.sin b ≠ 0 := by linarith
    field_simp [hcb_pos.ne', h1s]
    linarith [Real.sin_sq_add_cos_sq b]
  have hfrac_le : (1 - Real.sin b) / Real.cos b ≤ Real.cos b := by
    rw [hfrac]
    exact div_le_self hcb_pos.le (by linarith)
  have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hG0 : Gfn 0 = 2 / 3 := by unfold Gfn; rw [Real.cos_zero]; ring
  have hH10 : H1fn 0 = 2 := by unfold H1fn; rw [Real.cos_zero]; ring
  have hH16 : H1fn (Real.pi / 6) = 1 / (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 := by
    unfold H1fn; rw [hcos6]
  have hH26 : H2fn (Real.pi / 6) = Real.sqrt 3 / 2 + Real.pi / 3 + 1 / (Real.sqrt 3 / 2) := by
    unfold H2fn; rw [hcos6, hsin6]; ring
  rw [hG0, hH10, hH16, hH26]
  unfold Gfn H2fn
  have hcb3 : 0 ≤ Real.cos b ^ 3 := pow_nonneg hcb_pos.le 3
  have h2frac : 2 * (1 - Real.sin b) / Real.cos b ≤ 2 * Real.cos b := by
    rw [mul_div_assoc]
    linarith [hfrac_le]
  linarith [h2frac, hcb3, hb]

/- Part 6: Discrete summation by parts on the uniform grid. -/

private lemma sum_by_parts {N : ℕ} (a w : ℕ → ℝ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, (a (k + 1) - a k) * w k =
      a N * w (N - 1) - a 0 * w 0 -
        ∑ k ∈ Finset.Ico 1 N, a k * (w k - w (k - 1)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
      ring
    | succ n =>
      have hn : 1 ≤ n + 1 := by omega
      rw [Finset.sum_range_succ, ih hn]
      have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      ring

private lemma AxisymBody.grid_step_term (B : AxisymBody) {b h : ℝ} (hh_pos : 0 < h)
    (hb_lt : b < Real.pi / 2) {N k : ℕ} (hk' : k < N) (hNb : (N : ℝ) * h = b) :
    let θ : ℕ → ℝ := fun j => (j : ℝ) * h
    let u : ℕ → ℝ := fun j => (B.rR (θ j) - B.rL (θ j)) / 2
    let w : ℕ → ℝ := fun j => Real.sin (θ j) ^ 2 / Real.cos (θ j)
    ((1 / 4) * Real.sin (θ k) ^ 2 + u k ^ 2) * (Real.cos (θ k) - Real.cos (θ (k + 1))) +
      (u (k + 1) ^ 2 - u k ^ 2) * w k -
      ((1 / 2) * h ^ 2 / Real.cos b ^ 2 + h ^ 2 / (4 * Real.cos b)) ≤
    B.rR (θ k) ^ 2 * (B.xR (θ k) - B.xR (θ (k + 1))) +
      B.rL (θ k) ^ 2 * (B.xL (θ (k + 1)) - B.xL (θ k)) := by
  intro θ u w
  have hθ_nn : ∀ j, 0 ≤ θ j := fun j => mul_nonneg (Nat.cast_nonneg j) hh_pos.le
  have hθ_le_b : ∀ j ≤ N, θ j ≤ b := fun j hj => by
    rw [← hNb]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh_pos.le
  have hθ_lt_half : ∀ j ≤ N, θ j < Real.pi / 2 := fun j hj => lt_of_le_of_lt (hθ_le_b j hj) hb_lt
  have hθ_succ : θ (k + 1) - θ k = h := by dsimp [θ]; push_cast; ring
  have hlt : θ k < θ (k + 1) := by linarith
  have hcb_pos : 0 < Real.cos b :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn N, hNb, Real.pi_pos], hb_lt⟩
  have hw_nn : 0 ≤ w k := by
    dsimp [w]
    have hc : 0 < Real.cos (θ k) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn k, Real.pi_pos], hθ_lt_half k (le_of_lt hk')⟩
    exact div_nonneg (sq_nonneg _) hc.le
  have hw_le : w k ≤ 1 / Real.cos b := by
    dsimp [w]
    have hc_ge : Real.cos b ≤ Real.cos (θ k) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (hθ_nn k) (by linarith [Real.pi_pos]) (hθ_le_b k (le_of_lt hk'))
    calc Real.sin (θ k) ^ 2 / Real.cos (θ k)
        ≤ 1 / Real.cos (θ k) := by
          apply div_le_div_of_nonneg_right _ (lt_of_lt_of_le hcb_pos hc_ge).le
          nlinarith [Real.sin_le_one (θ k), Real.neg_one_le_sin (θ k)]
      _ ≤ 1 / Real.cos b := one_div_le_one_div_of_le hcb_pos hc_ge
  have hstR := B.step_R (hθ_nn k) hlt (hθ_lt_half (k + 1) hk')
  have hstL := B.step_L (hθ_nn k) hlt (hθ_lt_half (k + 1) hk')
  set dx := B.xR (θ k) - B.xR (θ (k + 1))
  set dx' := B.xL (θ (k + 1)) - B.xL (θ k)
  set dr := B.rR (θ (k + 1)) - B.rR (θ k)
  set dr' := B.rL (θ (k + 1)) - B.rL (θ k)
  have hdx_sum : dx + dx' = Real.cos (θ k) - Real.cos (θ (k + 1)) := by
    dsimp [dx, dx']
    linarith [B.xR_sub_xL (θ k), B.xR_sub_xL (θ (k + 1))]
  have hdr_sum : dr + dr' = Real.sin (θ (k + 1)) - Real.sin (θ k) := by
    dsimp [dr, dr']
    linarith [B.rR_add_rL (θ k), B.rR_add_rL (θ (k + 1))]
  have hdr_diff : dr - dr' = 2 * (u (k + 1) - u k) := by
    dsimp [dr, dr', u]; ring
  have hrR_eq : B.rR (θ k) = (1 / 2) * Real.sin (θ k) + u k := by
    dsimp [u]; linarith [B.rR_add_rL (θ k)]
  have hrL_eq : B.rL (θ k) = (1 / 2) * Real.sin (θ k) - u k := by
    dsimp [u]; linarith [B.rR_add_rL (θ k)]
  have hpair : B.rR (θ k) ^ 2 * dx + B.rL (θ k) ^ 2 * dx' =
      ((1 / 4) * Real.sin (θ k) ^ 2 + u k ^ 2) * (dx + dx') +
        u k * Real.sin (θ k) * (dx - dx') := by
    rw [hrR_eq, hrL_eq]; ring
  have htan_err := tan_sub_tan_le (hθ_nn k) hlt.le (hθ_le_b (k + 1) hk') hb_lt
  have hsin_err := sin_sub_sin_le (hθ_nn k) hlt.le (le_of_lt (hθ_lt_half (k + 1) hk'))
  have hdiff_lo : 2 * (u (k + 1) - u k) * Real.tan (θ k) -
      (Real.sin (θ (k + 1)) - Real.sin (θ k)) * (Real.tan (θ (k + 1)) - Real.tan (θ k)) ≤
      dx - dx' := by
    have h1 : dx - dx' ≥ dr * Real.tan (θ k) - dr' * Real.tan (θ (k + 1)) := by
      linarith only [hstR.2.2.1, hstL.2.2.2]
    have h2 : dr * Real.tan (θ k) - dr' * Real.tan (θ (k + 1)) =
        (dr - dr') * Real.tan (θ k) - dr' * (Real.tan (θ (k + 1)) - Real.tan (θ k)) := by ring
    have h3 : dr' ≤ Real.sin (θ (k + 1)) - Real.sin (θ k) := by
      linarith only [hstR.2.1, hdr_sum]
    have h4 := mul_le_mul_of_nonneg_right h3 htan_err.1
    rw [hdr_diff] at h2
    linarith only [h1, h2, h4]
  have hdiff_hi : dx - dx' ≤ 2 * (u (k + 1) - u k) * Real.tan (θ k) +
      (Real.sin (θ (k + 1)) - Real.sin (θ k)) * (Real.tan (θ (k + 1)) - Real.tan (θ k)) := by
    have h1 : dx - dx' ≤ dr * Real.tan (θ (k + 1)) - dr' * Real.tan (θ k) := by
      linarith only [hstR.2.2.2, hstL.2.2.1]
    have h2 : dr * Real.tan (θ (k + 1)) - dr' * Real.tan (θ k) =
        (dr - dr') * Real.tan (θ k) + dr * (Real.tan (θ (k + 1)) - Real.tan (θ k)) := by ring
    have h3 : dr ≤ Real.sin (θ (k + 1)) - Real.sin (θ k) := by
      linarith only [hstL.2.1, hdr_sum]
    have h4 := mul_le_mul_of_nonneg_right h3 htan_err.1
    rw [hdr_diff] at h2
    linarith only [h1, h2, h4]
  have h_abs_u : |u k| ≤ 1 / 2 := by
    have hrR0 := B.rR_nonneg (hθ_nn k) (le_of_lt (hθ_lt_half k (le_of_lt hk')))
    have hrL0 := B.rL_nonneg (hθ_nn k) (le_of_lt (hθ_lt_half k (le_of_lt hk')))
    have hsum := B.rR_add_rL (θ k)
    have hs1 := Real.sin_le_one (θ k)
    dsimp [u]
    rw [abs_le]; constructor <;> linarith only [hrR0, hrL0, hsum, hs1]
  have h_sin_nn : 0 ≤ Real.sin (θ k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (hθ_nn k) (by linarith [hθ_lt_half k (le_of_lt hk'), Real.pi_pos])
  have h_sin_le1 : Real.sin (θ k) ≤ 1 := Real.sin_le_one (θ k)
  have h_err1 : (Real.sin (θ (k + 1)) - Real.sin (θ k)) *
      (Real.tan (θ (k + 1)) - Real.tan (θ k)) ≤ h ^ 2 / Real.cos b ^ 2 := by
    have h1 : Real.sin (θ (k + 1)) - Real.sin (θ k) ≤ h := by linarith only [hsin_err.2, hθ_succ]
    have h2 : Real.tan (θ (k + 1)) - Real.tan (θ k) ≤ h / Real.cos b ^ 2 := by
      rw [← hθ_succ]; exact htan_err.2
    calc (Real.sin (θ (k + 1)) - Real.sin (θ k)) * (Real.tan (θ (k + 1)) - Real.tan (θ k))
        ≤ h * (h / Real.cos b ^ 2) := mul_le_mul h1 h2 htan_err.1 hh_pos.le
      _ = h ^ 2 / Real.cos b ^ 2 := by ring
  have h_prod_err :
      u k * Real.sin (θ k) * (2 * (u (k + 1) - u k) * Real.tan (θ k)) -
        (1 / 2) * h ^ 2 / Real.cos b ^ 2 ≤
      u k * Real.sin (θ k) * (dx - dx') := by
    have h_abs_diff : |dx - dx' - 2 * (u (k + 1) - u k) * Real.tan (θ k)| ≤
        (Real.sin (θ (k + 1)) - Real.sin (θ k)) * (Real.tan (θ (k + 1)) - Real.tan (θ k)) := by
      rw [abs_le]; constructor <;> linarith only [hdiff_lo, hdiff_hi]
    have h_mul_abs : |u k * Real.sin (θ k) * (dx - dx' - 2 * (u (k + 1) - u k) * Real.tan (θ k))| ≤
        (1 / 2) * h ^ 2 / Real.cos b ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg h_sin_nn]
      have hu_sin : |u k| * Real.sin (θ k) ≤ 1 / 2 := by
        calc |u k| * Real.sin (θ k) ≤ (1 / 2) * 1 :=
              mul_le_mul h_abs_u h_sin_le1 h_sin_nn (by norm_num)
          _ = 1 / 2 := by ring
      calc |u k| * Real.sin (θ k) * |dx - dx' - 2 * (u (k + 1) - u k) * Real.tan (θ k)|
          ≤ (1 / 2) * (h ^ 2 / Real.cos b ^ 2) :=
            mul_le_mul hu_sin (le_trans h_abs_diff h_err1) (abs_nonneg _) (by norm_num)
        _ = (1 / 2) * h ^ 2 / Real.cos b ^ 2 := by ring
    have hlb := (abs_le.mp h_mul_abs).1
    linarith only [hlb]
  have h_w_ident : u k * Real.sin (θ k) * (2 * (u (k + 1) - u k) * Real.tan (θ k)) =
      ((u (k + 1) ^ 2 - u k ^ 2) - (u (k + 1) - u k) ^ 2) * w k := by
    dsimp [w]
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hdu_le : |u (k + 1) - u k| ≤ h / 2 := by
    have h1 : |dr - dr'| ≤ dr + dr' := by
      rw [abs_le]; constructor <;> linarith only [hstR.2.1, hstL.2.1]
    have h2 : dr + dr' ≤ h := by linarith only [hdr_sum, hsin_err.2, hθ_succ]
    rw [hdr_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith only [h1, h2]
  have hdu_sq : (u (k + 1) - u k) ^ 2 ≤ h ^ 2 / 4 := by
    have hab := abs_le.mp hdu_le
    nlinarith only [hab.1, hab.2]
  have h_err2 : (u (k + 1) - u k) ^ 2 * w k ≤ h ^ 2 / (4 * Real.cos b) := by
    calc (u (k + 1) - u k) ^ 2 * w k
        ≤ (h ^ 2 / 4) * (1 / Real.cos b) :=
          mul_le_mul hdu_sq hw_le hw_nn (by positivity)
      _ = h ^ 2 / (4 * Real.cos b) := by ring
  rw [hpair, hdx_sum]
  linarith only [h_prod_err, h_w_ident, h_err2]

private lemma AxisymBody.grid_u_sum_bound (B : AxisymBody) (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K) :
    let b : ℝ := Real.pi / 2 - Real.pi / (6 * (M : ℝ))
    let h : ℝ := Real.pi / (6 * (M : ℝ) * (K : ℝ))
    let N : ℕ := (3 * M - 1) * K
    let θ : ℕ → ℝ := fun k => (k : ℝ) * h
    let u : ℕ → ℝ := fun k => (B.rR (θ k) - B.rL (θ k)) / 2
    ∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) ≤
      (1 / 4) * (H1fn (Real.pi / 6) - H1fn 0) + (1 / 4) * (H2fn b - H2fn (Real.pi / 6)) +
        h / (2 * Real.cos b) := by
  intro b h N θ u
  have hM_pos : (0 : ℝ) < M := by positivity
  have hK_pos : (0 : ℝ) < K := by positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hθN : θ N = b := by
    dsimp [θ, N, h, b]
    have h3M : ((3 * M - 1 : ℕ) : ℝ) = 3 * (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * M)]; simp
    push_cast; rw [h3M]; field_simp [hM_pos.ne', hK_pos.ne']; ring
  have hθMK : θ (M * K) = Real.pi / 6 := by
    dsimp [θ, h]; push_cast; field_simp [hM_pos.ne', hK_pos.ne']
  have hb_lt : b < Real.pi / 2 := by
    have hpos : 0 < Real.pi / (6 * (M : ℝ)) := by positivity
    dsimp [b]
    linarith
  have hb_ge : Real.pi / 6 ≤ b := by
    dsimp [b]
    have h1 : Real.pi / (6 * (M : ℝ)) ≤ Real.pi / 12 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    linarith [Real.pi_pos]
  have hcb_pos : 0 < Real.cos b :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
  have hθ_nn : ∀ k, 0 ≤ θ k := fun k => mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have hθ_le_b : ∀ k ≤ N, θ k ≤ b := fun k hk => by
    rw [← hθN]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
  have hθ_lt_half : ∀ k ≤ N, θ k < Real.pi / 2 := fun k hk => lt_of_le_of_lt (hθ_le_b k hk) hb_lt
  have hMK_lt_N : M * K < N := by
    dsimp [N]
    exact Nat.mul_lt_mul_of_pos_right (by omega : M < 3 * M - 1) hK
  have hIco_split : Finset.Ico 1 N = Finset.Ico 1 (M * K + 1) ∪ Finset.Ico (M * K + 1) N := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]
    have : 1 ≤ M * K := Nat.mul_pos (by omega) hK
    omega
  have hIco_disj : Disjoint (Finset.Ico 1 (M * K + 1)) (Finset.Ico (M * K + 1) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  rw [hIco_split, Finset.sum_union hIco_disj]
  have hpart1 :
      ∑ k ∈ Finset.Ico 1 (M * K + 1),
        u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) ≤
      (1 / 4) * (H1fn (Real.pi / 6) - H1fn 0) + h / (2 * Real.cos b) := by
    have hterm : ∀ k ∈ Finset.Ico 1 (M * K + 1),
        u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) ≤
          (1 / 4) * (H1fn (θ k) - H1fn (θ (k - 1))) +
            (h / 2) * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk2 : k ≤ M * K := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      have hkN : k ≤ N := le_trans hk2 (le_of_lt hMK_lt_N)
      have hprev : θ (k - 1) + h = θ k := by dsimp [θ]; rw [Nat.cast_sub hk1]; simp; ring
      have hstep := H1_step (hθ_nn (k - 1)) (by linarith only [hprev, hh_pos]) (hθ_lt_half k hkN)
      rw [show θ k - θ (k - 1) = h by linarith only [hprev]] at hstep
      have hc2 : 0 < Real.cos (θ k) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn k, Real.pi_pos], hθ_lt_half k hkN⟩
      have hinv_nn : 0 ≤ 1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1)) := by
        have := one_div_le_one_div_of_le hc2
          (Real.cos_le_cos_of_nonneg_of_le_pi (hθ_nn (k - 1))
            (by linarith [hθ_lt_half k hkN, Real.pi_pos]) (by linarith only [hprev, hh_pos]))
        linarith only [this]
      have hu_sq : u k ^ 2 ≤ (1 / 4) * Real.sin (θ k) ^ 2 := by
        have hrR0 := B.rR_nonneg (hθ_nn k) (le_of_lt (hθ_lt_half k hkN))
        have hrL0 := B.rL_nonneg (hθ_nn k) (le_of_lt (hθ_lt_half k hkN))
        have hsum := B.rR_add_rL (θ k)
        dsimp [u]
        nlinarith only [hrR0, hrL0, hsum]
      have hmul := mul_le_mul_of_nonneg_right hu_sq hinv_nn
      linarith only [hmul, hstep]
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have htelH1 : ∑ k ∈ Finset.Ico 1 (M * K + 1), (H1fn (θ k) - H1fn (θ (k - 1))) =
        H1fn (Real.pi / 6) - H1fn 0 := by
      have hbij : ∑ k ∈ Finset.Ico 1 (M * K + 1), (H1fn (θ k) - H1fn (θ (k - 1))) =
          ∑ j ∈ Finset.range (M * K), (H1fn (θ (j + 1)) - H1fn (θ j)) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
        · intro a ha b' hb' hab; simp only [Finset.mem_Ico] at ha hb'; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩
          simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1]
      rw [hbij, Finset.sum_range_sub (fun k => H1fn (θ k)), hθMK, show θ 0 = 0 by simp [θ]]
    have htelC1 : ∑ k ∈ Finset.Ico 1 (M * K + 1),
        (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) = 1 / Real.cos (Real.pi / 6) - 1 := by
      have hbij : ∑ k ∈ Finset.Ico 1 (M * K + 1),
          (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) =
          ∑ j ∈ Finset.range (M * K), (1 / Real.cos (θ (j + 1)) - 1 / Real.cos (θ j)) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
        · intro a ha b' hb' hab; simp only [Finset.mem_Ico] at ha hb'; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩
          simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1]
      rw [hbij, Finset.sum_range_sub (fun k => 1 / Real.cos (θ k)), hθMK,
          show θ 0 = 0 by simp [θ], Real.cos_zero, div_one]
    have hinv_le : 1 / Real.cos (Real.pi / 6) - 1 ≤ 1 / Real.cos b := by
      have hc6_ge : Real.cos b ≤ Real.cos (Real.pi / 6) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hb_ge
      have hle := one_div_le_one_div_of_le hcb_pos hc6_ge
      linarith only [hle]
    rw [htelH1, htelC1] at hsum1
    have hmul_inv : (h / 2) * (1 / Real.cos (Real.pi / 6) - 1) ≤ h / (2 * Real.cos b) := by
      calc (h / 2) * (1 / Real.cos (Real.pi / 6) - 1)
          ≤ (h / 2) * (1 / Real.cos b) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = h / (2 * Real.cos b) := by ring
    linarith only [hsum1, hmul_inv]
  have hpart2 :
      ∑ k ∈ Finset.Ico (M * K + 1) N,
        u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) ≤
      (1 / 4) * (H2fn b - H2fn (Real.pi / 6)) := by
    have hterm : ∀ k ∈ Finset.Ico (M * K + 1) N,
        u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) ≤
          (1 / 4) * (H2fn (θ k) - H2fn (θ (k - 1))) := by
      intro k hk
      have hk1 : M * K + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkN : k < N := (Finset.mem_Ico.mp hk).2
      have hprev : θ (k - 1) + h = θ k := by
        dsimp [θ]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp; ring
      have hstep := H2_step (hθ_nn (k - 1)) (by linarith only [hprev, hh_pos]) (hθ_lt_half k (le_of_lt hkN))
      have hc2 : 0 < Real.cos (θ k) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn k, Real.pi_pos], hθ_lt_half k (le_of_lt hkN)⟩
      have hinv_nn : 0 ≤ 1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1)) := by
        have := one_div_le_one_div_of_le hc2
          (Real.cos_le_cos_of_nonneg_of_le_pi (hθ_nn (k - 1))
            (by linarith [hθ_lt_half k (le_of_lt hkN), Real.pi_pos]) (by linarith only [hprev, hh_pos]))
        linarith only [this]
      have hu_sq : u k ^ 2 ≤ (1 / 4) * (1 - Real.sin (θ k)) ^ 2 := by
        have hrR1 := B.rR_le_half (θ k)
        have hrL1 := B.rL_le_half (θ k)
        have hsum := B.rR_add_rL (θ k)
        dsimp [u]
        nlinarith only [hrR1, hrL1, hsum]
      have hmul := mul_le_mul_of_nonneg_right hu_sq hinv_nn
      linarith only [hmul, hstep]
    have hsum2 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum2
    have htelH2 : ∑ k ∈ Finset.Ico (M * K + 1) N, (H2fn (θ k) - H2fn (θ (k - 1))) =
        H2fn (θ (N - 1)) - H2fn (Real.pi / 6) := by
      let L : ℕ := N - 1 - M * K
      have hbij : ∑ k ∈ Finset.Ico (M * K + 1) N, (H2fn (θ k) - H2fn (θ (k - 1))) =
          ∑ j ∈ Finset.range L, (H2fn (θ (M * K + (j + 1))) - H2fn (θ (M * K + j))) := by
        refine Finset.sum_bij (fun k _ => k - (M * K + 1)) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range, L]; omega
        · intro a ha b' hb' hab; simp only [Finset.mem_Ico] at ha hb'; omega
        · intro j hj; refine ⟨M * K + (j + 1), ?_, by omega⟩
          simp only [Finset.mem_range, L] at hj; simp only [Finset.mem_Ico]; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          have he1 : M * K + (k - (M * K + 1) + 1) = k := by omega
          have he2 : M * K + (k - (M * K + 1)) = k - 1 := by omega
          rw [he1, he2]
      rw [hbij, Finset.sum_range_sub (fun j => H2fn (θ (M * K + j)))]
      have hL_eq : M * K + L = N - 1 := by dsimp [L]; omega
      rw [hL_eq, add_zero, hθMK]
    have hH2_le : H2fn (θ (N - 1)) ≤ H2fn b := by
      rw [← hθN]
      exact H2_monotone (hθ_nn (N - 1))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) hh_pos.le)
        (hθ_lt_half N le_rfl)
    rw [htelH2] at hsum2
    linarith only [hsum2, hH2_le]
  linarith only [hpart1, hpart2]

private lemma AxisymBody.grid_lower_bound (B : AxisymBody) (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K) :
    let b : ℝ := Real.pi / 2 - Real.pi / (6 * (M : ℝ))
    let h : ℝ := Real.pi / (6 * (M : ℝ) * (K : ℝ))
    (2 / 3 - Real.pi / 6) - Real.cos b -
      (Real.pi / (2 * Real.cos b ^ 2) + 1 / (2 * Real.cos b) + 1) * h ≤
      (volume B.K).toReal / Real.pi := by
  intro b h
  have hM_pos : (0 : ℝ) < M := by positivity
  have hK_pos : (0 : ℝ) < K := by positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let N : ℕ := (3 * M - 1) * K
  have hN_ge : 1 ≤ N := Nat.mul_pos (by omega : 1 ≤ 3 * M - 1) hK
  let θ : ℕ → ℝ := fun k => (k : ℝ) * h
  have hθN : θ N = b := by
    dsimp [θ, N, h, b]
    have h3M : ((3 * M - 1 : ℕ) : ℝ) = 3 * (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * M)]; simp
    push_cast; rw [h3M]; field_simp [hM_pos.ne', hK_pos.ne']; ring
  have hb_lt : b < Real.pi / 2 := by
    have hpos : 0 < Real.pi / (6 * (M : ℝ)) := by positivity
    dsimp [b]
    linarith
  have hb_ge : Real.pi / 6 ≤ b := by
    dsimp [b]
    have h1 : Real.pi / (6 * (M : ℝ)) ≤ Real.pi / 12 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    linarith [Real.pi_pos]
  have hcb_pos : 0 < Real.cos b :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
  have hcb_le1 : Real.cos b ≤ 1 := Real.cos_le_one b
  have hθ_nn : ∀ k, 0 ≤ θ k := fun k => mul_nonneg (Nat.cast_nonneg k) hh_pos.le
  have hθ_le_b : ∀ k ≤ N, θ k ≤ b := fun k hk => by
    rw [← hθN]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
  have hθ_lt_half : ∀ k ≤ N, θ k < Real.pi / 2 := fun k hk => lt_of_le_of_lt (hθ_le_b k hk) hb_lt
  have hθ_succ : ∀ k, θ (k + 1) - θ k = h := fun k => by dsimp [θ]; push_cast; ring
  have hNb : (N : ℝ) * h < Real.pi / 2 := by have : (N : ℝ) * h = b := hθN; linarith
  have hvol_cyl := B.sum_cyl_le_vol hh_pos hNb
  let u : ℕ → ℝ := fun k => (B.rR (θ k) - B.rL (θ k)) / 2
  let w : ℕ → ℝ := fun k => Real.sin (θ k) ^ 2 / Real.cos (θ k)
  have hu0 : u 0 = 0 := by dsimp [u, θ]; simp [B.rR_zero, B.rL_zero]
  have hw_nn : ∀ k ≤ N, 0 ≤ w k := fun k hk => by
    dsimp [w]
    have hc : 0 < Real.cos (θ k) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn k, Real.pi_pos], hθ_lt_half k hk⟩
    exact div_nonneg (sq_nonneg _) hc.le
  have hsum_all := Finset.sum_le_sum (fun k hk =>
    B.grid_step_term hh_pos hb_lt (Finset.mem_range.mp hk) hθN)
  have hsum_rew :
      ∑ k ∈ Finset.range N,
        (((1 / 4) * Real.sin (θ k) ^ 2 + u k ^ 2) * (Real.cos (θ k) - Real.cos (θ (k + 1))) +
          (u (k + 1) ^ 2 - u k ^ 2) * w k -
          ((1 / 2) * h ^ 2 / Real.cos b ^ 2 + h ^ 2 / (4 * Real.cos b))) =
      (1 / 4) * (∑ k ∈ Finset.range N, Real.sin (θ k) ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1)))) +
        (∑ k ∈ Finset.range N, u k ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1)))) +
        (∑ k ∈ Finset.range N, (u (k + 1) ^ 2 - u k ^ 2) * w k) -
        (N : ℝ) * ((1 / 2) * h ^ 2 / Real.cos b ^ 2 + h ^ 2 / (4 * Real.cos b)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range N,
        ((1 / 4) * Real.sin (θ k) ^ 2 + u k ^ 2) * (Real.cos (θ k) - Real.cos (θ (k + 1))) =
        1 / 4 * (Real.sin (θ k) ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1)))) +
          u k ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1))) := fun k _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    ring
  rw [hsum_rew] at hsum_all
  have hsbp := sum_by_parts (fun k => u k ^ 2) w hN_ge
  have hsbp_lb :
      -∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (w k - w (k - 1)) ≤
        ∑ k ∈ Finset.range N, (u (k + 1) ^ 2 - u k ^ 2) * w k := by
    rw [hsbp, hu0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]
    have hbd_nn : 0 ≤ u N ^ 2 * w (N - 1) :=
      mul_nonneg (sq_nonneg _) (hw_nn (N - 1) (Nat.sub_le N 1))
    linarith only [hbd_nn]
  have hu_range_eq :
      ∑ k ∈ Finset.range N, u k ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1))) =
        ∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1))) := by
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), hu0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
  have hu_comb :
      ∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (w k - w (k - 1)) -
        ∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1))) ≤
      ∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkN : k < N := (Finset.mem_Ico.mp hk).2
    have hck : Real.cos (θ k) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn k, Real.pi_pos], hθ_lt_half k (le_of_lt hkN)⟩).ne'
    have hck1 : Real.cos (θ (k - 1)) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_nn (k - 1), Real.pi_pos],
        hθ_lt_half (k - 1) (le_trans (Nat.sub_le k 1) (le_of_lt hkN))⟩).ne'
    have hw_eq : ∀ j, Real.cos (θ j) ≠ 0 → w j = 1 / Real.cos (θ j) - Real.cos (θ j) := by
      intro j hcj; dsimp [w]; have hpyth := Real.sin_sq_add_cos_sq (θ j); field_simp [hcj]; linarith
    have hprev : θ (k - 1) = θ k - h := by dsimp [θ]; rw [Nat.cast_sub hk1]; simp; ring
    have hnext : θ (k + 1) = θ k + h := by dsimp [θ]; push_cast; ring
    have hconc := cos_second_diff_nonpos (θ k) h (hθ_nn k) (le_of_lt (hθ_lt_half k (le_of_lt hkN)))
    rw [← hprev, ← hnext] at hconc
    have hcoef : (w k - w (k - 1)) - (Real.cos (θ k) - Real.cos (θ (k + 1))) ≤
        1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1)) := by
      rw [hw_eq k hck, hw_eq (k - 1) hck1]; linarith only [hconc]
    have := mul_le_mul_of_nonneg_left hcoef (sq_nonneg (u k))
    linarith only [this]
  have hG_sum :
      (Gfn 0 - Gfn b) - 2 * h ≤
        ∑ k ∈ Finset.range N, Real.sin (θ k) ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1))) := by
    have h1 : ∑ k ∈ Finset.range N,
        ((Gfn (θ k) - Gfn (θ (k + 1))) - 2 * h * (Real.cos (θ k) - Real.cos (θ (k + 1)))) ≤
        ∑ k ∈ Finset.range N, Real.sin (θ k) ^ 2 * (Real.cos (θ k) - Real.cos (θ (k + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hs := G_step (hθ_nn k) (by linarith [hθ_succ k]) (le_of_lt (hθ_lt_half (k + 1) hk'))
      rwa [hθ_succ k] at hs
    have htelG : ∑ k ∈ Finset.range N, (Gfn (θ k) - Gfn (θ (k + 1))) = Gfn 0 - Gfn b := by
      have ht := Finset.sum_range_sub' (fun k => Gfn (θ k)) N
      rw [show θ 0 = 0 by simp [θ], hθN] at ht; exact ht
    have htelC : ∑ k ∈ Finset.range N, (Real.cos (θ k) - Real.cos (θ (k + 1))) = 1 - Real.cos b := by
      have ht := Finset.sum_range_sub' (fun k => Real.cos (θ k)) N
      rw [show θ 0 = 0 by simp [θ], hθN, Real.cos_zero] at ht; exact ht
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htelG, htelC] at h1
    nlinarith only [h1, hcb_pos, hh_pos]
  have hu_sum_le := B.grid_u_sum_bound M K hM hK
  dsimp only at hu_sum_le
  have hNh_le : (N : ℝ) * h ≤ Real.pi / 2 := by linarith only [hNb]
  have herr_bound :
      (N : ℝ) * ((1 / 2) * h ^ 2 / Real.cos b ^ 2 + h ^ 2 / (4 * Real.cos b)) +
        h / 2 + h / (2 * Real.cos b) ≤
      (Real.pi / (2 * Real.cos b ^ 2) + 1 / (2 * Real.cos b) + 1) * h := by
    have h1 : (N : ℝ) * ((1 / 2) * h ^ 2 / Real.cos b ^ 2) ≤ (Real.pi / 4) * h / Real.cos b ^ 2 := by
      have : (N : ℝ) * ((1 / 2) * h ^ 2 / Real.cos b ^ 2) = ((N : ℝ) * h) * (h / (2 * Real.cos b ^ 2)) := by ring
      rw [this]
      calc ((N : ℝ) * h) * (h / (2 * Real.cos b ^ 2))
          ≤ (Real.pi / 2) * (h / (2 * Real.cos b ^ 2)) := mul_le_mul_of_nonneg_right hNh_le (by positivity)
        _ = (Real.pi / 4) * h / Real.cos b ^ 2 := by ring
    have h2 : (N : ℝ) * (h ^ 2 / (4 * Real.cos b)) ≤ (Real.pi / 8) * h / Real.cos b := by
      have : (N : ℝ) * (h ^ 2 / (4 * Real.cos b)) = ((N : ℝ) * h) * (h / (4 * Real.cos b)) := by ring
      rw [this]
      calc ((N : ℝ) * h) * (h / (4 * Real.cos b))
          ≤ (Real.pi / 2) * (h / (4 * Real.cos b)) := mul_le_mul_of_nonneg_right hNh_le (by positivity)
        _ = (Real.pi / 8) * h / Real.cos b := by ring
    have h3 : (Real.pi / 8) * h / Real.cos b ≤ (Real.pi / 4) * h / Real.cos b ^ 2 := by
      have hcb_sq : Real.cos b ^ 2 ≤ Real.cos b := by nlinarith only [hcb_pos, hcb_le1]
      have hinv : 1 / Real.cos b ≤ 1 / Real.cos b ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hcb_pos) hcb_sq
      calc (Real.pi / 8) * h / Real.cos b
          = (Real.pi / 8 * h) * (1 / Real.cos b) := by ring
        _ ≤ (Real.pi / 4 * h) * (1 / Real.cos b ^ 2) :=
            mul_le_mul (by nlinarith only [Real.pi_pos, hh_pos]) hinv (by positivity) (by positivity)
        _ = (Real.pi / 4) * h / Real.cos b ^ 2 := by ring
    have h4 : h / 2 ≤ h := by linarith only [hh_pos]
    have heq : (Real.pi / (2 * Real.cos b ^ 2) + 1 / (2 * Real.cos b) + 1) * h =
        (Real.pi / 4) * h / Real.cos b ^ 2 + (Real.pi / 4) * h / Real.cos b ^ 2 +
          h / (2 * Real.cos b) + h := by ring
    linarith only [h1, h2, h3, h4, heq]
  have hend := endpoint_combination hb_ge hb_lt
  have hvol_cyl' :
      ∑ i ∈ Finset.range N,
        (B.rR ((fun j : ℕ => (j : ℝ) * h) i) ^ 2 *
          (B.xR ((fun j : ℕ => (j : ℝ) * h) i) - B.xR ((fun j : ℕ => (j : ℝ) * h) (i + 1))) +
         B.rL ((fun j : ℕ => (j : ℝ) * h) i) ^ 2 *
          (B.xL ((fun j : ℕ => (j : ℝ) * h) (i + 1)) - B.xL ((fun j : ℕ => (j : ℝ) * h) i))) ≤
      (volume B.K).toReal / Real.pi := by
    simpa only [Nat.cast_add, Nat.cast_one] using hvol_cyl
  change ∑ k ∈ Finset.Ico 1 N, u k ^ 2 * (1 / Real.cos (θ k) - 1 / Real.cos (θ (k - 1))) ≤
    (1 / 4) * (H1fn (Real.pi / 6) - H1fn 0) + (1 / 4) * (H2fn b - H2fn (Real.pi / 6)) +
      h / (2 * Real.cos b) at hu_sum_le
  linarith only [hvol_cyl', hsum_all, hsbp_lb, hu_range_eq, hu_comb, hG_sum, hu_sum_le, herr_bound, hend]

private lemma AxisymBody.volume_ge_reuleaux (B : AxisymBody) :
    (2 / 3 - Real.pi / 6) * Real.pi ≤ (volume B.K).toReal := by
  have hM_bound : ∀ M : ℕ, 2 ≤ M →
      (2 / 3 - Real.pi / 6) - Real.cos (Real.pi / 2 - Real.pi / (6 * (M : ℝ))) ≤
        (volume B.K).toReal / Real.pi := by
    intro M hM
    by_contra hlt
    push Not at hlt
    set b := Real.pi / 2 - Real.pi / (6 * (M : ℝ))
    set C := Real.pi / (2 * Real.cos b ^ 2) + 1 / (2 * Real.cos b) + 1
    set δ := ((2 / 3 - Real.pi / 6) - Real.cos b) - (volume B.K).toReal / Real.pi
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hM_pos : (0 : ℝ) < M := by positivity
    have hb_lt : b < Real.pi / 2 := by
      have hpos : 0 < Real.pi / (6 * (M : ℝ)) := by positivity
      dsimp [b]
      linarith
    have hb_ge : 0 < b := by
      have hle : Real.pi / (6 * (M : ℝ)) ≤ Real.pi / 12 := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      dsimp [b]
      linarith [Real.pi_pos]
    have hcb_pos : 0 < Real.cos b :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb_lt⟩
    have hC_pos : 0 < C := by dsimp [C]; positivity
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (C * Real.pi / (6 * (M : ℝ) * δ))
    have hK_ge : 1 ≤ K := by
      by_contra hK0
      have hK_eq : K = 0 := by omega
      rw [hK_eq, Nat.cast_zero] at hK_gt
      have : 0 < C * Real.pi / (6 * (M : ℝ) * δ) := by positivity
      linarith
    have hK_pos : (0 : ℝ) < K := by positivity
    have hgrid := B.grid_lower_bound M K hM hK_ge
    dsimp only at hgrid
    have herr_lt : C * (Real.pi / (6 * (M : ℝ) * (K : ℝ))) < δ := by
      have h1 : C * Real.pi / (6 * (M : ℝ) * δ) < (K : ℝ) := hK_gt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (M : ℝ) * δ)] at h1
      have h2 : C * (Real.pi / (6 * (M : ℝ) * (K : ℝ))) =
          (C * Real.pi) / (6 * (M : ℝ) * (K : ℝ)) := by ring
      rw [h2, div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (M : ℝ) * (K : ℝ))]
      linarith
    dsimp [b, C, δ] at herr_lt
    linarith
  have hdiv : 2 / 3 - Real.pi / 6 ≤ (volume B.K).toReal / Real.pi := by
    by_contra hlt
    push Not at hlt
    set δ := (2 / 3 - Real.pi / 6) - (volume B.K).toReal / Real.pi
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨M0, hM0⟩ := exists_nat_gt (Real.pi / (6 * δ))
    let M : ℕ := max M0 2
    have hM2 : 2 ≤ M := le_max_right M0 2
    have hM_gt : Real.pi / (6 * δ) < (M : ℝ) :=
      lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_left M0 2))
    have hM_pos : (0 : ℝ) < M := by positivity
    have hcos_le : Real.cos (Real.pi / 2 - Real.pi / (6 * (M : ℝ))) < δ := by
      rw [Real.cos_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / (6 * (M : ℝ))) ≤ Real.pi / (6 * (M : ℝ)) :=
        Real.sin_le (by positivity)
      have h2 : Real.pi / (6 * (M : ℝ)) < δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (M : ℝ))]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * δ)] at hM_gt
        linarith
      linarith
    have hMb := hM_bound M hM2
    dsimp [δ] at hcos_le
    linarith
  exact (le_div_iff₀ Real.pi_pos).mp hdiv

end OMA.P_wp_in_meissner_body_R1_H1

open OMA.P_wp_in_meissner_body_R1_H1 in
theorem OMA.solution : OMA.R_wp_in_meissner_body_R1.H1 := by
  intro K hK _ hrev
  rcases hrev with ⟨c, u, hu, hrot⟩
  obtain ⟨L, hLu⟩ := exists_linearIsometryEquiv_map_e0 hu
  let g : OMA.S_wp_in_meissner_body.E ≃ᵢ OMA.S_wp_in_meissner_body.E :=
    (IsometryEquiv.vaddConst (-c)).trans L.toIsometryEquiv
  let K' : Set OMA.S_wp_in_meissner_body.E := g '' K
  have hK' : OMA.S_wp_in_meissner_body.IsConstantWidthOne K' :=
    isConstantWidthOne_isometry_image g hK
  have hvol : (MeasureTheory.volume K').toReal = (MeasureTheory.volume K).toReal := by
    rw [volume_isometry_image]
  have hrot' : ∀ R : OMA.S_wp_in_meissner_body.E ≃ₗᵢ[ℝ] OMA.S_wp_in_meissner_body.E,
      R e0 = e0 → R '' K' = K' := by
    intro R hRe0
    let R0 := (L.trans R).trans L.symm
    have hR0u : R0 u = u := by
      simp only [R0, LinearIsometryEquiv.trans_apply, hLu, hRe0]
      rw [← hLu, L.symm_apply_apply]
    have hK_eq := hrot R0 hR0u
    ext z
    simp only [K', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : c + R0 (x - c) ∈ K := by
        rw [← hK_eq]
        exact ⟨x, hx, rfl⟩
      refine ⟨c + R0 (x - c), hx', ?_⟩
      simp only [g, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
        LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add, R0,
        LinearIsometryEquiv.trans_apply]
      have h1 : c + L.symm (R (L (x - c))) + -c = L.symm (R (L (x - c))) := by abel
      have h2 : x + -c = x - c := by abel
      rw [h1, h2, L.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      have hx_in : x ∈ (fun y => c + R0 (y - c)) '' K := by rwa [hK_eq]
      rcases hx_in with ⟨y, hy, hy_eq⟩
      refine ⟨g y, ⟨y, hy, rfl⟩, ?_⟩
      rw [← hy_eq]
      simp only [g, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
        LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add, R0,
        LinearIsometryEquiv.trans_apply]
      have h1 : c + L.symm (R (L (y - c))) + -c = L.symm (R (L (y - c))) := by abel
      have h2 : y + -c = y - c := by abel
      rw [h1, h2, L.apply_symm_apply]
  let B : AxisymBody := ⟨K', hK', hrot'⟩
  calc OMA.S_wp_in_meissner_body.meissnerVolume
      ≤ (2 / 3 - Real.pi / 6) * Real.pi := meissnerVolume_le_reuleaux
    _ ≤ (MeasureTheory.volume K').toReal := B.volume_ge_reuleaux
    _ = (MeasureTheory.volume K).toReal := hvol
