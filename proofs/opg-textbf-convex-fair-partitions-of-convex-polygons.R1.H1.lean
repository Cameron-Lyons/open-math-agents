import OMAReductions.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1
import Mathlib

/-! Proof of `OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H1`:
convex fair partitions for `n ≤ 2` (Nandakumar-Ramana Rao rotating area-halving line
bisection for general compact convex planar bodies with nonempty interior), all nondegenerate
parallelograms for every `n ≥ 1`, all `m`-fold rotationally symmetric convex polygons (`m ≥ 2`)
for `n ∈ {m, 2m}`, and all `D_m`-symmetric convex polygons (`m ≥ 1`) for `n = 4m`. -/

open Set MeasureTheory Filter Topology Metric
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons
open OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1
open scoped ENNReal BigOperators

noncomputable section

namespace OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1

/- Basic planar Euclidean geometry and isometries -/

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_plane_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq p
  rw [inner_plane] at h
  nlinarith

private lemma dist_plane_sq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_plane_sq]
  simp

private def uvec (θ : ℝ) : Plane := pt (Real.cos θ) (Real.sin θ)

private lemma norm_uvec (θ : ℝ) : ‖uvec θ‖ = 1 := by
  have hsq : ‖uvec θ‖ ^ 2 = 1 := by
    rw [norm_plane_sq, uvec, pt_apply_zero, pt_apply_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (uvec θ)]

private lemma uvec_add_pi (θ : ℝ) : uvec (θ + Real.pi) = -uvec θ := by
  apply plane_ext
  · simp [uvec, pt_apply_zero, Real.cos_add_pi]
  · simp [uvec, pt_apply_one, Real.sin_add_pi]

private lemma continuous_uvec : Continuous uvec := by
  unfold uvec pt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma lipschitz_uvec : LipschitzWith 1 uvec := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [NNReal.coe_one, one_mul]
  have hsq : dist (uvec a) (uvec b) ^ 2 = 4 * Real.sin ((b - a) / 2) ^ 2 := by
    rw [dist_plane_sq]
    simp only [uvec, pt_apply_zero, pt_apply_one]
    have hc : Real.cos a - Real.cos b = 2 * Real.sin ((a + b) / 2) * Real.sin ((b - a) / 2) := by
      have h1 := Real.cos_sub_cos a b
      have h2 : (a - b) / 2 = -((b - a) / 2) := by ring
      rw [h1, h2, Real.sin_neg]; ring
    have hs : Real.sin a - Real.sin b = -2 * Real.cos ((a + b) / 2) * Real.sin ((b - a) / 2) := by
      have h1 := Real.sin_sub_sin a b
      have h2 : (a - b) / 2 = -((b - a) / 2) := by ring
      rw [h1, h2, Real.sin_neg]; ring
    rw [hc, hs]
    have hcs := Real.sin_sq_add_cos_sq ((a + b) / 2)
    nlinarith
  have habs : |Real.sin ((b - a) / 2)| ≤ |(b - a) / 2| := Real.abs_sin_le_abs
  have hle : 4 * Real.sin ((b - a) / 2) ^ 2 ≤ (b - a) ^ 2 := by
    have h1 : Real.sin ((b - a) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := sq_le_sq.mpr habs
    linarith
  have hd : dist (uvec a) (uvec b) ^ 2 ≤ |a - b| ^ 2 := by
    rw [hsq, sq_abs]
    linarith
  rw [Real.dist_eq]
  nlinarith [dist_nonneg (x := uvec a) (y := uvec b), abs_nonneg (a - b)]

/- Linear and affine isometries of the plane -/

private def rotLM (α : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := pt (Real.cos α * v 0 - Real.sin α * v 1) (Real.sin α * v 0 + Real.cos α * v 1)
  map_add' u v := by apply plane_ext <;> simp [pt_apply_zero, pt_apply_one] <;> ring
  map_smul' r v := by apply plane_ext <;> simp [pt_apply_zero, pt_apply_one] <;> ring

private lemma rotLM_comp (α β : ℝ) (v : Plane) : rotLM α (rotLM β v) = rotLM (α + β) v := by
  apply plane_ext
  · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one,
      Real.cos_add, Real.sin_add]
    ring
  · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one,
      Real.cos_add, Real.sin_add]
    ring

private lemma rotLM_zero (v : Plane) : rotLM 0 v = v := by
  apply plane_ext <;> simp [rotLM, pt_apply_zero, pt_apply_one]

private lemma rotLM_two_pi (v : Plane) : rotLM (2 * Real.pi) v = v := by
  apply plane_ext <;> simp [rotLM, pt_apply_zero, pt_apply_one, Real.cos_two_pi, Real.sin_two_pi]

private lemma norm_rotLM (α : ℝ) (v : Plane) : ‖rotLM α v‖ = ‖v‖ := by
  have hsq : ‖rotLM α v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_plane_sq, norm_plane_sq]
    simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one]
    have hcs := Real.sin_sq_add_cos_sq α
    nlinarith
  nlinarith [norm_nonneg (rotLM α v), norm_nonneg v]

private def rotLin (α : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv := LinearEquiv.ofLinear (rotLM α) (rotLM (-α))
      (by ext v; rw [LinearMap.comp_apply, rotLM_comp, add_neg_cancel, rotLM_zero]; rfl)
      (by ext v; rw [LinearMap.comp_apply, rotLM_comp, neg_add_cancel, rotLM_zero]; rfl)
    norm_map' := norm_rotLM α }

private def affineIsom (c : Plane) (L : Plane ≃ₗᵢ[ℝ] Plane) : Plane ≃ᵢ Plane where
  toFun x := c + L (x - c)
  invFun x := c + L.symm (x - c)
  left_inv x := by simp
  right_inv x := by simp
  isometry_toFun := by
    intro x y
    change edist (c + L (x - c)) (c + L (y - c)) = edist x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (c + L (x - c)) - (c + L (y - c)) = L (x - y) := by
      calc (c + L (x - c)) - (c + L (y - c)) = L (x - c) - L (y - c) := by abel
        _ = L ((x - c) - (y - c)) := (map_sub L _ _).symm
        _ = L (x - y) := by congr 1; abel
    rw [hsub, L.norm_map]

private lemma affineIsom_convex (c : Plane) (L : Plane ≃ₗᵢ[ℝ] Plane) {Q : Set Plane}
    (hQ : Convex ℝ Q) : Convex ℝ (affineIsom c L '' Q) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hQ hx hy ha hb hab, ?_⟩
  change c + L ((a • x + b • y) - c) = a • (c + L (x - c)) + b • (c + L (y - c))
  have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
  have h1 : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a • c + b • c) := by rw [hc]
      _ = a • (x - c) + b • (y - c) := by module
  rw [h1, map_add, map_smul, map_smul, smul_add, smul_add]
  calc c + (a • L (x - c) + b • L (y - c))
      = (a • c + b • c) + (a • L (x - c) + b • L (y - c)) := by rw [hc]
    _ = a • c + a • L (x - c) + (b • c + b • L (y - c)) := by abel

private lemma volume_image_affineIsom (c : Plane) (L : Plane ≃ₗᵢ[ℝ] Plane) (Q : Set Plane) :
    volume (affineIsom c L '' Q) = volume Q := by
  let g := affineIsom c L.symm
  have hpre : affineIsom c L '' Q = g ⁻¹' Q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [g, affineIsom] using hx
    · intro hy
      exact ⟨g y, hy, by simp [g, affineIsom]⟩
  rw [hpre]
  have hmp : MeasurePreserving g volume volume := by
    have h1 : MeasurePreserving (fun x : Plane => x + (-c)) volume volume :=
      measurePreserving_add_right volume (-c)
    have h2 : MeasurePreserving L.symm volume volume := L.symm.measurePreserving
    have h3 : MeasurePreserving (fun x : Plane => c + x) volume volume :=
      measurePreserving_add_left volume c
    have hcomp := h3.comp (h2.comp h1)
    convert hcomp using 1
    ext x
    simp [g, affineIsom, sub_eq_add_neg]
  exact hmp.measure_preimage_emb g.toHomeomorph.measurableEmbedding Q

private lemma isom_image_interior (e : Plane ≃ᵢ Plane) (Q : Set Plane) :
    interior (e '' Q) = e '' interior Q :=
  (e.toHomeomorph.image_interior Q).symm

private lemma perimeter_image_isom (e : Plane ≃ᵢ Plane) (Q : Set Plane) :
    perimeter (e '' Q) = perimeter Q := by
  unfold perimeter
  have hf : frontier (e '' Q) = e '' frontier Q := e.toHomeomorph.image_frontier Q |>.symm
  rw [hf]
  exact e.hausdorffMeasure_image 1 (frontier Q)

private def transIsom (w : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.addLeft w

private lemma volume_image_trans (w : Plane) (Q : Set Plane) :
    volume (transIsom w '' Q) = volume Q := by
  have hpre : transIsom w '' Q = (fun x => (-w) + x) ⁻¹' Q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [transIsom] using hx
    · intro hy
      exact ⟨(-w) + y, hy, by simp [transIsom]⟩
  rw [hpre]
  have hmp : MeasurePreserving (fun x : Plane => (-w) + x) volume volume :=
    measurePreserving_add_left volume (-w)
  exact hmp.measure_preimage_emb (IsometryEquiv.addLeft (-w)).toHomeomorph.measurableEmbedding Q

private def rotMap (c : Plane) (α : ℝ) : Plane ≃ᵢ Plane := affineIsom c (rotLin α)

private lemma rotMap_apply (c : Plane) (α : ℝ) (x : Plane) :
    rotMap c α x = c + WithLp.toLp 2
      ![Real.cos α * (x - c) 0 - Real.sin α * (x - c) 1,
        Real.sin α * (x - c) 0 + Real.cos α * (x - c) 1] := rfl

private lemma rotMap_comp (c : Plane) (α β : ℝ) (x : Plane) :
    rotMap c α (rotMap c β x) = rotMap c (α + β) x := by
  change c + rotLM α ((c + rotLM β (x - c)) - c) = c + rotLM (α + β) (x - c)
  rw [add_sub_cancel_left, rotLM_comp]

private lemma rotMap_zero (c : Plane) (x : Plane) : rotMap c 0 x = x := by
  change c + rotLM 0 (x - c) = x
  rw [rotLM_zero]; abel

private lemma rotMap_iterate (c : Plane) (α : ℝ) :
    ∀ k : ℕ, ∀ x : Plane, (rotMap c α)^[k] x = rotMap c ((k : ℝ) * α) x
  | 0, x => by simp [rotMap_zero]
  | k + 1, x => by
    rw [Function.iterate_succ_apply', rotMap_iterate c α k x, rotMap_comp]
    have hα : α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [hα]

private def reflLM (u : Plane) : Plane →ₗ[ℝ] Plane where
  toFun v := v - (2 * inner ℝ v u) • u
  map_add' x y := by
    rw [inner_add_left]
    module
  map_smul' r x := by
    rw [inner_smul_left, RCLike.conj_to_real]
    simp only [RingHom.id_apply]
    module

private lemma reflLM_self (u : Plane) (hu : ‖u‖ = 1) (v : Plane) :
    reflLM u (reflLM u v) = v := by
  have hu2 : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [reflLM, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left, hu2]
  simp only [RCLike.conj_to_real, mul_one]
  module

private lemma norm_reflLM (u : Plane) (hu : ‖u‖ = 1) (v : Plane) : ‖reflLM u v‖ = ‖v‖ := by
  have hu2 : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hsq : ‖reflLM u v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [reflLM, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, real_inner_comm u v, hu2, RCLike.conj_to_real]
    ring
  nlinarith [norm_nonneg (reflLM u v), norm_nonneg v]

private def reflLin (u : Plane) (hu : ‖u‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv := LinearEquiv.ofLinear (reflLM u) (reflLM u)
      (LinearMap.ext fun v => reflLM_self u hu v)
      (LinearMap.ext fun v => reflLM_self u hu v)
    norm_map' := norm_reflLM u hu }

private def reflMap (c u : Plane) (hu : ‖u‖ = 1) : Plane ≃ᵢ Plane := affineIsom c (reflLin u hu)

private lemma reflMap_apply (c u : Plane) (hu : ‖u‖ = 1) (x : Plane) :
    reflMap c u hu x = x - (2 * inner ℝ (x - c) u) • u := by
  change c + ((x - c) - (2 * inner ℝ (x - c) u) • u) = x - (2 * inner ℝ (x - c) u) • u
  abel

/- Volume of a line in Plane is zero -/

private def toProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma mp_toProd : MeasurePreserving toProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_vert_line (t : ℝ) : volume {y : Plane | y 0 = t} = 0 := by
  have hpre : {y : Plane | y 0 = t} = toProd ⁻¹' ({t} ×ˢ Set.univ) := by
    ext y; simp [toProd]
  rw [hpre, mp_toProd.measure_preimage_emb toProd.measurableEmbedding, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_line_zero (u : Plane) (hu : ‖u‖ = 1) (t : ℝ) :
    volume {x : Plane | inner ℝ x u = t} = 0 := by
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := fun v => pt (u 0 * v 0 + u 1 * v 1) (-u 1 * v 0 + u 0 * v 1)
      map_add' := fun x y => by apply plane_ext <;> simp [pt_apply_zero, pt_apply_one] <;> ring
      map_smul' := fun r x => by apply plane_ext <;> simp [pt_apply_zero, pt_apply_one] <;> ring }
  let Linv : Plane →ₗ[ℝ] Plane :=
    { toFun := fun v => pt (u 0 * v 0 - u 1 * v 1) (u 1 * v 0 + u 0 * v 1)
      map_add' := fun x y => by apply plane_ext <;> simp [pt_apply_zero, pt_apply_one] <;> ring
      map_smul' := fun r x => by apply plane_ext <;> simp [pt_apply_zero, pt_apply_one] <;> ring }
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_plane_sq u; rw [hu, one_pow] at this; linarith
  have hLI : LinearMap.comp L Linv = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    apply plane_ext
    · change u 0 * (u 0 * v 0 - u 1 * v 1) + u 1 * (u 1 * v 0 + u 0 * v 1) = v 0
      calc u 0 * (u 0 * v 0 - u 1 * v 1) + u 1 * (u 1 * v 0 + u 0 * v 1)
          = (u 0 ^ 2 + u 1 ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hu2, one_mul]
    · change -u 1 * (u 0 * v 0 - u 1 * v 1) + u 0 * (u 1 * v 0 + u 0 * v 1) = v 1
      calc -u 1 * (u 0 * v 0 - u 1 * v 1) + u 0 * (u 1 * v 0 + u 0 * v 1)
          = (u 0 ^ 2 + u 1 ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hu2, one_mul]
  have hIL : LinearMap.comp Linv L = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    apply plane_ext
    · change u 0 * (u 0 * v 0 + u 1 * v 1) - u 1 * (-u 1 * v 0 + u 0 * v 1) = v 0
      calc u 0 * (u 0 * v 0 + u 1 * v 1) - u 1 * (-u 1 * v 0 + u 0 * v 1)
          = (u 0 ^ 2 + u 1 ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hu2, one_mul]
    · change u 1 * (u 0 * v 0 + u 1 * v 1) + u 0 * (-u 1 * v 0 + u 0 * v 1) = v 1
      calc u 1 * (u 0 * v 0 + u 1 * v 1) + u 0 * (-u 1 * v 0 + u 0 * v 1)
          = (u 0 ^ 2 + u 1 ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hu2, one_mul]
  have hnorm : ∀ v, ‖L v‖ = ‖v‖ := by
    intro v
    have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_plane_sq, norm_plane_sq]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one]
      nlinarith
    nlinarith [norm_nonneg (L v), norm_nonneg v]
  let e : Plane ≃ₗᵢ[ℝ] Plane :=
    { toLinearEquiv := LinearEquiv.ofLinear L Linv hLI hIL, norm_map' := hnorm }
  have hpre : {x : Plane | inner ℝ x u = t} = e ⁻¹' {y : Plane | y 0 = t} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, inner_plane]
    change x 0 * u 0 + x 1 * u 1 = t ↔ u 0 * x 0 + u 1 * x 1 = t
    constructor <;> intro h <;> linarith
  rw [hpre, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding,
    volume_vert_line]

/- Universal Half-Plane Fair Bisection Lemma for compact convex bodies -/

private lemma convex_openSegment_mem_interior {P : Set Plane} (hconv : Convex ℝ P)
    {q z : Plane} (hq : q ∈ interior P) (hz : z ∈ P) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • q + t • z ∈ interior P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq ⊢
  obtain ⟨ε, hε, hball⟩ := hq
  refine ⟨(1 - t) * ε, mul_pos (sub_pos.mpr ht1) hε, ?_⟩
  intro y hy
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let w : Plane := q + (1 - t)⁻¹ • (y - ((1 - t) • q + t • z))
  have hw_ball : w ∈ ball q ε := by
    rw [mem_ball, dist_eq_norm]
    have hsub : w - q = (1 - t)⁻¹ • (y - ((1 - t) • q + t • z)) := by simp [w]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t)]
    have hy' : ‖y - ((1 - t) • q + t • z)‖ < (1 - t) * ε := by
      simpa [mem_ball, dist_eq_norm] using hy
    calc (1 - t)⁻¹ * ‖y - ((1 - t) • q + t • z)‖
        < (1 - t)⁻¹ * ((1 - t) * ε) := mul_lt_mul_of_pos_left hy' (inv_pos.mpr h1t)
      _ = ε := inv_mul_cancel_left₀ h1t.ne' ε
  have hy_eq : (1 - t) • w + t • z = y := by
    dsimp [w]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [← hy_eq]
  exact hconv (hball hw_ball) hz h1t.le ht0 (sub_add_cancel 1 t)

private lemma closure_interior_eq_of_convex {P : Set Plane} (hcomp : IsCompact P)
    (hconv : Convex ℝ P) (hne : (interior P).Nonempty) : closure (interior P) = P := by
  apply Subset.antisymm (closure_minimal interior_subset hcomp.isClosed)
  obtain ⟨x₀, hx₀⟩ := hne
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := ‖z - x₀‖
  let t : ℝ := min (1 / 2) (ε / (2 * (d + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t • x₀ + (1 - t) • z, ?_, ?_⟩
  · have hmem := convex_openSegment_mem_interior hconv hx₀ hz (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t < 1)
    have h1 : 1 - (1 - t) = t := by ring
    rwa [h1] at hmem
  · rw [dist_eq_norm]
    have hsub : z - (t • x₀ + (1 - t) • z) = t • (z - x₀) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    have htd : t ≤ ε / (2 * (d + 1)) := min_le_right _ _
    have hd : d < d + 1 := lt_add_one d
    have h1 : t * d ≤ ε / (2 * (d + 1)) * (d + 1) :=
      mul_le_mul htd hd.le (norm_nonneg _) (by positivity)
    have h2 : ε / (2 * (d + 1)) * (d + 1) = ε / 2 := by
      have hpos : (d + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    linarith

private lemma hausdorff_frontier_lt_top {P : Set Plane} (hcomp : IsCompact P)
    (hconv : Convex ℝ P) (hne : (interior P).Nonempty) :
    Measure.hausdorffMeasure 1 (frontier P) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hclosedBall : closedBall x₀ (r / 2) ⊆ P :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans (hball.trans interior_subset)
  let r0 : ℝ := r / 2
  have hr0 : 0 < r0 := by dsimp [r0]; linarith
  obtain ⟨R0, hR0⟩ := hcomp.isBounded.subset_closedBall x₀
  let R : ℝ := max R0 r0
  have hR_pos : 0 < R := lt_of_lt_of_le hr0 (le_max_right _ _)
  have hP_sub : P ⊆ closedBall x₀ R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  let Sray (w : Plane) : Set ℝ := {s : ℝ | 0 ≤ s ∧ x₀ + s • w ∈ P}
  let ρ (w : Plane) : ℝ := sSup (Sray w)
  have hSray_bdd (w : Plane) (hw : ‖w‖ = 1) : BddAbove (Sray w) := by
    refine ⟨R, fun s hs => ?_⟩
    have hmem : x₀ + s • w ∈ closedBall x₀ R := hP_sub hs.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hs.1] at hmem
    exact hmem
  have hSray_r0 (w : Plane) (hw : ‖w‖ = 1) : r0 ∈ Sray w := by
    refine ⟨hr0.le, hclosedBall ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
      Real.norm_eq_abs, abs_of_pos hr0]
  have hSray_closed (w : Plane) : IsClosed (Sray w) :=
    isClosed_Ici.inter (hcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hρ_ge (w : Plane) (hw : ‖w‖ = 1) : r0 ≤ ρ w :=
    le_csSup (hSray_bdd w hw) (hSray_r0 w hw)
  have hρ_le (w : Plane) (hw : ‖w‖ = 1) : ρ w ≤ R :=
    csSup_le ⟨r0, hSray_r0 w hw⟩ fun s hs => by
      have hmem : x₀ + s • w ∈ closedBall x₀ R := hP_sub hs.2
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hs.1] at hmem
      exact hmem
  have hρ_mem (w : Plane) (hw : ‖w‖ = 1) : x₀ + ρ w • w ∈ P :=
    ((hSray_closed w).csSup_mem ⟨r0, hSray_r0 w hw⟩ (hSray_bdd w hw)).2
  -- Lipschitz bound on ρ over unit vectors
  have hρ_lip (w₁ w₂ : Plane) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) :
      |ρ w₁ - ρ w₂| ≤ (R ^ 2 / r0) * dist w₁ w₂ := by
    have h1 (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
        ρ u - ρ v ≤ (R ^ 2 / r0) * dist u v := by
      let d := dist u v
      have hd0 : 0 ≤ d := dist_nonneg
      have hρu_pos : 0 < ρ u := lt_of_lt_of_le hr0 (hρ_ge u hu)
      have hρu_le : ρ u ≤ R := hρ_le u hu
      let t : ℝ := ρ u * d / (r0 + ρ u * d)
      have hden : 0 < r0 + ρ u * d := by nlinarith
      have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hρu_pos.le hd0) hden.le
      have ht1 : t < 1 := by
        dsimp [t]; rw [div_lt_one hden]; linarith
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hmem : (1 - t) * ρ u ∈ Sray v := by
        refine ⟨mul_nonneg h1mt_pos.le hρu_pos.le, ?_⟩
        by_cases hd : d = 0
        · have huv : u = v := dist_eq_zero.mp hd
          have ht_zero : t = 0 := by simp [t, hd]
          rw [ht_zero, sub_zero, one_mul, ← huv]
          exact hρ_mem u hu
        · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
          have ht_pos : 0 < t := div_pos (mul_pos hρu_pos hd_pos) hden
          let q : Plane := x₀ + (((1 - t) / t) * ρ u) • (v - u)
          have hq_mem : q ∈ P := by
            apply hclosedBall
            rw [mem_closedBall, dist_eq_norm]
            have hsub : q - x₀ = (((1 - t) / t) * ρ u) • (v - u) := by simp [q]
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (div_pos h1mt_pos ht_pos) hρu_pos)]
            have hvu : ‖v - u‖ = d := by rw [← dist_eq_norm, dist_comm]
            rw [hvu]
            have hcalc : ((1 - t) / t) * ρ u * d = r0 := by
              have h1mt : 1 - t = r0 / (r0 + ρ u * d) := by
                dsimp [t]; rw [one_sub_div hden.ne']; ring
              rw [h1mt]
              dsimp [t]
              rw [div_div_div_cancel_right₀ hden.ne', mul_assoc, div_mul_cancel₀ _ (mul_pos hρu_pos hd_pos).ne']
            exact le_of_eq hcalc
          have hcomb : x₀ + ((1 - t) * ρ u) • v = (1 - t) • (x₀ + ρ u • u) + t • q := by
            dsimp [q]
            rw [smul_add, smul_add, smul_smul, smul_smul]
            have hmul : t * ((1 - t) / t * ρ u) = (1 - t) * ρ u := by
              field_simp [ht_pos.ne']
            rw [hmul]
            module
          rw [hcomb]
          exact hconv (hρ_mem u hu) hq_mem h1mt_pos.le ht0 (sub_add_cancel 1 t)
      have hle : (1 - t) * ρ u ≤ ρ v := le_csSup (hSray_bdd v hv) hmem
      have ht_le : t ≤ (ρ u / r0) * d := by
        dsimp [t]
        rw [div_le_iff₀ hden]
        have : (ρ u / r0) * d * (r0 + ρ u * d) = ρ u * d + (ρ u * d) ^ 2 / r0 := by
          field_simp [hr0.ne']
        rw [this]
        have : 0 ≤ (ρ u * d) ^ 2 / r0 := by positivity
        linarith
      calc ρ u - ρ v ≤ t * ρ u := by linarith
        _ ≤ ((ρ u / r0) * d) * ρ u := mul_le_mul_of_nonneg_right ht_le hρu_pos.le
        _ = (ρ u ^ 2 / r0) * d := by ring
        _ ≤ (R ^ 2 / r0) * d := by
          apply mul_le_mul_of_nonneg_right _ hd0
          exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hρu_le) hr0.le
    exact abs_le.mpr ⟨by have := h1 w₂ w₁ hw₂ hw₁; rw [dist_comm] at this; linarith,
      h1 w₁ w₂ hw₁ hw₂⟩
  -- Parameterize frontier P by Φ(φ) = x₀ + ρ(uvec φ) • uvec φ
  let Φ : ℝ → Plane := fun φ => x₀ + ρ (uvec φ) • uvec φ
  have hsub_front : frontier P ⊆ Φ '' Icc 0 (2 * Real.pi) := by
    intro p hp
    have hpP : p ∈ P := hcomp.isClosed.closure_eq ▸ hp.1
    have hpNotInt : p ∉ interior P := hp.2
    have hpne : p ≠ x₀ := fun h => hpNotInt (h ▸ hx₀)
    let d : ℝ := ‖p - x₀‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
    let w : Plane := d⁻¹ • (p - x₀)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := norm_plane_sq w; rw [hw_norm, one_pow] at this; linarith
    have hw0_le : -1 ≤ w 0 := by nlinarith [sq_nonneg (w 1)]
    have hw0_ge : w 0 ≤ 1 := by nlinarith [sq_nonneg (w 1)]
    let α := Real.arccos (w 0)
    let φ : ℝ := if 0 ≤ w 1 then α else 2 * Real.pi - α
    have hφ_mem : φ ∈ Icc 0 (2 * Real.pi) := by
      have h1 : 0 ≤ α := Real.arccos_nonneg _
      have h2 : α ≤ Real.pi := Real.arccos_le_pi _
      dsimp [φ]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have huvec_eq : uvec φ = w := by
      have hcos : Real.cos α = w 0 := Real.cos_arccos hw0_le hw0_ge
      have hsin_sq : Real.sin α ^ 2 = w 1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq α; rw [hcos] at this; linarith
      have hsin_nn : 0 ≤ Real.sin α :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      apply plane_ext
      · simp only [uvec, pt_apply_zero, φ]
        split_ifs
        · exact hcos
        · rw [Real.cos_two_pi_sub, hcos]
      · simp only [uvec, pt_apply_one, φ]
        split_ifs with hw1
        · nlinarith [sq_nonneg (Real.sin α - w 1)]
        · rw [Real.sin_two_pi_sub]; nlinarith [sq_nonneg (Real.sin α + w 1)]
    have hd_eq : d = ρ w := by
      have hmem : d ∈ Sray w := by
        refine ⟨hd_pos.le, ?_⟩
        have : x₀ + d • w = p := by
          dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]; abel
        rwa [this]
      have hle : d ≤ ρ w := le_csSup (hSray_bdd w hw_norm) hmem
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · exfalso
        have hρ_pos : 0 < ρ w := lt_of_lt_of_le hr0 (hρ_ge w hw_norm)
        have ht0 : 0 ≤ d / ρ w := div_nonneg hd_pos.le hρ_pos.le
        have ht1 : d / ρ w < 1 := (div_lt_one hρ_pos).mpr hlt
        have hp_int := convex_openSegment_mem_interior hconv hx₀ (hρ_mem w hw_norm) ht0 ht1
        have hp_eq : (1 - d / ρ w) • x₀ + (d / ρ w) • (x₀ + ρ w • w) = p := by
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hρ_pos.ne']
          have hdw : d • w = p - x₀ := by
            dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
          rw [hdw]
          module
        rw [hp_eq] at hp_int
        exact hpNotInt hp_int
    refine ⟨φ, hφ_mem, ?_⟩
    dsimp [Φ]
    rw [huvec_eq, ← hd_eq]
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    abel
  -- Φ is Lipschitz on ℝ
  let K : NNReal := ⟨R ^ 2 / r0 + R, by positivity⟩
  have hΦ_lip : LipschitzWith K Φ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    change dist (x₀ + ρ (uvec a) • uvec a) (x₀ + ρ (uvec b) • uvec b) ≤ (R ^ 2 / r0 + R) * dist a b
    rw [dist_eq_norm]
    have hsub : (x₀ + ρ (uvec a) • uvec a) - (x₀ + ρ (uvec b) • uvec b) =
        (ρ (uvec a) - ρ (uvec b)) • uvec a + ρ (uvec b) • (uvec a - uvec b) := by module
    rw [hsub]
    have htri := norm_add_le ((ρ (uvec a) - ρ (uvec b)) • uvec a) (ρ (uvec b) • (uvec a - uvec b))
    rw [norm_smul, norm_smul, norm_uvec, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have hρb_nn : 0 ≤ ρ (uvec b) := hr0.le.trans (hρ_ge _ (norm_uvec b))
    have hρb_le : ρ (uvec b) ≤ R := hρ_le _ (norm_uvec b)
    rw [abs_of_nonneg hρb_nn] at htri
    have h1 := hρ_lip (uvec a) (uvec b) (norm_uvec a) (norm_uvec b)
    have h2 : dist (uvec a) (uvec b) ≤ dist a b := by
      have := lipschitz_uvec.dist_le_mul a b
      simpa using this
    have h3 : ‖uvec a - uvec b‖ = dist (uvec a) (uvec b) := (dist_eq_norm _ _).symm
    rw [h3] at htri
    calc ‖(ρ (uvec a) - ρ (uvec b)) • uvec a + ρ (uvec b) • (uvec a - uvec b)‖
        ≤ |ρ (uvec a) - ρ (uvec b)| + ρ (uvec b) * dist (uvec a) (uvec b) := htri
      _ ≤ (R ^ 2 / r0) * dist (uvec a) (uvec b) + R * dist (uvec a) (uvec b) := by
          gcongr
      _ = (R ^ 2 / r0 + R) * dist (uvec a) (uvec b) := by ring
      _ ≤ (R ^ 2 / r0 + R) * dist a b := by
          apply mul_le_mul_of_nonneg_left h2; positivity
  have himg := hΦ_lip.hausdorffMeasure_image_le (d := 1) zero_le_one (Icc 0 (2 * Real.pi))
  have hreal : Measure.hausdorffMeasure 1 (Icc (0 : ℝ) (2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
  calc Measure.hausdorffMeasure 1 (frontier P)
      ≤ Measure.hausdorffMeasure 1 (Φ '' Icc 0 (2 * Real.pi)) := measure_mono hsub_front
    _ ≤ (K : ℝ≥0∞) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (Icc (0 : ℝ) (2 * Real.pi)) := himg
    _ = (K : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by rw [ENNReal.rpow_one, hreal]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

private lemma frontier_inter_line_hausdorff_zero {P : Set Plane} (hcomp : IsCompact P)
    (hconv : Convex ℝ P) {u : Plane} (hu : ‖u‖ = 1) {t : ℝ}
    (hhit : ∃ q ∈ interior P, inner ℝ q u = t) :
    Measure.hausdorffMeasure 1 (frontier P ∩ {x : Plane | inner ℝ x u = t}) = 0 := by
  obtain ⟨q, hq_int, hq_line⟩ := hhit
  let v : Plane := pt (-u 1) (u 0)
  have hv_norm : ‖v‖ = 1 := by
    have h1 := norm_plane_sq u
    have h2 := norm_plane_sq v
    rw [hu, one_pow] at h1
    simp only [v, pt_apply_zero, pt_apply_one, neg_sq] at h2
    nlinarith [norm_nonneg v]
  have huv : inner ℝ v u = 0 := by
    rw [inner_plane]; simp [v, pt_apply_zero, pt_apply_one]; ring
  have hdecomp : ∀ x : Plane, inner ℝ x u = t → x = q + (inner ℝ (x - q) v) • v := by
    intro x hx
    have hxu : inner ℝ (x - q) u = 0 := by rw [inner_sub_left, hx, hq_line, sub_self]
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := norm_plane_sq u; rw [hu, one_pow] at this; linarith
    rw [inner_plane] at hxu
    simp only [PiLp.sub_apply] at hxu
    apply plane_ext
    · simp only [inner_plane, v, pt_apply_zero, pt_apply_one, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      calc x 0 = q 0 + (x 0 - q 0) * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2]; ring
        _ = q 0 + ((x 0 - q 0) * u 0 + (x 1 - q 1) * u 1) * u 0 +
            ((x 0 - q 0) * -u 1 + (x 1 - q 1) * u 0) * -u 1 := by ring
        _ = q 0 + ((x 0 - q 0) * -u 1 + (x 1 - q 1) * u 0) * -u 1 := by rw [hxu]; ring
    · simp only [inner_plane, v, pt_apply_zero, pt_apply_one, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      calc x 1 = q 1 + (x 1 - q 1) * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2]; ring
        _ = q 1 + ((x 0 - q 0) * u 0 + (x 1 - q 1) * u 1) * u 1 +
            ((x 0 - q 0) * -u 1 + (x 1 - q 1) * u 0) * u 0 := by ring
        _ = q 1 + ((x 0 - q 0) * -u 1 + (x 1 - q 1) * u 0) * u 0 := by rw [hxu]; ring
  let Apos : Set Plane := {x | x ∈ frontier P ∩ {y | inner ℝ y u = t} ∧ 0 < inner ℝ (x - q) v}
  let Aneg : Set Plane := {x | x ∈ frontier P ∩ {y | inner ℝ y u = t} ∧ inner ℝ (x - q) v < 0}
  have hpos_sub : Apos.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    set s₁ := inner ℝ (x₁ - q) v
    set s₂ := inner ℝ (x₂ - q) v
    have hx₁_eq : x₁ = q + s₁ • v := hdecomp x₁ hx₁.1.2
    have hx₂_eq : x₂ = q + s₂ • v := hdecomp x₂ hx₂.1.2
    have hs_eq : s₁ = s₂ := by
      rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
      · exfalso
        have hmem := convex_openSegment_mem_interior hconv hq_int
          (hcomp.isClosed.closure_eq ▸ hx₂.1.1.1)
          (div_nonneg hx₁.2.le hx₂.2.le) ((div_lt_one hx₂.2).mpr hlt)
        have hcomb : (1 - s₁ / s₂) • q + (s₁ / s₂) • x₂ = x₁ := by
          rw [hx₂_eq, hx₁_eq, smul_add, smul_smul, div_mul_cancel₀ _ hx₂.2.ne']
          module
        rw [hcomb] at hmem
        exact hx₁.1.1.2 hmem
      · exact heq
      · exfalso
        have hmem := convex_openSegment_mem_interior hconv hq_int
          (hcomp.isClosed.closure_eq ▸ hx₁.1.1.1)
          (div_nonneg hx₂.2.le hx₁.2.le) ((div_lt_one hx₁.2).mpr hgt)
        have hcomb : (1 - s₂ / s₁) • q + (s₂ / s₁) • x₁ = x₂ := by
          rw [hx₁_eq, hx₂_eq, smul_add, smul_smul, div_mul_cancel₀ _ hx₁.2.ne']
          module
        rw [hcomb] at hmem
        exact hx₂.1.1.2 hmem
    rw [hx₁_eq, hx₂_eq, hs_eq]
  have hneg_sub : Aneg.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    set s₁ := inner ℝ (x₁ - q) v
    set s₂ := inner ℝ (x₂ - q) v
    have hx₁_eq : x₁ = q + s₁ • v := hdecomp x₁ hx₁.1.2
    have hx₂_eq : x₂ = q + s₂ • v := hdecomp x₂ hx₂.1.2
    have hs_eq : s₁ = s₂ := by
      rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
      · exfalso
        have ht0 : 0 ≤ s₂ / s₁ := div_nonneg_of_nonpos hx₂.2.le hx₁.2.le
        have ht1 : s₂ / s₁ < 1 := by
          rw [div_lt_one_of_neg hx₁.2]; exact hlt
        have hmem := convex_openSegment_mem_interior hconv hq_int
          (hcomp.isClosed.closure_eq ▸ hx₁.1.1.1) ht0 ht1
        have hcomb : (1 - s₂ / s₁) • q + (s₂ / s₁) • x₁ = x₂ := by
          rw [hx₁_eq, hx₂_eq, smul_add, smul_smul, div_mul_cancel₀ _ hx₁.2.ne]
          module
        rw [hcomb] at hmem
        exact hx₂.1.1.2 hmem
      · exact heq
      · exfalso
        have ht0 : 0 ≤ s₁ / s₂ := div_nonneg_of_nonpos hx₁.2.le hx₂.2.le
        have ht1 : s₁ / s₂ < 1 := by
          rw [div_lt_one_of_neg hx₂.2]; exact hgt
        have hmem := convex_openSegment_mem_interior hconv hq_int
          (hcomp.isClosed.closure_eq ▸ hx₂.1.1.1) ht0 ht1
        have hcomb : (1 - s₁ / s₂) • q + (s₁ / s₂) • x₂ = x₁ := by
          rw [hx₂_eq, hx₁_eq, smul_add, smul_smul, div_mul_cancel₀ _ hx₂.2.ne]
          module
        rw [hcomb] at hmem
        exact hx₁.1.1.2 hmem
    rw [hx₁_eq, hx₂_eq, hs_eq]
  have hcover : frontier P ∩ {x : Plane | inner ℝ x u = t} ⊆ Apos ∪ Aneg := by
    intro x hx
    rcases lt_trichotomy (inner ℝ (x - q) v) 0 with hlt | heq | hgt
    · exact Or.inr ⟨hx, hlt⟩
    · exfalso
      have hxq : x = q := by
        have := hdecomp x hx.2
        rw [heq, zero_smul, add_zero] at this
        exact this
      exact hx.1.2 (hxq ▸ hq_int)
    · exact Or.inl ⟨hx, hgt⟩
  have hsub_zero (S : Set Plane) (hS : S.Subsingleton) : Measure.hausdorffMeasure 1 S = 0 := by
    haveI := Measure.nullSingletonClass_hausdorff Plane zero_lt_one
    rcases hS.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
    · exact measure_empty
    · exact measure_singleton a
  exact measure_mono_null hcover (measure_union_null (hsub_zero Apos hpos_sub) (hsub_zero Aneg hneg_sub))

private lemma fair_bisection {P : Set Plane} (hcomp : IsCompact P)
    (hconv : Convex ℝ P) (hne : (interior P).Nonempty) :
    ∃ Q₀ Q₁ : Set Plane,
      IsCompact Q₀ ∧ Convex ℝ Q₀ ∧ IsCompact Q₁ ∧ Convex ℝ Q₁ ∧
      Disjoint (interior Q₀) (interior Q₁) ∧ Q₀ ∪ Q₁ = P ∧
      volume Q₀ = volume Q₁ ∧ perimeter Q₀ = perimeter Q₁ := by
  have hvol_pos : 0 < (volume P).toReal :=
    ENNReal.toReal_pos (ne_of_gt (Measure.measure_pos_of_nonempty_interior volume hne))
      hcomp.measure_lt_top.ne
  have hvol_fin : volume P ≠ ⊤ := hcomp.measure_lt_top.ne
  let Hle (u : Plane) (t : ℝ) : Set Plane := {x | inner ℝ x u ≤ t}
  let Hge (u : Plane) (t : ℝ) : Set Plane := {x | t ≤ inner ℝ x u}
  let Hlt (u : Plane) (t : ℝ) : Set Plane := {x | inner ℝ x u < t}
  let Hgt (u : Plane) (t : ℝ) : Set Plane := {x | t < inner ℝ x u}
  let L (u : Plane) (t : ℝ) : Set Plane := {x | inner ℝ x u = t}
  let V (θ t : ℝ) : ℝ := (volume (P ∩ Hle (uvec θ) t)).toReal
  have hP_meas : MeasurableSet P := hcomp.isClosed.measurableSet
  -- Continuous dependence of V(θ, t) on (θ, t)
  have hV_cont : Continuous (fun p : ℝ × ℝ => V p.1 p.2) := by
    rw [continuous_iff_seqContinuous]
    intro seq p0 hseq
    let μP : Measure Plane := volume.restrict P
    haveI : IsFiniteMeasure μP := ⟨by rw [Measure.restrict_apply_univ]; exact hcomp.measure_lt_top⟩
    have hV_eq (θ t : ℝ) : V θ t =
        ∫ x, (Hle (uvec θ) t).indicator (1 : Plane → ℝ) x ∂μP := by
      have hmeas : MeasurableSet (Hle (uvec θ) t) :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const |>.measurableSet
      rw [integral_indicator_one hmeas, Measure.real, Measure.restrict_apply hmeas, inter_comm]
    simp_rw [hV_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro k
      have hmeas : MeasurableSet (Hle (uvec (seq k).1) (seq k).2) :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const |>.measurableSet
      exact (aestronglyMeasurable_const).indicator hmeas
    · intro k
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ Hle (uvec (seq k).1) (seq k).2 <;> simp [hx]
    · have hzero : μP (L (uvec p0.1) p0.2) = 0 := by
        have hLmeas : MeasurableSet (L (uvec p0.1) p0.2) :=
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
        dsimp [μP]
        rw [Measure.restrict_apply hLmeas]
        exact measure_mono_null inter_subset_left (volume_line_zero (uvec p0.1) (norm_uvec p0.1) p0.2)
      filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
      have hxne : inner ℝ x (uvec p0.1) ≠ p0.2 := hx
      have htend : Tendsto (fun k => inner ℝ x (uvec (seq k).1) - (seq k).2) atTop
          (𝓝 (inner ℝ x (uvec p0.1) - p0.2)) :=
        ((continuous_const.inner continuous_uvec).continuousAt.tendsto.comp
          (continuous_fst.continuousAt.tendsto.comp hseq)).sub
          (continuous_snd.continuousAt.tendsto.comp hseq)
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · have hev : ∀ᶠ k in atTop, x ∈ Hle (uvec (seq k).1) (seq k).2 := by
          filter_upwards [htend.eventually (gt_mem_nhds (sub_neg.mpr hlt))] with k hk
          change inner ℝ x (uvec (seq k).1) ≤ (seq k).2; linarith
        have hval : (Hle (uvec p0.1) p0.2).indicator (1 : Plane → ℝ) x = 1 :=
          indicator_of_mem (show x ∈ Hle (uvec p0.1) p0.2 from hlt.le) (1 : Plane → ℝ)
        rw [hval]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        exact (indicator_of_mem hk (1 : Plane → ℝ)).symm
      · have hev : ∀ᶠ k in atTop, x ∉ Hle (uvec (seq k).1) (seq k).2 := by
          filter_upwards [htend.eventually (lt_mem_nhds (sub_pos.mpr hgt))] with k hk
          change ¬ (inner ℝ x (uvec (seq k).1) ≤ (seq k).2); linarith
        have hval : (Hle (uvec p0.1) p0.2).indicator (1 : Plane → ℝ) x = 0 :=
          indicator_of_notMem (show x ∉ Hle (uvec p0.1) p0.2 from not_le.mpr hgt) (1 : Plane → ℝ)
        rw [hval]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        exact (indicator_of_notMem hk (1 : Plane → ℝ)).symm
  -- Bounds and strict monotonicity of t ↦ V θ t
  have ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall x₀
  have hV_low (θ : ℝ) : V θ (inner ℝ x₀ (uvec θ) - (R + 1)) = 0 := by
    have hemp : P ∩ Hle (uvec θ) (inner ℝ x₀ (uvec θ) - (R + 1)) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hxP hxH
      have hdist : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR hxP
      have hcs : |inner ℝ (x - x₀) (uvec θ)| ≤ ‖x - x₀‖ * ‖uvec θ‖ := abs_real_inner_le_norm _ _
      rw [norm_uvec, mul_one, inner_sub_left] at hcs
      have := (abs_le.mp hcs).1
      change inner ℝ x (uvec θ) ≤ inner ℝ x₀ (uvec θ) - (R + 1) at hxH
      linarith
    simp [V, hemp]
  have hV_high (θ : ℝ) : V θ (inner ℝ x₀ (uvec θ) + (R + 1)) = (volume P).toReal := by
    have hsub : P ⊆ Hle (uvec θ) (inner ℝ x₀ (uvec θ) + (R + 1)) := by
      intro x hxP
      have hdist : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR hxP
      have hcs : |inner ℝ (x - x₀) (uvec θ)| ≤ ‖x - x₀‖ * ‖uvec θ‖ := abs_real_inner_le_norm _ _
      rw [norm_uvec, mul_one, inner_sub_left] at hcs
      have := (abs_le.mp hcs).2
      change inner ℝ x (uvec θ) ≤ inner ℝ x₀ (uvec θ) + (R + 1)
      linarith
    simp [V, inter_eq_left.mpr hsub]
  have hV_mono (θ : ℝ) : Monotone (V θ) := by
    intro t₁ t₂ hle
    refine ENNReal.toReal_mono (measure_mono inter_subset_left |>.trans_lt hcomp.measure_lt_top).ne ?_
    exact measure_mono (inter_subset_inter_right P fun x hx => le_trans hx hle)
  have hhit_of_mid (θ t : ℝ) (h1 : 0 < V θ t) (h2 : V θ t < (volume P).toReal) :
      ∃ q ∈ interior P, inner ℝ q (uvec θ) = t := by
    have hne1 : (interior P ∩ Hlt (uvec θ) t).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hge_int : interior P ⊆ Hge (uvec θ) t := by
        intro y hy
        change t ≤ inner ℝ y (uvec θ)
        by_contra hlt; push_neg at hlt
        have : y ∈ interior P ∩ Hlt (uvec θ) t := ⟨hy, hlt⟩
        rw [hemp] at this; exact this
      have hge_cl : IsClosed (Hge (uvec θ) t) :=
        isClosed_le continuous_const (continuous_id.inner continuous_const)
      have hge_P : P ⊆ Hge (uvec θ) t := by
        rw [← closure_interior_eq_of_convex hcomp hconv hne]
        exact closure_minimal hge_int hge_cl
      have hsubL : P ∩ Hle (uvec θ) t ⊆ L (uvec θ) t := fun x ⟨hxP, hxH⟩ =>
        le_antisymm hxH (hge_P hxP)
      have hz : volume (P ∩ Hle (uvec θ) t) = 0 :=
        measure_mono_null hsubL (volume_line_zero (uvec θ) (norm_uvec θ) t)
      simp [V, hz] at h1
    have hne2 : (interior P ∩ Hgt (uvec θ) t).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hle_int : interior P ⊆ Hle (uvec θ) t := by
        intro y hy
        change inner ℝ y (uvec θ) ≤ t
        by_contra hgt; push_neg at hgt
        have : y ∈ interior P ∩ Hgt (uvec θ) t := ⟨hy, hgt⟩
        rw [hemp] at this; exact this
      have hle_cl : IsClosed (Hle (uvec θ) t) :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      have hle_P : P ⊆ Hle (uvec θ) t := by
        rw [← closure_interior_eq_of_convex hcomp hconv hne]
        exact closure_minimal hle_int hle_cl
      have heq : P ∩ Hle (uvec θ) t = P := inter_eq_left.mpr hle_P
      simp [V, heq] at h2
    obtain ⟨p₁, hp₁_int, hp₁_lt⟩ := hne1
    obtain ⟨p₂, hp₂_int, hp₂_gt⟩ := hne2
    change inner ℝ p₁ (uvec θ) < t at hp₁_lt
    change t < inner ℝ p₂ (uvec θ) at hp₂_gt
    have hdiff : 0 < inner ℝ p₂ (uvec θ) - inner ℝ p₁ (uvec θ) := by linarith
    let s : ℝ := (t - inner ℝ p₁ (uvec θ)) / (inner ℝ p₂ (uvec θ) - inner ℝ p₁ (uvec θ))
    have hs0 : 0 < s := div_pos (by linarith) hdiff
    have hs1 : s < 1 := by dsimp [s]; rw [div_lt_one hdiff]; linarith
    refine ⟨(1 - s) • p₁ + s • p₂,
      convex_openSegment_mem_interior hconv hp₁_int (interior_subset hp₂_int) hs0.le hs1, ?_⟩
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    dsimp [s]; field_simp [hdiff.ne']; ring
  have hV_strict (θ t₁ t₂ : ℝ) (hlt : t₁ < t₂)
      (hhit : ∃ q ∈ interior P, inner ℝ q (uvec θ) = t₁ ∨ inner ℝ q (uvec θ) = t₂) :
      V θ t₁ < V θ t₂ := by
    obtain ⟨q, hq_int, hq_eq⟩ := hhit
    let strip : Set Plane := interior P ∩ (Hgt (uvec θ) t₁ ∩ Hlt (uvec θ) t₂)
    have hopen_strip : IsOpen strip :=
      isOpen_interior.inter ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const))
    have hne_strip : strip.Nonempty := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
      let δ : ℝ := min (ε / 2) ((t₂ - t₁) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      rcases hq_eq with heq | heq
      · refine ⟨q + δ • uvec θ, hball ?_, ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_uvec, mul_one,
            Real.norm_eq_abs, abs_of_pos hδ]
          exact (min_le_left _ _).trans_lt (by linarith)
        · change t₁ < inner ℝ (q + δ • uvec θ) (uvec θ)
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            norm_uvec, one_pow, mul_one, heq]; linarith
        · change inner ℝ (q + δ • uvec θ) (uvec θ) < t₂
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            norm_uvec, one_pow, mul_one, heq]
          have : δ ≤ (t₂ - t₁) / 2 := min_le_right _ _
          linarith
      · refine ⟨q - δ • uvec θ, hball ?_, ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have : q - δ • uvec θ - q = -(δ • uvec θ) := by abel
          rw [this, norm_neg, norm_smul, norm_uvec, mul_one, Real.norm_eq_abs, abs_of_pos hδ]
          exact (min_le_left _ _).trans_lt (by linarith)
        · change t₁ < inner ℝ (q - δ • uvec θ) (uvec θ)
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            norm_uvec, one_pow, mul_one, heq]
          have : δ ≤ (t₂ - t₁) / 2 := min_le_right _ _
          linarith
        · change inner ℝ (q - δ • uvec θ) (uvec θ) < t₂
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            norm_uvec, one_pow, mul_one, heq]; linarith
    have hstrip_pos : 0 < volume strip :=
      hopen_strip.measure_pos volume hne_strip
    have hdisj : Disjoint (P ∩ Hle (uvec θ) t₁) strip := by
      rw [disjoint_left]
      intro x hx1 hx2
      have h1 : inner ℝ x (uvec θ) ≤ t₁ := hx1.2
      have h2 : t₁ < inner ℝ x (uvec θ) := hx2.2.1
      linarith
    have hunion_sub : (P ∩ Hle (uvec θ) t₁) ∪ strip ⊆ P ∩ Hle (uvec θ) t₂ := by
      rintro x (⟨hxP, hx1⟩ | ⟨hxInt, _, hx2⟩)
      · exact ⟨hxP, le_trans hx1 hlt.le⟩
      · exact ⟨interior_subset hxInt, show inner ℝ x (uvec θ) ≤ t₂ from le_of_lt hx2⟩
    have hle_m : volume (P ∩ Hle (uvec θ) t₁) + volume strip ≤ volume (P ∩ Hle (uvec θ) t₂) := by
      rw [← measure_union hdisj hopen_strip.measurableSet]
      exact measure_mono hunion_sub
    have hfin1 : volume (P ∩ Hle (uvec θ) t₁) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hcomp.measure_lt_top).ne
    have hfin2 : volume (P ∩ Hle (uvec θ) t₂) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hcomp.measure_lt_top).ne
    have hlt_m : volume (P ∩ Hle (uvec θ) t₁) < volume (P ∩ Hle (uvec θ) t₂) :=
      lt_of_lt_of_le (ENNReal.lt_add_right hfin1 hstrip_pos.ne') hle_m
    exact (ENNReal.toReal_lt_toReal hfin1 hfin2).mpr hlt_m
  -- Existence and uniqueness of the area-halving threshold τ(θ)
  have hex_half (θ : ℝ) : ∃ t : ℝ, V θ t = (volume P).toReal / 2 := by
    let a := inner ℝ x₀ (uvec θ) - (R + 1)
    let b := inner ℝ x₀ (uvec θ) + (R + 1)
    have hab : a ≤ b := by
      have hR0 : 0 ≤ R := by
        have := hR (interior_subset hx₀)
        simpa [mem_closedBall, dist_self] using this
      dsimp [a, b]; linarith
    have hcont : ContinuousOn (V θ) (Icc a b) :=
      (hV_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hmem : (volume P).toReal / 2 ∈ Icc (V θ a) (V θ b) := by
      rw [hV_low θ, hV_high θ]; exact ⟨by linarith, by linarith⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont hmem
    exact ⟨t, ht⟩
  let τ (θ : ℝ) : ℝ := Classical.choose (hex_half θ)
  have hτ_eq (θ : ℝ) : V θ (τ θ) = (volume P).toReal / 2 := Classical.choose_spec (hex_half θ)
  have hτ_hit (θ : ℝ) : ∃ q ∈ interior P, inner ℝ q (uvec θ) = τ θ :=
    hhit_of_mid θ (τ θ) (by rw [hτ_eq]; linarith) (by rw [hτ_eq]; linarith)
  have hτ_unique (θ t : ℝ) (ht : V θ t = (volume P).toReal / 2) : t = τ θ := by
    rcases lt_trichotomy t (τ θ) with hlt | heq | hgt
    · exfalso
      have := hV_strict θ t (τ θ) hlt (by obtain ⟨q, hq1, hq2⟩ := hτ_hit θ; exact ⟨q, hq1, Or.inr hq2⟩)
      linarith [hτ_eq θ]
    · exact heq
    · exfalso
      have := hV_strict θ (τ θ) t hgt (by obtain ⟨q, hq1, hq2⟩ := hτ_hit θ; exact ⟨q, hq1, Or.inl hq2⟩)
      linarith [hτ_eq θ]
  -- Continuity of τ
  have hτ_cont : Continuous τ := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlt_lo : V θ₀ (τ θ₀ - ε / 2) < (volume P).toReal / 2 := by
      rw [← hτ_eq θ₀]
      exact hV_strict θ₀ (τ θ₀ - ε / 2) (τ θ₀) (by linarith)
        (by obtain ⟨q, hq1, hq2⟩ := hτ_hit θ₀; exact ⟨q, hq1, Or.inr hq2⟩)
    have hgt_hi : (volume P).toReal / 2 < V θ₀ (τ θ₀ + ε / 2) := by
      rw [← hτ_eq θ₀]
      exact hV_strict θ₀ (τ θ₀) (τ θ₀ + ε / 2) (by linarith)
        (by obtain ⟨q, hq1, hq2⟩ := hτ_hit θ₀; exact ⟨q, hq1, Or.inl hq2⟩)
    have hcont_lo : ContinuousAt (fun θ => V θ (τ θ₀ - ε / 2)) θ₀ :=
      (hV_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hcont_hi : ContinuousAt (fun θ => V θ (τ θ₀ + ε / 2)) θ₀ :=
      (hV_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hev1 := hcont_lo.eventually (gt_mem_nhds hlt_lo)
    have hev2 := hcont_hi.eventually (lt_mem_nhds hgt_hi)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hev1.and hev2)
    refine ⟨δ, hδ, fun θ hθ => ?_⟩
    obtain ⟨h1, h2⟩ := hball hθ
    have hlow : τ θ₀ - ε / 2 < τ θ := by
      by_contra hle; push_neg at hle
      have := hV_mono θ hle
      linarith [hτ_eq θ]
    have hhigh : τ θ < τ θ₀ + ε / 2 := by
      by_contra hle; push_neg at hle
      have := hV_mono θ hle
      linarith [hτ_eq θ]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Antisymmetry of τ and equal volumes
  have hvol_split (θ t : ℝ) :
      volume (P ∩ Hle (uvec θ) t) + volume (P ∩ Hge (uvec θ) t) = volume P := by
    have hmeas_ge : MeasurableSet (P ∩ Hge (uvec θ) t) :=
      hP_meas.inter (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hunion : (P ∩ Hle (uvec θ) t) ∪ (P ∩ Hge (uvec θ) t) = P := by
      ext x; simp only [mem_union, mem_inter_iff, Hle, Hge, mem_setOf_eq]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases le_total (inner ℝ x (uvec θ)) t with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hinter : (P ∩ Hle (uvec θ) t) ∩ (P ∩ Hge (uvec θ) t) ⊆ L (uvec θ) t := by
      intro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact le_antisymm h1 h2
    have hzero : volume ((P ∩ Hle (uvec θ) t) ∩ (P ∩ Hge (uvec θ) t)) = 0 :=
      measure_mono_null hinter (volume_line_zero (uvec θ) (norm_uvec θ) t)
    have hadd := measure_union_add_inter (μ := volume) (P ∩ Hle (uvec θ) t) hmeas_ge
    rw [hunion, hzero, add_zero] at hadd
    exact hadd.symm
  have hvol_eq_half (θ : ℝ) :
      volume (P ∩ Hle (uvec θ) (τ θ)) = volume (P ∩ Hge (uvec θ) (τ θ)) := by
    have h1 := hvol_split θ (τ θ)
    have hfin1 : volume (P ∩ Hle (uvec θ) (τ θ)) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hcomp.measure_lt_top).ne
    have hfin2 : volume (P ∩ Hge (uvec θ) (τ θ)) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt hcomp.measure_lt_top).ne
    have hreal : (volume (P ∩ Hle (uvec θ) (τ θ))).toReal +
        (volume (P ∩ Hge (uvec θ) (τ θ))).toReal = (volume P).toReal := by
      rw [← ENNReal.toReal_add hfin1 hfin2, h1]
    have heqR : (volume (P ∩ Hle (uvec θ) (τ θ))).toReal =
        (volume (P ∩ Hge (uvec θ) (τ θ))).toReal := by
      have := hτ_eq θ; dsimp [V] at this; linarith
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp heqR
  have hτ_pi (θ : ℝ) : τ (θ + Real.pi) = -τ θ := by
    symm
    apply hτ_unique (θ + Real.pi) (-τ θ)
    have heq_set : P ∩ Hle (uvec (θ + Real.pi)) (-τ θ) = P ∩ Hge (uvec θ) (τ θ) := by
      ext x; simp only [mem_inter_iff, Hle, Hge, mem_setOf_eq, uvec_add_pi, inner_neg_right,
        neg_le_neg_iff]
    dsimp [V]
    rw [heq_set, ← hvol_eq_half θ]
    exact hτ_eq θ
  -- Perimeter difference along the boundary
  let μF : Measure Plane := (Measure.hausdorffMeasure 1).restrict (frontier P)
  have hμF_fin : μF Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hausdorff_frontier_lt_top hcomp hconv hne
  haveI : IsFiniteMeasure μF := ⟨hμF_fin⟩
  let g (θ : ℝ) : ℝ :=
    (μF (Hlt (uvec θ) (τ θ))).toReal - (μF (Hgt (uvec θ) (τ θ))).toReal
  have hg_cont : Continuous g := by
    have hpart (s : Bool) : Continuous (fun θ =>
        (μF (if s then Hlt (uvec θ) (τ θ) else Hgt (uvec θ) (τ θ))).toReal) := by
      rw [continuous_iff_seqContinuous]
      intro seq θ₀ hseq
      have heq_int (θ : ℝ) :
          (μF (if s then Hlt (uvec θ) (τ θ) else Hgt (uvec θ) (τ θ))).toReal =
          ∫ x, (if s then Hlt (uvec θ) (τ θ) else Hgt (uvec θ) (τ θ)).indicator
            (1 : Plane → ℝ) x ∂μF := by
        have hmeas : MeasurableSet (if s then Hlt (uvec θ) (τ θ) else Hgt (uvec θ) (τ θ)) := by
          cases s
          · exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
          · exact (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
        rw [integral_indicator_one hmeas, Measure.real]
      simp_rw [heq_int]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro k
        have hmeas : MeasurableSet (if s then Hlt (uvec (seq k)) (τ (seq k))
            else Hgt (uvec (seq k)) (τ (seq k))) := by
          cases s
          · exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
          · exact (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
        exact aestronglyMeasurable_const.indicator hmeas
      · intro k
        exact ae_of_all _ fun x => by
          by_cases hx : x ∈ (if s then Hlt (uvec (seq k)) (τ (seq k))
              else Hgt (uvec (seq k)) (τ (seq k))) <;> simp [hx]
      · have hzero : μF (L (uvec θ₀) (τ θ₀)) = 0 := by
          have hLmeas : MeasurableSet (L (uvec θ₀) (τ θ₀)) :=
            (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
          dsimp [μF]
          rw [Measure.restrict_apply hLmeas, inter_comm]
          exact frontier_inter_line_hausdorff_zero hcomp hconv (norm_uvec θ₀) (hτ_hit θ₀)
        filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
        have hxne : inner ℝ x (uvec θ₀) ≠ τ θ₀ := hx
        have htend : Tendsto (fun k => inner ℝ x (uvec (seq k)) - τ (seq k)) atTop
            (𝓝 (inner ℝ x (uvec θ₀) - τ θ₀)) :=
          ((continuous_const.inner continuous_uvec).continuousAt.tendsto.comp hseq).sub
            (hτ_cont.continuousAt.tendsto.comp hseq)
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases lt_or_gt_of_ne hxne with hlt | hgt
          · have hev : ∀ᶠ k in atTop, x ∉ Hgt (uvec (seq k)) (τ (seq k)) := by
              filter_upwards [htend.eventually (gt_mem_nhds (sub_neg.mpr hlt))] with k hk
              change ¬ (τ (seq k) < inner ℝ x (uvec (seq k))); linarith
            rw [indicator_of_notMem (show x ∉ Hgt (uvec θ₀) (τ θ₀) from not_lt.mpr hlt.le) (1 : Plane → ℝ)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with k hk; exact (indicator_of_notMem hk (1 : Plane → ℝ)).symm
          · have hev : ∀ᶠ k in atTop, x ∈ Hgt (uvec (seq k)) (τ (seq k)) := by
              filter_upwards [htend.eventually (lt_mem_nhds (sub_pos.mpr hgt))] with k hk
              change τ (seq k) < inner ℝ x (uvec (seq k)); linarith
            rw [indicator_of_mem (show x ∈ Hgt (uvec θ₀) (τ θ₀) from hgt) (1 : Plane → ℝ)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with k hk; exact (indicator_of_mem hk (1 : Plane → ℝ)).symm
        · simp only [↓reduceIte]
          rcases lt_or_gt_of_ne hxne with hlt | hgt
          · have hev : ∀ᶠ k in atTop, x ∈ Hlt (uvec (seq k)) (τ (seq k)) := by
              filter_upwards [htend.eventually (gt_mem_nhds (sub_neg.mpr hlt))] with k hk
              change inner ℝ x (uvec (seq k)) < τ (seq k); linarith
            rw [indicator_of_mem (show x ∈ Hlt (uvec θ₀) (τ θ₀) from hlt) (1 : Plane → ℝ)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with k hk; exact (indicator_of_mem hk (1 : Plane → ℝ)).symm
          · have hev : ∀ᶠ k in atTop, x ∉ Hlt (uvec (seq k)) (τ (seq k)) := by
              filter_upwards [htend.eventually (lt_mem_nhds (sub_pos.mpr hgt))] with k hk
              change ¬ (inner ℝ x (uvec (seq k)) < τ (seq k)); linarith
            rw [indicator_of_notMem (show x ∉ Hlt (uvec θ₀) (τ θ₀) from not_lt.mpr hgt.le) (1 : Plane → ℝ)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with k hk; exact (indicator_of_notMem hk (1 : Plane → ℝ)).symm
    exact (hpart true).sub (hpart false)
  have hg_pi : g Real.pi = -g 0 := by
    have h1 : Hlt (uvec Real.pi) (τ Real.pi) = Hgt (uvec 0) (τ 0) := by
      have : Real.pi = 0 + Real.pi := by ring
      rw [this, uvec_add_pi, hτ_pi 0]
      ext x; simp [Hlt, Hgt, inner_neg_right]
    have h2 : Hgt (uvec Real.pi) (τ Real.pi) = Hlt (uvec 0) (τ 0) := by
      have : Real.pi = 0 + Real.pi := by ring
      rw [this, uvec_add_pi, hτ_pi 0]
      ext x; simp [Hlt, Hgt, inner_neg_right]
    dsimp [g]; rw [h1, h2]; ring
  obtain ⟨θ, _, hgθ⟩ : ∃ θ ∈ Icc 0 Real.pi, g θ = 0 := by
    rcases le_total (g 0) (g Real.pi) with hle | hle
    · exact intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hg_cont.continuousOn ⟨by linarith, by linarith⟩
  -- Construct Q₀ and Q₁ at this angle θ
  let Q₀ := P ∩ Hle (uvec θ) (τ θ)
  let Q₁ := P ∩ Hge (uvec θ) (τ θ)
  have hcl_le : IsClosed (Hle (uvec θ) (τ θ)) :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hcl_ge : IsClosed (Hge (uvec θ) (τ θ)) :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hconv_le : Convex ℝ (Hle (uvec θ) (τ θ)) := by
    intro x hx y hy a b ha hb hab
    change inner ℝ (a • x + b • y) (uvec θ) ≤ τ θ
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 : inner ℝ x (uvec θ) ≤ τ θ := hx
    have h2 : inner ℝ y (uvec θ) ≤ τ θ := hy
    have m1 := mul_le_mul_of_nonneg_left h1 ha
    have m2 := mul_le_mul_of_nonneg_left h2 hb
    have hab_τ : a * τ θ + b * τ θ = τ θ := by rw [← add_mul, hab, one_mul]
    linarith
  have hconv_ge : Convex ℝ (Hge (uvec θ) (τ θ)) := by
    intro x hx y hy a b ha hb hab
    change τ θ ≤ inner ℝ (a • x + b • y) (uvec θ)
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have h1 : τ θ ≤ inner ℝ x (uvec θ) := hx
    have h2 : τ θ ≤ inner ℝ y (uvec θ) := hy
    have m1 := mul_le_mul_of_nonneg_left h1 ha
    have m2 := mul_le_mul_of_nonneg_left h2 hb
    have hab_τ : a * τ θ + b * τ θ = τ θ := by rw [← add_mul, hab, one_mul]
    linarith
  have hint_le : interior (Hle (uvec θ) (τ θ)) = Hlt (uvec θ) (τ θ) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hmem : x + (ε / 2) • uvec θ ∈ Hle (uvec θ) (τ θ) :=
        interior_subset (hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_uvec, mul_one,
            Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2)]; linarith))
      change inner ℝ (x + (ε / 2) • uvec θ) (uvec θ) ≤ τ θ at hmem
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_uvec, one_pow, mul_one] at hmem
      change inner ℝ x (uvec θ) < τ θ; linarith
    · exact interior_maximal (fun x (hx : inner ℝ x (uvec θ) < τ θ) => le_of_lt hx)
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have hint_ge : interior (Hge (uvec θ) (τ θ)) = Hgt (uvec θ) (τ θ) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hmem : x - (ε / 2) • uvec θ ∈ Hge (uvec θ) (τ θ) :=
        interior_subset (hball (by
          rw [mem_ball, dist_eq_norm]
          have : x - (ε / 2) • uvec θ - x = -((ε / 2) • uvec θ) := by abel
          rw [this, norm_neg, norm_smul, norm_uvec, mul_one,
            Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2)]; linarith))
      change τ θ ≤ inner ℝ (x - (ε / 2) • uvec θ) (uvec θ) at hmem
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        norm_uvec, one_pow, mul_one] at hmem
      change τ θ < inner ℝ x (uvec θ); linarith
    · exact interior_maximal (fun x (hx : τ θ < inner ℝ x (uvec θ)) => le_of_lt hx)
        (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  have hint_Q₀ : interior Q₀ = interior P ∩ Hlt (uvec θ) (τ θ) := by
    rw [interior_inter, hint_le]
  have hint_Q₁ : interior Q₁ = interior P ∩ Hgt (uvec θ) (τ θ) := by
    rw [interior_inter, hint_ge]
  have hfront_Q₀ : frontier Q₀ = (frontier P ∩ Hlt (uvec θ) (τ θ)) ∪ (P ∩ L (uvec θ) (τ θ)) := by
    rw [frontier, (hcomp.isClosed.inter hcl_le).closure_eq, hint_Q₀]
    ext x
    simp only [mem_diff, mem_union, mem_inter_iff, frontier, hcomp.isClosed.closure_eq,
      Hle, Hlt, L, mem_setOf_eq]
    constructor
    · rintro ⟨⟨hxP, hxle⟩, hnot⟩
      rcases eq_or_lt_of_le hxle with heq | hlt
      · exact Or.inr ⟨hxP, heq⟩
      · exact Or.inl ⟨⟨hxP, fun hInt => hnot ⟨hInt, hlt⟩⟩, hlt⟩
    · rintro (⟨⟨hxP, hnotInt⟩, hlt⟩ | ⟨hxP, heq⟩)
      · exact ⟨⟨hxP, hlt.le⟩, fun h => hnotInt h.1⟩
      · exact ⟨⟨hxP, heq.le⟩, fun h => (lt_irrefl (τ θ)) (heq ▸ h.2)⟩
  have hfront_Q₁ : frontier Q₁ = (frontier P ∩ Hgt (uvec θ) (τ θ)) ∪ (P ∩ L (uvec θ) (τ θ)) := by
    rw [frontier, (hcomp.isClosed.inter hcl_ge).closure_eq, hint_Q₁]
    ext x
    simp only [mem_diff, mem_union, mem_inter_iff, frontier, hcomp.isClosed.closure_eq,
      Hge, Hgt, L, mem_setOf_eq]
    constructor
    · rintro ⟨⟨hxP, hxge⟩, hnot⟩
      rcases eq_or_lt_of_le hxge with heq | hgt
      · exact Or.inr ⟨hxP, heq.symm⟩
      · exact Or.inl ⟨⟨hxP, fun hInt => hnot ⟨hInt, hgt⟩⟩, hgt⟩
    · rintro (⟨⟨hxP, hnotInt⟩, hgt⟩ | ⟨hxP, heq⟩)
      · exact ⟨⟨hxP, hgt.le⟩, fun h => hnotInt h.1⟩
      · exact ⟨⟨hxP, heq.ge⟩, fun h => (lt_irrefl (τ θ)) (heq ▸ h.2)⟩
  have hperim_eq : perimeter Q₀ = perimeter Q₁ := by
    unfold perimeter
    rw [hfront_Q₀, hfront_Q₁]
    have hmeas_L : MeasurableSet (P ∩ L (uvec θ) (τ θ)) :=
      hP_meas.inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hdisj0 : Disjoint (frontier P ∩ Hlt (uvec θ) (τ θ)) (P ∩ L (uvec θ) (τ θ)) := by
      rw [disjoint_left]; intro x hx1 hx2; exact ne_of_lt hx1.2 hx2.2
    have hdisj1 : Disjoint (frontier P ∩ Hgt (uvec θ) (τ θ)) (P ∩ L (uvec θ) (τ θ)) := by
      rw [disjoint_left]; intro x hx1 hx2; exact ne_of_gt hx1.2 hx2.2
    rw [measure_union hdisj0 hmeas_L, measure_union hdisj1 hmeas_L]
    congr 1
    have hmeas_lt : MeasurableSet (Hlt (uvec θ) (τ θ)) :=
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hmeas_gt : MeasurableSet (Hgt (uvec θ) (τ θ)) :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
    have heq_lt : Measure.hausdorffMeasure 1 (frontier P ∩ Hlt (uvec θ) (τ θ)) =
        μF (Hlt (uvec θ) (τ θ)) := by
      rw [Measure.restrict_apply hmeas_lt, inter_comm]
    have heq_gt : Measure.hausdorffMeasure 1 (frontier P ∩ Hgt (uvec θ) (τ θ)) =
        μF (Hgt (uvec θ) (τ θ)) := by
      rw [Measure.restrict_apply hmeas_gt, inter_comm]
    rw [heq_lt, heq_gt]
    have hfin_lt : μF (Hlt (uvec θ) (τ θ)) ≠ ⊤ := (measure_lt_top μF _).ne
    have hfin_gt : μF (Hgt (uvec θ) (τ θ)) ≠ ⊤ := (measure_lt_top μF _).ne
    have hreal_eq : (μF (Hlt (uvec θ) (τ θ))).toReal = (μF (Hgt (uvec θ) (τ θ))).toReal := by
      dsimp [g] at hgθ; linarith
    exact (ENNReal.toReal_eq_toReal_iff' hfin_lt hfin_gt).mp hreal_eq
  refine ⟨Q₀, Q₁, hcomp.inter_right hcl_le, hconv.inter hconv_le,
    hcomp.inter_right hcl_ge, hconv.inter hconv_ge, ?_, ?_, hvol_eq_half θ, hperim_eq⟩
  · rw [hint_Q₀, hint_Q₁, disjoint_left]
    intro x hx0 hx1
    have h1 : inner ℝ x (uvec θ) < τ θ := hx0.2
    have h2 : τ θ < inner ℝ x (uvec θ) := hx1.2
    linarith
  · ext x; simp only [Q₀, Q₁, mem_union, mem_inter_iff, Hle, Hge, mem_setOf_eq]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases le_total (inner ℝ x (uvec θ)) (τ θ) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩

/- Helper: upgrade a partition into isometric copies of a fundamental domain by bisecting it -/

private lemma double_partition_of_isom {P W₀ : Set Plane} {k : ℕ}
    (e : Fin k → (Plane ≃ᵢ Plane))
    (he_conv : ∀ i, ∀ {Q : Set Plane}, Convex ℝ Q → Convex ℝ (e i '' Q))
    (he_vol : ∀ i, ∀ Q : Set Plane, volume (e i '' Q) = volume Q)
    (hW_comp : IsCompact W₀) (hW_conv : Convex ℝ W₀) (hW_int : (interior W₀).Nonempty)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (interior (e i '' W₀)) (interior (e j '' W₀)))
    (hcov : (⋃ i : Fin k, e i '' W₀) = P) :
    ∃ Q : Fin (2 * k) → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = P ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, perimeter (Q i) = perimeter (Q j)) := by
  obtain ⟨A, B, hAc, hAv, hBc, hBv, hABd, hABu, hABvol, hABper⟩ :=
    fair_bisection hW_comp hW_conv hW_int
  let Q : Fin (2 * k) → Set Plane := fun idx =>
    let q : Fin k := ⟨idx.val / 2, by omega⟩
    if idx.val % 2 = 0 then e q '' A else e q '' B
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx
    dsimp [Q]
    split_ifs
    · exact ⟨hAc.image (e _).continuous, he_conv _ hAv⟩
    · exact ⟨hBc.image (e _).continuous, he_conv _ hBv⟩
  · intro i j hij
    let qi : Fin k := ⟨i.val / 2, by omega⟩
    let qj : Fin k := ⟨j.val / 2, by omega⟩
    by_cases hq : qi = qj
    · have hmod : (i.val % 2 = 0 ∧ j.val % 2 ≠ 0) ∨ (i.val % 2 ≠ 0 ∧ j.val % 2 = 0) := by
        have hqeq : i.val / 2 = j.val / 2 := congrArg Fin.val hq
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      rcases hmod with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hQi : Q i = e qi '' A := by simp [Q, qi, hi0]
        have hQj : Q j = e qi '' B := by simp [Q, qj, ← hq, hj1]
        rw [hQi, hQj, isom_image_interior, isom_image_interior]
        exact disjoint_image_of_injective (e qi).injective hABd
      · have hQi : Q i = e qi '' B := by simp [Q, qi, hi1]
        have hQj : Q j = e qi '' A := by simp [Q, qj, ← hq, hj0]
        rw [hQi, hQj, isom_image_interior, isom_image_interior]
        exact disjoint_image_of_injective (e qi).injective hABd.symm
    · have hsubi : Q i ⊆ e qi '' W₀ := by
        dsimp [Q]; split_ifs
        · exact image_mono (hABu ▸ subset_union_left)
        · exact image_mono (hABu ▸ subset_union_right)
      have hsubj : Q j ⊆ e qj '' W₀ := by
        dsimp [Q]; split_ifs
        · exact image_mono (hABu ▸ subset_union_left)
        · exact image_mono (hABu ▸ subset_union_right)
      exact (hdisj qi qj hq).mono (interior_mono hsubi) (interior_mono hsubj)
  · rw [← hcov]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨idx, hx⟩
      refine ⟨⟨idx.val / 2, by omega⟩, ?_⟩
      dsimp [Q] at hx; split_ifs at hx
      · exact image_mono (hABu ▸ subset_union_left) hx
      · exact image_mono (hABu ▸ subset_union_right) hx
    · rintro ⟨q, hx⟩
      rw [← hABu, image_union] at hx
      rcases hx with hA | hB
      · refine ⟨⟨2 * q.val, by omega⟩, ?_⟩
        have h1 : (2 * q.val) % 2 = 0 := by omega
        have h2 : (⟨(2 * q.val) / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
        simpa [Q, h1, h2] using hA
      · refine ⟨⟨2 * q.val + 1, by omega⟩, ?_⟩
        have h1 : (2 * q.val + 1) % 2 ≠ 0 := by omega
        have h2 : (⟨(2 * q.val + 1) / 2, by omega⟩ : Fin k) = q := Fin.ext (by dsimp; omega)
        simpa [Q, h1, h2] using hB
  · have hvol_each (idx : Fin (2 * k)) : volume (Q idx) = volume A := by
      dsimp [Q]; split_ifs
      · exact he_vol _ A
      · rw [he_vol _ B, hABvol]
    intro i j; rw [hvol_each i, hvol_each j]
  · have hper_each (idx : Fin (2 * k)) : perimeter (Q idx) = perimeter A := by
      dsimp [Q]; split_ifs
      · exact perimeter_image_isom _ A
      · rw [perimeter_image_isom _ B, hABper]
    intro i j; rw [hper_each i, hper_each j]

/- Case 2: Parallelograms -/

private lemma case_parallelogram {P : Set Plane} {n : ℕ} (hn : 1 ≤ n)
    (c u v : Plane) (hli : LinearIndependent ℝ ![u, v])
    (hP : P = {p | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = c + s • u + t • v}) :
    ∃ Q : Fin n → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = P ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, perimeter (Q i) = perimeter (Q j)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] Plane :=
    { toFun := fun p => p.1 • u + p.2 • v
      map_add' := fun a b => by dsimp; module
      map_smul' := fun r a => by dsimp; module }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hsum : ∑ i : Fin 2, (![p.1, p.2] i) • (![u, v] i) = 0 := by
      rw [Fin.sum_univ_two]; exact hp
    have hzero := Fintype.linearIndependent_iff.mp hli ![p.1, p.2] hsum
    have h0 : p.1 = 0 := hzero 0
    have h1 : p.2 = 0 := hzero 1
    exact Prod.ext h0 h1
  have hL_bij : Function.Bijective L := by
    refine ⟨hL_inj, ?_⟩
    have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ Plane := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj
  let eL : (ℝ × ℝ) ≃ₗ[ℝ] Plane := LinearEquiv.ofBijective L hL_bij
  let eH : (ℝ × ℝ) ≃ₜ Plane :=
    { toEquiv := eL.toEquiv.trans (Equiv.addLeft c)
      continuous_toFun := continuous_const.add eL.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eL.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_const.add continuous_id) }
  have heH_apply (s t : ℝ) : eH (s, t) = c + s • u + t • v := by
    change c + (s • u + t • v) = c + s • u + t • v; abel
  let Q : Fin n → Set Plane := fun i =>
    eH '' (Icc ((i.val : ℝ) / n) ((i.val + 1 : ℝ) / n) ×ˢ Icc (0 : ℝ) 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let i0 : Fin n := ⟨0, by omega⟩
  have hQ_trans (i : Fin n) : Q i = transIsom (((i.val : ℝ) / n) • u) '' Q i0 := by
    ext p
    simp only [Q, i0, mem_image, mem_prod, mem_Icc, transIsom, IsometryEquiv.addLeft_apply]
    constructor
    · rintro ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht1, ht2⟩, rfl⟩
      refine ⟨eH (s - (i.val : ℝ) / n, t), ⟨⟨s - (i.val : ℝ) / n, t⟩,
        ⟨⟨by simp only [Nat.cast_zero, zero_div]; linarith, by
          simp only [Nat.cast_zero, zero_add]
          have : (i.val + 1 : ℝ) / n - (i.val : ℝ) / n = 1 / n := by ring
          linarith⟩, ht1, ht2⟩, rfl⟩, ?_⟩
      rw [heH_apply, heH_apply]
      module
    · rintro ⟨_, ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht1, ht2⟩, rfl⟩, rfl⟩
      simp only [Nat.cast_zero, zero_div, zero_add] at hs1 hs2
      refine ⟨⟨s + (i.val : ℝ) / n, t⟩, ⟨⟨by linarith, by
        have : (i.val + 1 : ℝ) / n = 1 / n + (i.val : ℝ) / n := by ring
        linarith⟩, ht1, ht2⟩, ?_⟩
      rw [heH_apply, heH_apply]
      module
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(isCompact_Icc.prod isCompact_Icc).image eH.continuous, ?_⟩
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases hp₁ with ⟨⟨s₁, t₁⟩, h₁, rfl⟩
    rcases hp₂ with ⟨⟨s₂, t₂⟩, h₂, rfl⟩
    refine ⟨⟨a * s₁ + b * s₂, a * t₁ + b * t₂⟩,
      (convex_Icc _ _ |>.prod (convex_Icc _ _)) h₁ h₂ ha hb hab, ?_⟩
    rw [heH_apply, heH_apply, heH_apply]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc c + (a * s₁ + b * s₂) • u + (a * t₁ + b * t₂) • v
        = (a • c + b • c) + (a * s₁ + b * s₂) • u + (a * t₁ + b * t₂) • v := by rw [hc]
      _ = a • (c + s₁ • u + t₁ • v) + b • (c + s₂ • u + t₂ • v) := by module
  · intro i j hij
    dsimp [Q]
    have hInt (S : Set (ℝ × ℝ)) : interior (eH '' S) = eH '' interior S :=
      (eH.image_interior S).symm
    rw [hInt, hInt, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_Icc]
    refine disjoint_image_of_injective eH.injective ?_
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_prod, mem_Ioo] at hx1 hx2
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (i.val + 1 : ℝ) / n ≤ (j.val : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i.val + 1 ≤ j.val)) hn_pos.le
      linarith [hx1.1.2, hx2.1.1, hle]
    · have hle : (j.val + 1 : ℝ) / n ≤ (i.val : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j.val + 1 ≤ i.val)) hn_pos.le
      linarith [hx2.1.2, hx1.1.1, hle]
  · rw [hP]
    ext p
    simp only [mem_iUnion, Q, mem_image, mem_prod, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨i, ⟨s, t⟩, ⟨⟨hs1, hs2⟩, ht1, ht2⟩, rfl⟩
      have h0 : (0 : ℝ) ≤ (i.val : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have h1 : (i.val + 1 : ℝ) / n ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by omega : i.val + 1 ≤ n)
      exact ⟨s, t, h0.trans hs1, hs2.trans h1, ht1, ht2, heH_apply s t⟩
    · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
      let k : ℕ := min (n - 1) ⌊s * (n : ℝ)⌋₊
      have hk_lt : k < n := lt_of_le_of_lt (min_le_left _ _) (by omega)
      refine ⟨⟨k, hk_lt⟩, ⟨s, t⟩, ⟨⟨?_, ?_⟩, ht0, ht1⟩, heH_apply s t⟩
      · rw [div_le_iff₀ hn_pos]
        change (k : ℝ) ≤ s * (n : ℝ)
        have hle1 : (k : ℝ) ≤ (⌊s * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
        exact hle1.trans (Nat.floor_le (mul_nonneg hs0 hn_pos.le))
      · rw [le_div_iff₀ hn_pos]
        change s * (n : ℝ) ≤ (k : ℝ) + 1
        by_cases hfl : ⌊s * (n : ℝ)⌋₊ ≤ n - 1
        · have hk_eq : k = ⌊s * (n : ℝ)⌋₊ := min_eq_right hfl
          rw [hk_eq]
          exact (Nat.lt_floor_add_one (s * (n : ℝ))).le
        · have hk_eq : k = n - 1 := min_eq_left (by omega)
          have hkn : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : k + 1 = n)
          rw [hkn]; nlinarith
  · intro i j; rw [hQ_trans i, hQ_trans j, volume_image_trans, volume_image_trans]
  · intro i j; rw [hQ_trans i, hQ_trans j, perimeter_image_isom, perimeter_image_isom]

/- Rotational center lies in interior P for m ≥ 2 -/

private lemma center_mem_interior_of_rot {P : Set Plane} (hconv : Convex ℝ P)
    (hne : (interior P).Nonempty) {m : ℕ} (hm : 2 ≤ m) {c : Plane}
    (hrot : rotMap c (2 * Real.pi / m) '' P = P) : c ∈ interior P := by
  obtain ⟨x, hx⟩ := hne
  let R := rotMap c (2 * Real.pi / m)
  have hR_int : ∀ k : ℕ, R^[k] x ∈ interior P := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have : R '' interior P = interior P := by
        rw [← isom_image_interior, hrot]
      rw [← this]
      exact ⟨_, ih, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have havg_mem : (∑ k ∈ Finset.range m, ((1 : ℝ) / m) • (R^[k] x)) ∈ interior P := by
    refine hconv.interior.sum_mem (fun _ _ => by positivity) ?_ (fun k _ => hR_int k)
    simp [hm_pos.ne']
  -- Show the average equals c
  let v := x - c
  let S : Plane := ∑ k ∈ Finset.range m, rotLM ((k : ℝ) * (2 * Real.pi / m)) v
  have hS_fixed : rotLM (2 * Real.pi / m) S = S := by
    rw [map_sum]
    have hstep (k : ℕ) : rotLM (2 * Real.pi / m) (rotLM ((k : ℝ) * (2 * Real.pi / m)) v) =
        rotLM (((k + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) v := by
      have hα : 2 * Real.pi / m + (k : ℝ) * (2 * Real.pi / m) =
          ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / m) := by push_cast; ring
      rw [rotLM_comp, hα]
    simp_rw [hstep]
    have h1 := Finset.sum_range_succ (fun k : ℕ => rotLM ((k : ℝ) * (2 * Real.pi / m)) v) m
    have h2 := Finset.sum_range_succ' (fun k : ℕ => rotLM ((k : ℝ) * (2 * Real.pi / m)) v) m
    have hm_eq : ((m : ℝ) * (2 * Real.pi / m)) = 2 * Real.pi := by field_simp [hm_pos.ne']
    rw [hm_eq, rotLM_two_pi] at h1
    rw [Nat.cast_zero, zero_mul, rotLM_zero] at h2
    have h3 : (∑ k ∈ Finset.range m, rotLM (((k + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) v) + v = S + v := by
      rw [← h2, h1]
    exact add_right_cancel h3
  have hS_zero : S = 0 := by
    have hα_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
    have hα_le : 2 * Real.pi / m ≤ Real.pi := by
      rw [div_le_iff₀ hm_pos]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / m) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_pos.le, hα_le⟩ hα_pos
    have h0 := congrArg (fun p : Plane => p 0) hS_fixed
    have h1 := congrArg (fun p : Plane => p 1) hS_fixed
    simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one] at h0 h1
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi / m)
    have hnorm : (1 - Real.cos (2 * Real.pi / m)) * (S 0 ^ 2 + S 1 ^ 2) = 0 := by
      have e0 : (1 - Real.cos (2 * Real.pi / m)) * S 0 = -Real.sin (2 * Real.pi / m) * S 1 := by linarith
      have e1 : (1 - Real.cos (2 * Real.pi / m)) * S 1 = Real.sin (2 * Real.pi / m) * S 0 := by linarith
      have hsq : ((1 - Real.cos (2 * Real.pi / m)) * S 0) ^ 2 +
          ((1 - Real.cos (2 * Real.pi / m)) * S 1) ^ 2 =
          (-Real.sin (2 * Real.pi / m) * S 1) ^ 2 + (Real.sin (2 * Real.pi / m) * S 0) ^ 2 := by
        rw [e0, e1]
      nlinarith
    have hsq0 : S 0 ^ 2 + S 1 ^ 2 = 0 := by
      rcases mul_eq_zero.mp hnorm with h | h
      · linarith
      · exact h
    apply plane_ext
    · change S 0 = 0; nlinarith [sq_nonneg (S 0), sq_nonneg (S 1)]
    · change S 1 = 0; nlinarith [sq_nonneg (S 0), sq_nonneg (S 1)]
  have havg_eq : (∑ k ∈ Finset.range m, ((1 : ℝ) / m) • (R^[k] x)) = c := by
    rw [← Finset.smul_sum]
    have hsum : ∑ k ∈ Finset.range m, R^[k] x = (m : ℝ) • c + S := by
      have heach (k : ℕ) : R^[k] x = c + rotLM ((k : ℝ) * (2 * Real.pi / m)) v := by
        rw [rotMap_iterate]; rfl
      simp_rw [heach]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum, hS_zero, add_zero, smul_smul, one_div_mul_cancel hm_pos.ne', one_smul]
  rwa [havg_eq] at havg_mem

/- Helper: angular sector decomposition around c for M ≥ 2 equal sectors of angle 2π / M -/

private lemma exists_angle_coords {b0 b1 : Plane}
    (hnorm_coords : ∀ v : Plane, ‖v‖ ^ 2 = inner ℝ v b0 ^ 2 + inner ℝ v b1 ^ 2)
    (v : Plane) (hv : v ≠ 0) :
    ∃ φ ∈ Ico (0 : ℝ) (2 * Real.pi),
      inner ℝ v b0 = ‖v‖ * Real.cos φ ∧ inner ℝ v b1 = ‖v‖ * Real.sin φ := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let cx := inner ℝ v b0 / ‖v‖
  let cy := inner ℝ v b1 / ‖v‖
  have hsq : cx ^ 2 + cy ^ 2 = 1 := by
    dsimp [cx, cy]
    rw [div_pow, div_pow, ← add_div, ← hnorm_coords v, div_self (pow_ne_zero 2 hvn.ne')]
  have hcx1 : -1 ≤ cx := by nlinarith only [hsq, sq_nonneg cy]
  have hcx2 : cx ≤ 1 := by nlinarith only [hsq, sq_nonneg cy]
  let θ0 := Real.arccos cx
  have hcos0 : Real.cos θ0 = cx := Real.cos_arccos hcx1 hcx2
  have hsin0_sq : Real.sin θ0 ^ 2 = cy ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ0; rw [hcos0] at hcs; linarith only [hcs, hsq]
  have hsin0_nn : 0 ≤ Real.sin θ0 :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  by_cases hcy : 0 ≤ cy
  · refine ⟨θ0, ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith only [Real.pi_pos])⟩, ?_, ?_⟩
    · rw [hcos0]; dsimp [cx]; field_simp [hvn.ne']
    · have hsin_eq : Real.sin θ0 = cy := by nlinarith only [hsin0_sq, hsin0_nn, hcy, sq_nonneg (Real.sin θ0 - cy)]
      rw [hsin_eq]; dsimp [cy]; field_simp [hvn.ne']
  · push_neg at hcy
    have hθ0_pos : 0 < θ0 := by
      by_contra hle; push_neg at hle
      have h0 : θ0 = 0 := le_antisymm hle (Real.arccos_nonneg _)
      rw [h0, Real.sin_zero] at hsin0_sq
      nlinarith only [hsin0_sq, hcy]
    refine ⟨2 * Real.pi - θ0, ⟨by linarith only [Real.arccos_le_pi cx, Real.pi_pos], by linarith only [hθ0_pos]⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, hcos0]; dsimp [cx]; field_simp [hvn.ne']
    · rw [Real.sin_two_pi_sub]
      have hsin_eq : -Real.sin θ0 = cy := by nlinarith only [hsin0_sq, hsin0_nn, hcy, sq_nonneg (Real.sin θ0 + cy)]
      rw [hsin_eq]; dsimp [cy]; field_simp [hvn.ne']

private lemma eq_of_cos_sin_eq_Ioo {ψ₁ ψ₂ : ℝ}
    (h1 : 0 < ψ₁ ∧ ψ₁ < 2 * Real.pi) (h2 : 0 < ψ₂ ∧ ψ₂ < 2 * Real.pi)
    (hcos : Real.cos ψ₁ = Real.cos ψ₂) (hsin : Real.sin ψ₁ = Real.sin ψ₂) : ψ₁ = ψ₂ := by
  have hcos_diff : Real.cos (ψ₁ - ψ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]
    exact Real.cos_sq_add_sin_sq ψ₂
  have hdiff_abs : |ψ₁ - ψ₂| < 2 * Real.pi :=
    abs_lt.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
  by_contra hne
  have hdpos : 0 < |ψ₁ - ψ₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [← Real.cos_abs] at hcos_diff
  rcases le_or_gt |ψ₁ - ψ₂| Real.pi with hle | hgt
  · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hdpos.le, hle⟩ hdpos
    rw [Real.cos_zero] at hlt; linarith only [hlt, hcos_diff]
  · have h2' := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith only [hdiff_abs], by linarith only [hgt]⟩
      (show 0 < 2 * Real.pi - |ψ₁ - ψ₂| by linarith only [hdiff_abs])
    rw [Real.cos_two_pi_sub, Real.cos_zero] at h2'; linarith only [h2', hcos_diff]

private lemma orthonormal_rot_coords {b0 b1 : Plane}
    (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) (hb01 : inner ℝ b0 b1 = 0)
    (hdet : b0 0 * b1 1 - b0 1 * b1 0 = 1) :
    (∀ v : Plane, ‖v‖ ^ 2 = inner ℝ v b0 ^ 2 + inner ℝ v b1 ^ 2) ∧
    (∀ p q : ℝ, inner ℝ (p • b0 + q • b1) b0 = p) ∧
    (∀ p q : ℝ, inner ℝ (p • b0 + q • b1) b1 = q) ∧
    (∀ p q r s : ℝ, inner ℝ (p • b0 + q • b1) (r • b0 + s • b1) = p * r + q * s) ∧
    (∀ p q : ℝ, ‖p • b0 + q • b1‖ ^ 2 = p ^ 2 + q ^ 2) ∧
    (∀ (φ : ℝ) (v : Plane),
      inner ℝ (rotLM φ v) b0 = Real.cos φ * inner ℝ v b0 - Real.sin φ * inner ℝ v b1 ∧
      inner ℝ (rotLM φ v) b1 = Real.sin φ * inner ℝ v b0 + Real.cos φ * inner ℝ v b1) := by
  have hb0_sq : b0 0 ^ 2 + b0 1 ^ 2 = 1 := by
    have := norm_plane_sq b0; rw [hb0, one_pow] at this; linarith
  have hb1_sq : b1 0 ^ 2 + b1 1 ^ 2 = 1 := by
    have := norm_plane_sq b1; rw [hb1, one_pow] at this; linarith
  have hsq_id : (b1 0 + b0 1) ^ 2 + (b1 1 - b0 0) ^ 2 = 0 := by
    nlinarith [hb0_sq, hb1_sq, hdet]
  have hb1_0 : b1 0 = -b0 1 := by
    nlinarith [sq_nonneg (b1 0 + b0 1), sq_nonneg (b1 1 - b0 0)]
  have hb1_1 : b1 1 = b0 0 := by
    nlinarith [sq_nonneg (b1 0 + b0 1), sq_nonneg (b1 1 - b0 0)]
  have hrot_b0 (φ : ℝ) : rotLM φ b0 = Real.cos φ • b0 + Real.sin φ • b1 := by
    apply plane_ext
    · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, hb1_0]; ring
    · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_one, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, hb1_1]; ring
  have hrot_b1 (φ : ℝ) : rotLM φ b1 = -Real.sin φ • b0 + Real.cos φ • b1 := by
    apply plane_ext
    · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, hb1_0, hb1_1]; ring
    · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_one, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, hb1_0, hb1_1]; ring
  have hdecomp (v : Plane) : v = inner ℝ v b0 • b0 + inner ℝ v b1 • b1 := by
    apply plane_ext
    · simp only [inner_plane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1_0, hb1_1]
      calc v 0 = v 0 * (b0 0 ^ 2 + b0 1 ^ 2) := by rw [hb0_sq, mul_one]
        _ = (v 0 * b0 0 + v 1 * b0 1) * b0 0 + (v 0 * -b0 1 + v 1 * b0 0) * -b0 1 := by ring
    · simp only [inner_plane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1_0, hb1_1]
      calc v 1 = v 1 * (b0 0 ^ 2 + b0 1 ^ 2) := by rw [hb0_sq, mul_one]
        _ = (v 0 * b0 0 + v 1 * b0 1) * b0 1 + (v 0 * -b0 1 + v 1 * b0 0) * b0 0 := by ring
  have hnorm_coords (v : Plane) : ‖v‖ ^ 2 = inner ℝ v b0 ^ 2 + inner ℝ v b1 ^ 2 := by
    rw [norm_plane_sq, inner_plane, inner_plane, hb1_0, hb1_1]
    calc v 0 ^ 2 + v 1 ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (b0 0 ^ 2 + b0 1 ^ 2) := by rw [hb0_sq, mul_one]
      _ = (v 0 * b0 0 + v 1 * b0 1) ^ 2 + (v 0 * -b0 1 + v 1 * b0 0) ^ 2 := by ring
  have hb00 : inner ℝ b0 b0 = 1 := by rw [real_inner_self_eq_norm_sq, hb0, one_pow]
  have hb11 : inner ℝ b1 b1 = 1 := by rw [real_inner_self_eq_norm_sq, hb1, one_pow]
  have hb10 : inner ℝ b1 b0 = 0 := by rw [real_inner_comm, hb01]
  have hlin_b0 (p q : ℝ) : inner ℝ (p • b0 + q • b1) b0 = p := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, hb00, hb10]; simp
  have hlin_b1 (p q : ℝ) : inner ℝ (p • b0 + q • b1) b1 = q := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, hb01, hb11]; simp
  have hlin_inner (p q r s : ℝ) : inner ℝ (p • b0 + q • b1) (r • b0 + s • b1) = p * r + q * s := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hlin_b0, hlin_b1]; ring
  have hlin_norm_sq (p q : ℝ) : ‖p • b0 + q • b1‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [hnorm_coords, hlin_b0, hlin_b1]
  refine ⟨hnorm_coords, hlin_b0, hlin_b1, hlin_inner, hlin_norm_sq, fun φ v => ?_⟩
  have hv := hdecomp v
  have h1 : rotLM φ v =
      (Real.cos φ * inner ℝ v b0 - Real.sin φ * inner ℝ v b1) • b0 +
      (Real.sin φ * inner ℝ v b0 + Real.cos φ * inner ℝ v b1) • b1 := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hrot_b0, hrot_b1]
    module
  rw [h1, hlin_b0, hlin_b1]
  exact ⟨rfl, rfl⟩

private lemma sector_cone_basic {P : Set Plane} (hcomp : IsCompact P) (hconv : Convex ℝ P)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ Real.pi) {c b0 b1 : Plane} (hc : c ∈ interior P)
    (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) (hb01 : inner ℝ b0 b1 = 0)
    (hdet : b0 0 * b1 1 - b0 1 * b1 0 = 1) :
    let C₀ : Set Plane := {x | 0 ≤ inner ℝ (x - c) b1 ∧
        0 ≤ inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1)}
    let W₀ : Set Plane := P ∩ C₀
    IsCompact W₀ ∧ Convex ℝ W₀ ∧ (interior W₀).Nonempty ∧
    (∀ x ∈ interior C₀, 0 < inner ℝ (x - c) b1 ∧
      0 < inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1)) := by
  intro C₀ W₀
  obtain ⟨_, _, hlin_b1, hlin_inner, hlin_norm_sq, _⟩ := orthonormal_rot_coords hb0 hb1 hb01 hdet
  have hb11 : inner ℝ b1 b1 = 1 := by rw [real_inner_self_eq_norm_sq, hb1, one_pow]
  let n2 : Plane := Real.sin α • b0 + (-Real.cos α) • b1
  have hn2_eq_def : n2 = Real.sin α • b0 - Real.cos α • b1 := by dsimp [n2]; module
  have hW_cl : IsClosed C₀ := by
    have h1 : IsClosed {x : Plane | 0 ≤ inner ℝ (x - c) b1} :=
      isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
    have h2 : IsClosed {x : Plane | 0 ≤ inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1)} :=
      isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
    exact h1.inter h2
  have hW_conv_hs : Convex ℝ C₀ := by
    intro x hx y hy a b ha hb hab
    have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      have hc' : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      calc (a • x + b • y) - c = (a • x + b • y) - (a • c + b • c) := by rw [hc']
        _ = a • (x - c) + b • (y - c) := by module
    refine ⟨?_, ?_⟩
    · change 0 ≤ inner ℝ ((a • x + b • y) - c) b1
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · change 0 ≤ inner ℝ ((a • x + b • y) - c) (Real.sin α • b0 - Real.cos α • b1)
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  have hW_int : (interior W₀).Nonempty := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
    let w : Plane := Real.cos (α / 2) • b0 + Real.sin (α / 2) • b1
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        dsimp [w]; rw [hlin_norm_sq, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg w]
    let q : Plane := c + (ε / 2) • w
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    let Uopen : Set Plane := interior P ∩
      ({x : Plane | 0 < inner ℝ (x - c) b1} ∩ {x : Plane | 0 < inner ℝ (x - c) n2})
    have hopen : IsOpen Uopen :=
      isOpen_interior.inter
        ((isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)).inter
          (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)))
    have hsub : Uopen ⊆ W₀ := fun x ⟨hx1, hx2, hx3⟩ =>
      ⟨interior_subset hx1, le_of_lt hx2, by rw [← hn2_eq_def]; exact le_of_lt hx3⟩
    refine ⟨q, interior_maximal hsub hopen ⟨?_, ?_, ?_⟩⟩
    · exact hball (by
        rw [mem_ball, dist_eq_norm]
        have : q - c = (ε / 2) • w := by simp [q]
        rw [this, norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2)]
        linarith)
    · change 0 < inner ℝ (q - c) b1
      have : q - c = (ε / 2) • w := by simp [q]
      rw [this, inner_smul_left, RCLike.conj_to_real]
      dsimp [w]; rw [hlin_b1]
      exact mul_pos (by linarith) hsin_pos
    · change 0 < inner ℝ (q - c) n2
      have : q - c = (ε / 2) • w := by simp [q]
      rw [this, inner_smul_left, RCLike.conj_to_real]
      dsimp [w, n2]; rw [hlin_inner]
      have htrig : Real.cos (α / 2) * Real.sin α + Real.sin (α / 2) * -Real.cos α = Real.sin (α / 2) := by
        have := Real.sin_sub α (α / 2)
        have hhalf : α - α / 2 = α / 2 := by ring
        rw [hhalf] at this; linarith
      rw [htrig]
      exact mul_pos (by linarith) hsin_pos
  refine ⟨hcomp.inter_right hW_cl, hconv.inter hW_conv_hs, hW_int, fun x hx => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  constructor
  · have hmem : x - (ε / 2) • b1 ∈ C₀ := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm]
      have : x - (ε / 2) • b1 - x = -((ε / 2) • b1) := by abel
      rw [this, norm_neg, norm_smul, hb1, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < ε / 2)]; linarith))
    have h1 : 0 ≤ inner ℝ (x - (ε / 2) • b1 - c) b1 := hmem.1
    have : x - (ε / 2) • b1 - c = (x - c) - (ε / 2) • b1 := by abel
    rw [this, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hb11, mul_one] at h1
    linarith only [h1, hε]
  · have hn2_norm : ‖n2‖ = 1 := by
      have hsq : ‖n2‖ ^ 2 = 1 := by
        dsimp [n2]; rw [hlin_norm_sq, neg_sq, Real.sin_sq_add_cos_sq]
      nlinarith [norm_nonneg n2]
    have hmem : x - (ε / 2) • n2 ∈ C₀ := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm]
      have : x - (ε / 2) • n2 - x = -((ε / 2) • n2) := by abel
      rw [this, norm_neg, norm_smul, hn2_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < ε / 2)]; linarith))
    have hn22 : inner ℝ n2 n2 = 1 := by rw [real_inner_self_eq_norm_sq, hn2_norm, one_pow]
    have h1 : 0 ≤ inner ℝ (x - (ε / 2) • n2 - c) n2 := by
      have h2 := hmem.2
      rwa [← hn2_eq_def] at h2
    have : x - (ε / 2) • n2 - c = (x - c) - (ε / 2) • n2 := by abel
    rw [this, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hn22, mul_one] at h1
    rw [← hn2_eq_def]
    linarith only [h1, hε]

private lemma sector_partition {P : Set Plane} (hcomp : IsCompact P) (hconv : Convex ℝ P)
    {M : ℕ} (hM : 2 ≤ M) {c b0 b1 : Plane} (hc : c ∈ interior P)
    (hb0 : ‖b0‖ = 1) (hb1 : ‖b1‖ = 1) (hb01 : inner ℝ b0 b1 = 0)
    (hdet : b0 0 * b1 1 - b0 1 * b1 0 = 1) :
    let α := 2 * Real.pi / M
    let C₀ : Set Plane := {x | 0 ≤ inner ℝ (x - c) b1 ∧
        0 ≤ inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1)}
    let W₀ : Set Plane := P ∩ C₀
    IsCompact W₀ ∧ Convex ℝ W₀ ∧ (interior W₀).Nonempty ∧
    (∀ i j : Fin M, i ≠ j →
      Disjoint (interior (P ∩ (rotMap c ((i.val : ℝ) * α) '' C₀)))
        (interior (P ∩ (rotMap c ((j.val : ℝ) * α) '' C₀)))) ∧
    (∀ x : Plane, ∃ i : Fin M, rotMap c (-((i.val : ℝ) * α)) x ∈ C₀) := by
  intro α C₀ W₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hα_pos : 0 < α := div_pos Real.two_pi_pos hM_pos
  have hα_le : α ≤ Real.pi := by
    dsimp [α]; rw [div_le_iff₀ hM_pos]
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  obtain ⟨hnorm_coords, _, _, _, _, hinner_rot⟩ := orthonormal_rot_coords hb0 hb1 hb01 hdet
  obtain ⟨hW_comp, hW_conv, hW_int, hint_C₀_strict⟩ :=
    sector_cone_basic hcomp hconv hα_pos hα_le hc hb0 hb1 hb01 hdet
  have hex_angle := exists_angle_coords hnorm_coords
  refine ⟨hW_comp, hW_conv, hW_int, ?_, ?_⟩
  · -- Disjoint interiors
    intro i j hij
    refine Disjoint.mono (interior_mono inter_subset_right) (interior_mono inter_subset_right) ?_
    rw [isom_image_interior, isom_image_interior, disjoint_left]
    rintro p ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have ⟨hx₁1, hx₁2⟩ := hint_C₀_strict x₁ hx₁
    have ⟨hx₂1, hx₂2⟩ := hint_C₀_strict x₂ hx₂
    have hv₁_ne : x₁ - c ≠ 0 := by
      intro hz; rw [hz, inner_zero_left] at hx₁1; linarith only [hx₁1]
    have hv₂_ne : x₂ - c ≠ 0 := by
      intro hz; rw [hz, inner_zero_left] at hx₂1; linarith only [hx₂1]
    obtain ⟨φ₁, hφ₁_mem, hφ₁_c, hφ₁_s⟩ := hex_angle (x₁ - c) hv₁_ne
    obtain ⟨φ₂, hφ₂_mem, hφ₂_c, hφ₂_s⟩ := hex_angle (x₂ - c) hv₂_ne
    have hφ_in_open (v : Plane) (hv : v ≠ 0) (φ : ℝ) (hφm : φ ∈ Ico (0 : ℝ) (2 * Real.pi))
        (hfc : inner ℝ v b0 = ‖v‖ * Real.cos φ) (hfs : inner ℝ v b1 = ‖v‖ * Real.sin φ)
        (h1 : 0 < inner ℝ v b1) (h2 : 0 < inner ℝ v (Real.sin α • b0 - Real.cos α • b1)) :
        0 < φ ∧ φ < α := by
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsin_pos : 0 < Real.sin φ := pos_of_mul_pos_right (hfs ▸ h1) hvn.le
      have hφ_lt_pi : φ < Real.pi := by
        by_contra hge; push_neg at hge
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
          (show 0 ≤ φ - Real.pi by linarith only [hge])
          (show φ - Real.pi ≤ Real.pi by linarith only [hφm.2])
        rw [Real.sin_sub_pi] at hnn
        linarith only [hsin_pos, hnn]
      have hφ_pos : 0 < φ := by
        by_contra hle; push_neg at hle
        have h0 : φ = 0 := le_antisymm hle hφm.1
        rw [h0, Real.sin_zero] at hsin_pos; linarith only [hsin_pos]
      have hn2_eq : inner ℝ v (Real.sin α • b0 - Real.cos α • b1) = ‖v‖ * Real.sin (α - φ) := by
        rw [inner_sub_right, inner_smul_right, inner_smul_right, hfc, hfs, Real.sin_sub]
        ring
      have hsin_diff : 0 < Real.sin (α - φ) := pos_of_mul_pos_right (hn2_eq ▸ h2) hvn.le
      have hφ_lt_α : φ < α := by
        by_contra hge; push_neg at hge
        have hneg : Real.sin (α - φ) ≤ 0 := by
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
            (show 0 ≤ -(α - φ) by linarith only [hge])
            (show -(α - φ) ≤ Real.pi by linarith only [hφ_lt_pi, hα_pos])
          rw [Real.sin_neg] at hnn; linarith only [hnn]
        linarith only [hsin_diff, hneg]
      exact ⟨hφ_pos, hφ_lt_α⟩
    have ⟨hφ₁_0, hφ₁_α⟩ := hφ_in_open (x₁ - c) hv₁_ne φ₁ hφ₁_mem hφ₁_c hφ₁_s hx₁1 hx₁2
    have ⟨hφ₂_0, hφ₂_α⟩ := hφ_in_open (x₂ - c) hv₂_ne φ₂ hφ₂_mem hφ₂_c hφ₂_s hx₂1 hx₂2
    have hveq : rotLM ((i.val : ℝ) * α) (x₁ - c) = rotLM ((j.val : ℝ) * α) (x₂ - c) := by
      have h := congrArg (fun q : Plane => q - c) heq
      change (c + rotLM ((j.val : ℝ) * α) (x₂ - c)) - c =
        (c + rotLM ((i.val : ℝ) * α) (x₁ - c)) - c at h
      rw [add_sub_cancel_left, add_sub_cancel_left] at h
      exact h.symm
    have hnorm_eq : ‖x₁ - c‖ = ‖x₂ - c‖ := by
      have h := congrArg norm hveq
      simpa only [norm_rotLM] using h
    have hc1 := hinner_rot ((i.val : ℝ) * α) (x₁ - c)
    have hc2 := hinner_rot ((j.val : ℝ) * α) (x₂ - c)
    rw [hveq] at hc1
    set ψ₁ := (i.val : ℝ) * α + φ₁
    set ψ₂ := (j.val : ℝ) * α + φ₂
    have hcos_eq : Real.cos ψ₁ = Real.cos ψ₂ := by
      have h1 : inner ℝ (rotLM ((j.val : ℝ) * α) (x₂ - c)) b0 = ‖x₁ - c‖ * Real.cos ψ₁ := by
        rw [hc1.1, hφ₁_c, hφ₁_s, Real.cos_add]; ring
      have h2 : inner ℝ (rotLM ((j.val : ℝ) * α) (x₂ - c)) b0 = ‖x₂ - c‖ * Real.cos ψ₂ := by
        rw [hc2.1, hφ₂_c, hφ₂_s, Real.cos_add]; ring
      have hvn : 0 < ‖x₁ - c‖ := norm_pos_iff.mpr hv₁_ne
      rw [hnorm_eq] at h1 hvn
      exact mul_left_cancel₀ hvn.ne' (h1.symm.trans h2)
    have hsin_eq : Real.sin ψ₁ = Real.sin ψ₂ := by
      have h1 : inner ℝ (rotLM ((j.val : ℝ) * α) (x₂ - c)) b1 = ‖x₁ - c‖ * Real.sin ψ₁ := by
        rw [hc1.2, hφ₁_c, hφ₁_s, Real.sin_add]; ring
      have h2 : inner ℝ (rotLM ((j.val : ℝ) * α) (x₂ - c)) b1 = ‖x₂ - c‖ * Real.sin ψ₂ := by
        rw [hc2.2, hφ₂_c, hφ₂_s, Real.sin_add]; ring
      have hvn : 0 < ‖x₁ - c‖ := norm_pos_iff.mpr hv₁_ne
      rw [hnorm_eq] at h1 hvn
      exact mul_left_cancel₀ hvn.ne' (h1.symm.trans h2)
    have hMα : (M : ℝ) * α = 2 * Real.pi := by dsimp [α]; field_simp [hM_pos.ne']
    have hψ₁_rng : 0 < ψ₁ ∧ ψ₁ < 2 * Real.pi := by
      constructor
      · have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
        have hnn : 0 ≤ (i.val : ℝ) * α := mul_nonneg hi0 hα_pos.le
        dsimp [ψ₁]; linarith only [hnn, hφ₁_0]
      · have hi_le : (i.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ M)
        have hmul := mul_le_mul_of_nonneg_right hi_le hα_pos.le
        rw [add_mul, one_mul] at hmul
        dsimp [ψ₁]; linarith only [hmul, hMα, hφ₁_α]
    have hψ₂_rng : 0 < ψ₂ ∧ ψ₂ < 2 * Real.pi := by
      constructor
      · have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
        have hnn : 0 ≤ (j.val : ℝ) * α := mul_nonneg hj0 hα_pos.le
        dsimp [ψ₂]; linarith only [hnn, hφ₂_0]
      · have hj_le : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ M)
        have hmul := mul_le_mul_of_nonneg_right hj_le hα_pos.le
        rw [add_mul, one_mul] at hmul
        dsimp [ψ₂]; linarith only [hmul, hMα, hφ₂_α]
    have hψ_eq : ψ₁ = ψ₂ := eq_of_cos_sin_eq_Ioo hψ₁_rng hψ₂_rng hcos_eq hsin_eq
    have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ j.val)
      have hmul := mul_le_mul_of_nonneg_right hij' hα_pos.le
      rw [add_mul, one_mul] at hmul
      dsimp [ψ₁, ψ₂] at hψ_eq; linarith only [hmul, hψ_eq, hφ₁_α, hφ₂_0]
    · have hji' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (by omega : j.val + 1 ≤ i.val)
      have hmul := mul_le_mul_of_nonneg_right hji' hα_pos.le
      rw [add_mul, one_mul] at hmul
      dsimp [ψ₁, ψ₂] at hψ_eq; linarith only [hmul, hψ_eq, hφ₂_α, hφ₁_0]
  · -- Covering Plane by rotated cones C₀
    intro x
    by_cases hxc : x = c
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hxc, Nat.cast_zero, zero_mul, neg_zero, rotMap_zero]
      exact ⟨by simp, by simp⟩
    · have hv_ne : x - c ≠ 0 := sub_ne_zero.mpr hxc
      obtain ⟨φ, hφm, hfc, hfs⟩ := hex_angle (x - c) hv_ne
      let k : ℕ := ⌊φ / α⌋₊
      have hk_lt : k < M := by
        have hdiv : φ / α < (M : ℝ) := by
          rw [div_lt_iff₀ hα_pos]
          have hMα : (M : ℝ) * α = 2 * Real.pi := by dsimp [α]; field_simp [hM_pos.ne']
          linarith [hφm.2]
        exact (Nat.floor_lt (div_nonneg hφm.1 hα_pos.le)).mpr hdiv
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      let ψ : ℝ := φ - (k : ℝ) * α
      have hψ1 : 0 ≤ ψ := by
        dsimp [ψ, k]
        have hfl := Nat.floor_le (div_nonneg hφm.1 hα_pos.le)
        rw [le_div_iff₀ hα_pos] at hfl; linarith only [hfl]
      have hψ2 : ψ ≤ α := by
        dsimp [ψ, k]
        have hfl := (Nat.lt_floor_add_one (φ / α)).le
        rw [div_le_iff₀ hα_pos] at hfl
        rw [add_mul, one_mul] at hfl
        linarith only [hfl]
      have hsub : rotMap c (-((k : ℝ) * α)) x - c = rotLM (-((k : ℝ) * α)) (x - c) := by
        change (c + rotLM (-((k : ℝ) * α)) (x - c)) - c = rotLM (-((k : ℝ) * α)) (x - c)
        rw [add_sub_cancel_left]
      have hrot_c := hinner_rot (-((k : ℝ) * α)) (x - c)
      have h0 : inner ℝ (rotMap c (-((k : ℝ) * α)) x - c) b0 = ‖x - c‖ * Real.cos ψ := by
        rw [hsub, hrot_c.1, hfc, hfs, Real.cos_neg, Real.sin_neg]
        dsimp [ψ]; rw [Real.cos_sub]; ring
      have h1 : inner ℝ (rotMap c (-((k : ℝ) * α)) x - c) b1 = ‖x - c‖ * Real.sin ψ := by
        rw [hsub, hrot_c.2, hfc, hfs, Real.cos_neg, Real.sin_neg]
        dsimp [ψ]; rw [Real.sin_sub]; ring
      constructor
      · rw [h1]
        exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hψ1 (hψ2.trans hα_le))
      · change 0 ≤ inner ℝ (rotMap c (-((k : ℝ) * α)) x - c) (Real.sin α • b0 - Real.cos α • b1)
        rw [inner_sub_right, inner_smul_right, inner_smul_right, h0, h1]
        have : Real.sin α * (‖x - c‖ * Real.cos ψ) - Real.cos α * (‖x - c‖ * Real.sin ψ) =
            ‖x - c‖ * Real.sin (α - ψ) := by rw [Real.sin_sub α ψ]; ring
        rw [this]
        exact mul_nonneg (norm_nonneg _)
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hψ2]) (by linarith only [hψ1, hα_le]))

/- Case 3: m-fold rotationally symmetric (m ≥ 2, n = m or n = 2*m) -/

private lemma rotMap_preserves_iter {P : Set Plane} {c : Plane} {α : ℝ}
    (hrot : rotMap c α '' P = P) : ∀ k : ℕ, rotMap c ((k : ℝ) * α) '' P = P
  | 0 => by simp [rotMap_zero]
  | k + 1 => by
    have hcomp : rotMap c (((k + 1 : ℕ) : ℝ) * α) '' P =
        rotMap c α '' (rotMap c ((k : ℝ) * α) '' P) := by
      rw [← image_comp]
      congr 1; funext x
      simp only [Function.comp_apply, rotMap_comp]
      have hα : ((k + 1 : ℕ) : ℝ) * α = α + (k : ℝ) * α := by push_cast; ring
      rw [hα]
    rw [hcomp, rotMap_preserves_iter hrot k, hrot]

private lemma case_rot {P : Set Plane} (hcomp : IsCompact P) (hconv : Convex ℝ P)
    (hne : (interior P).Nonempty) {m n : ℕ} (hm : 2 ≤ m) (hn : n = m ∨ n = 2 * m)
    {c : Plane} (hrot : rotMap c (2 * Real.pi / m) '' P = P) :
    ∃ Q : Fin n → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = P ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, perimeter (Q i) = perimeter (Q j)) := by
  have hc : c ∈ interior P := center_mem_interior_of_rot hconv hne hm hrot
  let b0 : Plane := pt 1 0
  let b1 : Plane := pt 0 1
  have hb0 : ‖b0‖ = 1 := by
    have hsq : ‖b0‖ ^ 2 = 1 := by rw [norm_plane_sq]; simp [b0, pt_apply_zero, pt_apply_one]
    nlinarith [norm_nonneg b0]
  have hb1 : ‖b1‖ = 1 := by
    have hsq : ‖b1‖ ^ 2 = 1 := by rw [norm_plane_sq]; simp [b1, pt_apply_zero, pt_apply_one]
    nlinarith [norm_nonneg b1]
  have hb01 : inner ℝ b0 b1 = 0 := by rw [inner_plane]; simp [b0, b1, pt_apply_zero, pt_apply_one]
  have hdet : b0 0 * b1 1 - b0 1 * b1 0 = 1 := by simp [b0, b1, pt_apply_zero, pt_apply_one]
  have ⟨hW_comp, hW_conv, hW_int, hdisj, hcovC⟩ :=
    sector_partition hcomp hconv hm hc hb0 hb1 hb01 hdet
  set α := 2 * Real.pi / m
  set C₀ : Set Plane := {x | 0 ≤ inner ℝ (x - c) b1 ∧
      0 ≤ inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1)}
  set W₀ : Set Plane := P ∩ C₀
  let e : Fin m → (Plane ≃ᵢ Plane) := fun i => rotMap c ((i.val : ℝ) * α)
  have he_img (i : Fin m) : e i '' W₀ = P ∩ (e i '' C₀) := by
    dsimp [W₀]
    rw [image_inter (e i).injective, rotMap_preserves_iter hrot i.val]
  have hdisj' : ∀ i j : Fin m, i ≠ j → Disjoint (interior (e i '' W₀)) (interior (e j '' W₀)) := by
    intro i j hij
    rw [he_img i, he_img j]
    exact hdisj i j hij
  have hcov : (⋃ i : Fin m, e i '' W₀) = P := by
    ext x
    simp only [mem_iUnion, he_img, mem_inter_iff]
    constructor
    · rintro ⟨i, hxP, _⟩; exact hxP
    · intro hxP
      obtain ⟨i, hi⟩ := hcovC x
      refine ⟨i, hxP, rotMap c (-((i.val : ℝ) * α)) x, hi, ?_⟩
      change rotMap c ((i.val : ℝ) * α) (rotMap c (-((i.val : ℝ) * α)) x) = x
      rw [rotMap_comp, add_neg_cancel, rotMap_zero]
  rcases hn with rfl | rfl
  · refine ⟨fun i => e i '' W₀, ?_, hdisj', hcov, ?_, ?_⟩
    · intro i
      exact ⟨hW_comp.image (e i).continuous, affineIsom_convex c (rotLin ((i.val : ℝ) * α)) hW_conv⟩
    · intro i j
      dsimp only [e, rotMap]
      rw [volume_image_affineIsom c (rotLin _) W₀, volume_image_affineIsom c (rotLin _) W₀]
    · intro i j
      rw [perimeter_image_isom (e i) W₀, perimeter_image_isom (e j) W₀]
  · exact double_partition_of_isom e
      (fun i _ hQ => affineIsom_convex c (rotLin ((i.val : ℝ) * α)) hQ)
      (fun i Q => volume_image_affineIsom c (rotLin ((i.val : ℝ) * α)) Q)
      hW_comp hW_conv hW_int hdisj' hcov

/- Case 4: Dihedrally D_m-symmetric (m ≥ 1, n = 4*m) -/

private lemma case_dihedral {P : Set Plane} (hcomp : IsCompact P) (hconv : Convex ℝ P)
    (hne : (interior P).Nonempty) {m : ℕ} (hm : 1 ≤ m) {c u : Plane} (hu : ‖u‖ = 1)
    (hrefl : reflMap c u hu '' P = P) (hrot : rotMap c (2 * Real.pi / m) '' P = P) :
    ∃ Q : Fin (4 * m) → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = P ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, perimeter (Q i) = perimeter (Q j)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · -- m = 1, n = 4: bisect one half-space of the reflection axis
    let ρ := reflMap c u hu
    let H₀ : Set Plane := {x | 0 ≤ inner ℝ (x - c) u}
    let W₀ : Set Plane := P ∩ H₀
    have hH₀_cl : IsClosed H₀ :=
      isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
    have hH₀_conv : Convex ℝ H₀ := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ inner ℝ ((a • x + b • y) - c) u
      have hsub : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
        have hc' : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
        calc (a • x + b • y) - c = (a • x + b • y) - (a • c + b • c) := by rw [hc']
          _ = a • (x - c) + b • (y - c) := by module
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hρ_inner (x : Plane) : inner ℝ (ρ x - c) u = -inner ℝ (x - c) u := by
      have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have hsub : ρ x - c = (x - c) - (2 * inner ℝ (x - c) u) • u := by
        rw [reflMap_apply]; abel
      rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu2]; ring
    have hW₀_int : (interior W₀).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      have hopen : IsOpen (interior P ∩ {y | 0 < inner ℝ (y - c) u}) :=
        isOpen_interior.inter (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))
      have hsub : interior P ∩ {y | 0 < inner ℝ (y - c) u} ⊆ W₀ :=
        fun y ⟨hy1, hy2⟩ => ⟨interior_subset hy1, show 0 ≤ inner ℝ (y - c) u from le_of_lt hy2⟩
      rcases lt_trichotomy (inner ℝ (x - c) u) 0 with hlt | heq | hgt
      · refine ⟨ρ x, interior_maximal hsub hopen ⟨?_, ?_⟩⟩
        · have : ρ '' interior P = interior P := by rw [← isom_image_interior, hrefl]
          rw [← this]; exact ⟨x, hx, rfl⟩
        · change 0 < inner ℝ (ρ x - c) u; rw [hρ_inner]; linarith
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        refine ⟨x + (ε / 2) • u, interior_maximal hsub hopen ⟨hball ?_, ?_⟩⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2)]; linarith
        · change 0 < inner ℝ (x + (ε / 2) • u - c) u
          have : x + (ε / 2) • u - c = (x - c) + (ε / 2) • u := by abel
          rw [this, inner_add_left, inner_smul_left, RCLike.conj_to_real, hu2, heq]; linarith
      · exact ⟨x, interior_maximal hsub hopen ⟨hx, hgt⟩⟩
    let e : Fin 2 → (Plane ≃ᵢ Plane) := fun i =>
      if i.val = 0 then affineIsom c (LinearIsometryEquiv.refl ℝ Plane) else ρ
    have he_conv : ∀ i, ∀ {Q : Set Plane}, Convex ℝ Q → Convex ℝ (e i '' Q) := by
      intro i Q hQ; dsimp [e]; split_ifs
      · exact affineIsom_convex c _ hQ
      · exact affineIsom_convex c (reflLin u hu) hQ
    have he_vol : ∀ i, ∀ Q : Set Plane, volume (e i '' Q) = volume Q := by
      intro i Q; dsimp [e]; split_ifs
      · exact volume_image_affineIsom c _ Q
      · exact volume_image_affineIsom c (reflLin u hu) Q
    have he0_eq : e 0 '' W₀ = W₀ := by
      ext x; simp [e, affineIsom]
    have he1_eq : e 1 '' W₀ = P ∩ {x | inner ℝ (x - c) u ≤ 0} := by
      ext x
      have h1 : (1 : Fin 2).val ≠ 0 := by decide
      simp only [e, h1, ↓reduceIte, mem_image, W₀, H₀, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨y, ⟨hyP, hyH⟩, rfl⟩
        exact ⟨hrefl ▸ ⟨y, hyP, rfl⟩, by rw [hρ_inner]; linarith⟩
      · rintro ⟨hxP, hxH⟩
        have hρxP : ρ x ∈ P := hrefl ▸ ⟨x, hxP, rfl⟩
        have hρρ : ρ (ρ x) = x := by
          change c + reflLM u ((c + reflLM u (x - c)) - c) = x
          rw [add_sub_cancel_left, reflLM_self u hu]; abel
        exact ⟨ρ x, ⟨hρxP, by rw [hρ_inner]; linarith⟩, hρρ⟩
    have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (interior (e i '' W₀)) (interior (e j '' W₀)) := by
      have h01 : Disjoint (interior (e 0 '' W₀)) (interior (e 1 '' W₀)) := by
        rw [he0_eq, he1_eq, disjoint_left]
        intro x hx0 hx1
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx0
        have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        have hmem : x - (ε / 2) • u ∈ W₀ := interior_subset (hball (by
          rw [mem_ball, dist_eq_norm]
          have : x - (ε / 2) • u - x = -((ε / 2) • u) := by abel
          rw [this, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs,
            abs_of_pos (by linarith : 0 < ε / 2)]; linarith))
        have h1 : 0 ≤ inner ℝ (x - (ε / 2) • u - c) u := hmem.2
        have hsub : x - (ε / 2) • u - c = (x - c) - (ε / 2) • u := by abel
        rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu2, mul_one] at h1
        have h2 : inner ℝ (x - c) u ≤ 0 := (interior_subset hx1).2
        linarith
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h01.symm
      · exact absurd rfl hij
    have hcov : (⋃ i : Fin 2, e i '' W₀) = P := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · change x ∈ e 0 '' W₀ at hi; rw [he0_eq] at hi; exact hi.1
        · change x ∈ e 1 '' W₀ at hi; rw [he1_eq] at hi; exact hi.1
      · intro hxP
        rcases le_total 0 (inner ℝ (x - c) u) with h | h
        · exact ⟨0, by rw [he0_eq]; exact ⟨hxP, h⟩⟩
        · exact ⟨1, by rw [he1_eq]; exact ⟨hxP, h⟩⟩
    simpa only [mul_one] using double_partition_of_isom e he_conv he_vol
      (hcomp.inter_right hH₀_cl) (hconv.inter hH₀_conv) hW₀_int hdisj hcov
  · -- m ≥ 2, n = 4 * m: split into 2 * m fundamental wedges of angle π / m and bisect!
    have hm_ge2 : 2 ≤ m := by omega
    have hc : c ∈ interior P := center_mem_interior_of_rot hconv hne hm_ge2 hrot
    let b0 : Plane := pt (u 1) (-u 0)
    let b1 : Plane := u
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := norm_plane_sq u; rw [hu, one_pow] at this; linarith
    have hb0 : ‖b0‖ = 1 := by
      have hsq : ‖b0‖ ^ 2 = 1 := by
        rw [norm_plane_sq]; simp only [b0, pt_apply_zero, pt_apply_one, neg_sq]; linarith
      nlinarith [norm_nonneg b0]
    have hb1 : ‖b1‖ = 1 := hu
    have hb01 : inner ℝ b0 b1 = 0 := by
      rw [inner_plane]; simp only [b0, b1, pt_apply_zero, pt_apply_one]; ring
    have hdet : b0 0 * b1 1 - b0 1 * b1 0 = 1 := by
      simp only [b0, b1, pt_apply_zero, pt_apply_one]; linarith
    have hM : 2 ≤ 2 * m := by omega
    have ⟨hW_comp, hW_conv, hW_int, hdisj_sec, hcovC⟩ :=
      sector_partition hcomp hconv hM hc hb0 hb1 hb01 hdet
    set α : ℝ := 2 * Real.pi / ((2 * m : ℕ) : ℝ)
    have h2α : 2 * α = 2 * Real.pi / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      dsimp [α]; push_cast; field_simp [hm_ne]
    set C₀ : Set Plane := {x | 0 ≤ inner ℝ (x - c) b1 ∧
        0 ≤ inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1)}
    set W₀ : Set Plane := P ∩ C₀
    -- Show rotMap c α ∘ reflMap c u hu maps C₀ onto C₀!
    have hrefl_cone : (rotMap c α ∘ reflMap c u hu) '' C₀ = C₀ := by
      have hmap_inner (v : Plane) :
          inner ℝ (rotLM α (reflLM u v)) b1 = inner ℝ v (Real.sin α • b0 - Real.cos α • b1) ∧
          inner ℝ (rotLM α (reflLM u v)) (Real.sin α • b0 - Real.cos α • b1) = inner ℝ v b1 := by
        have hdecomp : v = inner ℝ v b0 • b0 + inner ℝ v b1 • b1 := by
          apply plane_ext
          · simp only [inner_plane, b0, b1, pt_apply_zero, pt_apply_one,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc v 0 = v 0 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2, mul_one]
              _ = (v 0 * u 1 + v 1 * -u 0) * u 1 + (v 0 * u 0 + v 1 * u 1) * u 0 := by ring
          · simp only [inner_plane, b0, b1, pt_apply_zero, pt_apply_one,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc v 1 = v 1 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2, mul_one]
              _ = (v 0 * u 1 + v 1 * -u 0) * -u 0 + (v 0 * u 0 + v 1 * u 1) * u 1 := by ring
        have hrb0 : reflLM u b0 = b0 := by
          change b0 - (2 * inner ℝ b0 b1) • b1 = b0
          rw [hb01, mul_zero, zero_smul, sub_zero]
        have hrb1 : reflLM u b1 = -b1 := by
          have hb11 : inner ℝ b1 b1 = 1 := by rw [real_inner_self_eq_norm_sq, hb1, one_pow]
          change b1 - (2 * inner ℝ b1 b1) • b1 = -b1
          rw [hb11, mul_one]
          module
        have hrot_b0 : rotLM α b0 = Real.cos α • b0 + Real.sin α • b1 := by
          apply plane_ext
          · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, b0, b1, pt_apply_zero, pt_apply_one,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, b0, b1, pt_apply_zero, pt_apply_one,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hrot_b1 : rotLM α b1 = -Real.sin α • b0 + Real.cos α • b1 := by
          apply plane_ext
          · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, b0, b1, pt_apply_zero, pt_apply_one,
              PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
          · simp only [rotLM, LinearMap.coe_mk, AddHom.coe_mk, b0, b1, pt_apply_zero, pt_apply_one,
              PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
        have hval : rotLM α (reflLM u v) =
            (Real.cos α * inner ℝ v b0 + Real.sin α * inner ℝ v b1) • b0 +
            (Real.sin α * inner ℝ v b0 - Real.cos α * inner ℝ v b1) • b1 := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, map_smul, hrb0, hrb1, map_add, map_smul, map_smul, map_neg,
            hrot_b0, hrot_b1]
          module
        have hb00 : inner ℝ b0 b0 = 1 := by rw [real_inner_self_eq_norm_sq, hb0, one_pow]
        have hb11 : inner ℝ b1 b1 = 1 := by rw [real_inner_self_eq_norm_sq, hb1, one_pow]
        have hb10 : inner ℝ b1 b0 = 0 := by rw [real_inner_comm, hb01]
        have hcs := Real.sin_sq_add_cos_sq α
        constructor
        · rw [hval, inner_add_left, inner_smul_left, inner_smul_left, hb01, hb11,
            inner_sub_right, inner_smul_right, inner_smul_right]
          simp only [RCLike.conj_to_real, mul_zero, mul_one, zero_add]
        · rw [hval, inner_sub_right, inner_smul_right, inner_smul_right,
            inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
            inner_smul_left, inner_smul_left, hb00, hb11, hb01, hb10]
          simp only [RCLike.conj_to_real, mul_one, mul_zero, add_zero, zero_add]
          calc Real.sin α * (Real.cos α * inner ℝ v b0 + Real.sin α * inner ℝ v b1) -
                Real.cos α * (Real.sin α * inner ℝ v b0 - Real.cos α * inner ℝ v b1)
              = (Real.sin α ^ 2 + Real.cos α ^ 2) * inner ℝ v b1 := by ring
            _ = inner ℝ v b1 := by rw [hcs, one_mul]
      have hinv (x : Plane) : rotMap c α (reflMap c u hu (rotMap c α (reflMap c u hu x))) = x := by
        have h1 : ∀ y : Plane, rotMap c α (reflMap c u hu y) - c = rotLM α (reflLM u (y - c)) := by
          intro y
          change (c + rotLM α ((c + reflLM u (y - c)) - c)) - c = rotLM α (reflLM u (y - c))
          rw [add_sub_cancel_left, add_sub_cancel_left]
        have hsub : rotMap c α (reflMap c u hu (rotMap c α (reflMap c u hu x))) - c = x - c := by
          rw [h1, h1]
          have hpair1 := hmap_inner (x - c)
          have hpair2 := hmap_inner (rotLM α (reflLM u (x - c)))
          have h0 : inner ℝ (rotLM α (reflLM u (rotLM α (reflLM u (x - c))))) b1 = inner ℝ (x - c) b1 := by
            rw [hpair2.1, hpair1.2]
          have h2 : inner ℝ (rotLM α (reflLM u (rotLM α (reflLM u (x - c))))) (Real.sin α • b0 - Real.cos α • b1) =
              inner ℝ (x - c) (Real.sin α • b0 - Real.cos α • b1) := by
            rw [hpair2.2, hpair1.1]
          have hsin_ne : Real.sin α ≠ 0 := by
            have hM_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
            have hα_pos : 0 < α := div_pos Real.two_pi_pos hM_pos
            have hα_lt : α < Real.pi := by
              dsimp [α]; rw [div_lt_iff₀ hM_pos]
              have : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
              nlinarith [Real.pi_pos]
            exact (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
          rw [inner_sub_right, inner_smul_right, inner_smul_right,
            inner_sub_right, inner_smul_right, inner_smul_right, h0] at h2
          have hb0_eq : inner ℝ (rotLM α (reflLM u (rotLM α (reflLM u (x - c))))) b0 = inner ℝ (x - c) b0 :=
            mul_left_cancel₀ hsin_ne (by linarith)
          have hdecomp (v : Plane) : v = inner ℝ v b0 • b0 + inner ℝ v b1 • b1 := by
            apply plane_ext
            · simp only [inner_plane, b0, b1, pt_apply_zero, pt_apply_one,
                PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              calc v 0 = v 0 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2, mul_one]
                _ = (v 0 * u 1 + v 1 * -u 0) * u 1 + (v 0 * u 0 + v 1 * u 1) * u 0 := by ring
            · simp only [inner_plane, b0, b1, pt_apply_zero, pt_apply_one,
                PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              calc v 1 = v 1 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2, mul_one]
                _ = (v 0 * u 1 + v 1 * -u 0) * -u 0 + (v 0 * u 0 + v 1 * u 1) * u 1 := by ring
          calc rotLM α (reflLM u (rotLM α (reflLM u (x - c))))
              = inner ℝ (rotLM α (reflLM u (rotLM α (reflLM u (x - c))))) b0 • b0 +
                inner ℝ (rotLM α (reflLM u (rotLM α (reflLM u (x - c))))) b1 • b1 := hdecomp _
            _ = inner ℝ (x - c) b0 • b0 + inner ℝ (x - c) b1 • b1 := by rw [hb0_eq, h0]
            _ = x - c := (hdecomp (x - c)).symm
        calc rotMap c α (reflMap c u hu (rotMap c α (reflMap c u hu x)))
            = (rotMap c α (reflMap c u hu (rotMap c α (reflMap c u hu x))) - c) + c := by abel
          _ = (x - c) + c := by rw [hsub]
          _ = x := by abel
      ext y
      simp only [mem_image, Function.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hsub : rotMap c α (reflMap c u hu x) - c = rotLM α (reflLM u (x - c)) := by
          change (c + rotLM α ((c + reflLM u (x - c)) - c)) - c = rotLM α (reflLM u (x - c))
          rw [add_sub_cancel_left, add_sub_cancel_left]
        have hp := hmap_inner (x - c)
        exact ⟨by rw [hsub, hp.1]; exact hx.2, by rw [hsub, hp.2]; exact hx.1⟩
      · intro hy
        refine ⟨rotMap c α (reflMap c u hu y), ?_, hinv y⟩
        have hsub : rotMap c α (reflMap c u hu y) - c = rotLM α (reflLM u (y - c)) := by
          change (c + rotLM α ((c + reflLM u (y - c)) - c)) - c = rotLM α (reflLM u (y - c))
          rw [add_sub_cancel_left, add_sub_cancel_left]
        have hp := hmap_inner (y - c)
        exact ⟨by rw [hsub, hp.1]; exact hy.2, by rw [hsub, hp.2]; exact hy.1⟩
    -- Define the 2 * m symmetry isometries in D_m
    let eL : Fin (2 * m) → (Plane ≃ₗᵢ[ℝ] Plane) := fun i =>
      if i.val % 2 = 0 then rotLin ((i.val : ℝ) * α)
      else (reflLin u hu).trans (rotLin (((i.val + 1 : ℕ) : ℝ) * α))
    let e : Fin (2 * m) → (Plane ≃ᵢ Plane) := fun i => affineIsom c (eL i)
    have he_P (i : Fin (2 * m)) : e i '' P = P := by
      dsimp [e, eL]
      split_ifs with heven
      · let k := i.val / 2
        have hik : (i.val : ℝ) * α = (k : ℝ) * (2 * Real.pi / m) := by
          have hk : i.val = 2 * k := by omega
          rw [hk, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (k : ℝ), mul_assoc, h2α]
        change rotMap c ((i.val : ℝ) * α) '' P = P
        rw [hik]
        exact rotMap_preserves_iter hrot k
      · let k := (i.val + 1) / 2
        have hik : ((i.val + 1 : ℕ) : ℝ) * α = (k : ℝ) * (2 * Real.pi / m) := by
          have hk : i.val + 1 = 2 * k := by omega
          rw [hk, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (k : ℝ), mul_assoc, h2α]
        have hcomp : affineIsom c ((reflLin u hu).trans (rotLin (((i.val + 1 : ℕ) : ℝ) * α))) '' P =
            rotMap c (((i.val + 1 : ℕ) : ℝ) * α) '' (reflMap c u hu '' P) := by
          rw [← image_comp]
          congr 1; funext x; simp [affineIsom, rotMap, reflMap]
        rw [hcomp, hrefl, hik]
        exact rotMap_preserves_iter hrot k
    have he_C (i : Fin (2 * m)) : e i '' C₀ = rotMap c ((i.val : ℝ) * α) '' C₀ := by
      dsimp [e, eL]
      split_ifs with heven
      · rfl
      · have hcomp : affineIsom c ((reflLin u hu).trans (rotLin (((i.val + 1 : ℕ) : ℝ) * α))) '' C₀ =
            rotMap c ((i.val : ℝ) * α) '' ((rotMap c α ∘ reflMap c u hu) '' C₀) := by
          rw [← image_comp]
          congr 1; funext x
          change c + rotLM (((i.val + 1 : ℕ) : ℝ) * α) (reflLM u (x - c)) =
            c + rotLM ((i.val : ℝ) * α) ((c + rotLM α ((c + reflLM u (x - c)) - c)) - c)
          rw [add_sub_cancel_left, add_sub_cancel_left, rotLM_comp]
          have hα : ((i.val + 1 : ℕ) : ℝ) * α = (i.val : ℝ) * α + α := by push_cast; ring
          rw [hα]
        rw [hcomp, hrefl_cone]
    have he_img (i : Fin (2 * m)) : e i '' W₀ = P ∩ (rotMap c ((i.val : ℝ) * α) '' C₀) := by
      dsimp [W₀]
      rw [image_inter (e i).injective, he_P i, he_C i]
    have hdisj' : ∀ i j : Fin (2 * m), i ≠ j →
        Disjoint (interior (e i '' W₀)) (interior (e j '' W₀)) := by
      intro i j hij
      rw [he_img i, he_img j]
      exact hdisj_sec i j hij
    have hcov : (⋃ i : Fin (2 * m), e i '' W₀) = P := by
      ext x
      simp only [mem_iUnion, he_img, mem_inter_iff]
      constructor
      · rintro ⟨i, hxP, _⟩; exact hxP
      · intro hxP
        obtain ⟨i, hi⟩ := hcovC x
        refine ⟨i, hxP, rotMap c (-((i.val : ℝ) * α)) x, hi, ?_⟩
        rw [rotMap_comp, add_neg_cancel, rotMap_zero]
    have h4m : 4 * m = 2 * (2 * m) := by omega
    rw [h4m]
    exact double_partition_of_isom e
      (fun i _ hQ => affineIsom_convex c (eL i) hQ)
      (fun i Q => volume_image_affineIsom c (eL i) Q)
      hW_comp hW_conv hW_int hdisj' hcov

end OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1

theorem OMA.solution : OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H1 := by
  intro S hne n hn hcase
  let P : Set Plane := convexHull ℝ (S : Set Plane)
  have hcomp : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet
  have hconv : Convex ℝ P := convex_convexHull ℝ (S : Set Plane)
  rcases hcase with hle2 | hpara | hrot | hdih
  · -- Case 1: n ≤ 2
    have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · refine ⟨fun _ => P, fun _ => ⟨hcomp, hconv⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
        by ext x; simp [P], fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨Q₀, Q₁, h0c, h0v, h1c, h1v, hdisj, hunion, hvol, hper⟩ :=
        OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.fair_bisection hcomp hconv hne
      let Q : Fin 2 → Set Plane := fun i => if i.val = 0 then Q₀ else Q₁
      refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [Q, h0c, h0v, h1c, h1v]
      · intro i j hij; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [Q] using hdisj
        · simpa [Q] using hdisj.symm
        · exact absurd rfl hij
      · ext x; simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i <;> simp [Q] at hi
          · change x ∈ P; rw [← hunion]; exact Or.inl hi
          · change x ∈ P; rw [← hunion]; exact Or.inr hi
        · intro hx
          have hx' : x ∈ Q₀ ∪ Q₁ := by change x ∈ P at hx; rwa [← hunion] at hx
          rcases hx' with h0 | h1
          · exact ⟨0, by simpa [Q] using h0⟩
          · exact ⟨1, by simpa [Q] using h1⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp [Q, hvol]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [Q, hper]
  · -- Case 2: Parallelogram
    obtain ⟨c, u, v, hli, hP⟩ := hpara
    exact OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.case_parallelogram
      hn c u v hli hP
  · -- Case 3: m-fold rotationally symmetric
    obtain ⟨m, hm, hnm, c, hrot⟩ := hrot
    have hrot' : OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.rotMap c
        (2 * Real.pi / m) '' P = P := hrot
    exact OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.case_rot
      hcomp hconv hne hm hnm hrot'
  · -- Case 4: Dihedrally D_m-symmetric
    obtain ⟨m, hm, rfl, c, u, hu, hrefl, hrot⟩ := hdih
    have hrefl' : OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.reflMap c u hu '' P = P := by
      convert hrefl using 1
      congr 1; funext x
      exact OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.reflMap_apply c u hu x
    have hrot' : OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.rotMap c
        (2 * Real.pi / m) '' P = P := hrot
    exact OMA.P_opg_textbf_convex_fair_partitions_of_convex_polygons_R1_H1.case_dihedral
      hcomp hconv hne hm hu hrefl' hrot'

