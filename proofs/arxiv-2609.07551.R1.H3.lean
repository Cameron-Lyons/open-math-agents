import OMAReductions.R_arxiv_2609_07551_R1
import Mathlib

/-!
# Proof of `arxiv-2609.07551.R1.H3`

Given a smooth cubic-symmetric midpoint-invariant connection tensor field `K` on an open set `Ω`
in `ℝ^d`, a ball `B(p, s) ⊆ Ω`, and a nonzero submodule `D` along which `K` is invariant and
for which `D` is an ideal of each pointwise algebra `K y`, we project `K` onto the orthogonal
complement `Dᗮ ≃ₗᵢ[ℝ] ℝ^m` (`m = finrank ℝ Dᗮ < d`).

Cubic symmetry forces `K y` to preserve `Dᗮ` on `B(p, s)`, so the projected tensor field
`L(w)(u, v) = π (K (p + ι w) (ι u) (ι v))` is smooth, cubic-symmetric, and midpoint-invariant
on `B(0, s)` (geodesics of `±L` lift via `t ↦ p + ι (γ t)` to geodesics of `±K`). Finally,
if `L` is constant on `B(0, s)`, differentiating `t ↦ L (t • w) u v` at `t = 0` shows that
`π ((fderiv ℝ K p (ι w)) (ι u) (ι v)) = 0`, and cubic symmetry of `fderiv ℝ K p l` together
with the ideal and invariance hypotheses forces `fderiv ℝ K p = 0`.
-/

namespace OMA.P_arxiv_2609_07551_R1_H3

open OMA.S_arxiv_2609_07551 OMA.R_arxiv_2609_07551_R1
open Set Metric
open scoped ContDiff InnerProductSpace

/-- The Fréchet derivative of a smooth cubic-symmetric connection tensor field is itself
cubic-symmetric in every direction. -/
private lemma cubicSymmetric_fderiv {d : ℕ} {Ω : Set (Space d)}
    {K : Space d → ConnectionTensor d}
    (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (hsym : ∀ x ∈ Ω, CubicSymmetric (K x)) {p : Space d} (hp : p ∈ Ω) (l : Space d) :
    CubicSymmetric (fderiv ℝ K p l) := by
  have hdiffK : DifferentiableAt ℝ K p :=
    (hK.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hp)
  have hder_eval : ∀ u v w : Space d,
      fderiv ℝ (fun y : Space d => inner ℝ (K y u v) w) p l =
        inner ℝ ((fderiv ℝ K p l) u v) w := by
    intro u v w
    have h1 := hdiffK.hasFDerivAt.clm_apply (hasFDerivAt_const u p)
    have h2 := h1.clm_apply (hasFDerivAt_const v p)
    have h3 := h2.inner ℝ (hasFDerivAt_const w p)
    rw [h3.fderiv]
    simp
  intro u v w
  constructor
  · have hzero : (fun y : Space d => inner ℝ (K y u v) w) =ᶠ[nhds p]
        (fun y : Space d => inner ℝ (K y v u) w) := by
      filter_upwards [hΩ.mem_nhds hp] with y hy
      exact (hsym y hy u v w).1
    have hfeq := congrArg (fun f : Space d →L[ℝ] ℝ => f l) hzero.fderiv_eq
    rwa [hder_eval u v w, hder_eval v u w] at hfeq
  · have hzero : (fun y : Space d => inner ℝ (K y u v) w) =ᶠ[nhds p]
        (fun y : Space d => inner ℝ (K y u w) v) := by
      filter_upwards [hΩ.mem_nhds hp] with y hy
      exact (hsym y hy u v w).2
    have hfeq := congrArg (fun f : Space d →L[ℝ] ℝ => f l) hzero.fderiv_eq
    rwa [hder_eval u v w, hder_eval u w v] at hfeq

/-- If `K` is cubic-symmetric and `D` is an ideal of `K`, then `K` preserves `Dᗮ`. -/
private lemma mem_orthogonal_of_ideal {d : ℕ} {T : ConnectionTensor d}
    (hsym : CubicSymmetric T) {D : Submodule ℝ (Space d)}
    (hideal : ∀ z ∈ D, ∀ v : Space d, T z v ∈ D)
    {u v : Space d} (hu : u ∈ Dᗮ) (hv : v ∈ Dᗮ) :
    T u v ∈ Dᗮ := by
  rw [Submodule.mem_orthogonal']
  intro z hz
  have h1 : inner ℝ (T u v) z = inner ℝ v (T z u) := by
    calc inner ℝ (T u v) z = inner ℝ (T u z) v := (hsym u v z).2
      _ = inner ℝ (T z u) v := (hsym u z v).1
      _ = inner ℝ v (T z u) := real_inner_comm _ _
  rw [h1]
  rw [Submodule.mem_orthogonal'] at hv
  exact hv (T z u) (hideal z hz u)

/-- Projection of a connection tensor on `Space d` to `Space m` via `ι` and `π`. -/
private noncomputable def projTensor {d m : ℕ}
    (ι : Space m →ₗᵢ[ℝ] Space d) (π : Space d →L[ℝ] Space m)
    (T : ConnectionTensor d) : ConnectionTensor m :=
  ({ toFun := fun u : Space m =>
      ({ toFun := fun v : Space m => π (T (ι u) (ι v))
         map_add' := fun v1 v2 => by simp
         map_smul' := fun r v => by simp } : Space m →ₗ[ℝ] Space m).toContinuousLinearMap
     map_add' := fun u1 u2 => by apply ContinuousLinearMap.ext; intro v; simp
     map_smul' := fun r u => by apply ContinuousLinearMap.ext; intro v; simp } :
     Space m →ₗ[ℝ] (Space m →L[ℝ] Space m)).toContinuousLinearMap

private lemma projTensor_apply {d m : ℕ}
    (ι : Space m →ₗᵢ[ℝ] Space d) (π : Space d →L[ℝ] Space m)
    (T : ConnectionTensor d) (u v : Space m) :
    projTensor ι π T u v = π (T (ι u) (ι v)) := rfl

private lemma isBoundedLinearMap_projTensor {d m : ℕ}
    (ι : Space m →ₗᵢ[ℝ] Space d) (π : Space d →L[ℝ] Space m) :
    IsBoundedLinearMap ℝ (projTensor ι π) := by
  refine ⟨⟨fun T1 T2 => by
      apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
      simp [projTensor_apply],
    fun r T => by
      apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
      simp [projTensor_apply]⟩,
    ‖π‖ + 1, by positivity, fun T => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [projTensor_apply]
  calc ‖π (T (ι u) (ι v))‖
      ≤ ‖π‖ * ‖T (ι u) (ι v)‖ := π.le_opNorm _
    _ ≤ ‖π‖ * (‖T (ι u)‖ * ‖ι v‖) := by gcongr; exact (T (ι u)).le_opNorm _
    _ ≤ ‖π‖ * ((‖T‖ * ‖ι u‖) * ‖ι v‖) := by gcongr; exact T.le_opNorm _
    _ = ‖π‖ * ‖T‖ * ‖u‖ * ‖v‖ := by rw [ι.norm_map, ι.norm_map]; ring
    _ ≤ (‖π‖ + 1) * ‖T‖ * ‖u‖ * ‖v‖ := by gcongr; linarith

/-- Lifting a geodesic of `±L` via `t ↦ p + ι (γ t)` yields a geodesic of `±K`. -/
private lemma lift_geodesic {d m : ℕ} {Ω : Set (Space d)}
    {K : Space d → ConnectionTensor d} {L : Space m → ConnectionTensor m}
    (p : Space d) {s : ℝ} (hsub : ball p s ⊆ Ω)
    (ι : Space m →ₗᵢ[ℝ] Space d)
    (hinter : ∀ w ∈ ball (0 : Space m) s, ∀ u v : Space m,
      ι (L w u v) = K (p + ι w) (ι u) (ι v))
    {γ : ℝ → Space m} (hγ : Geodesic (ball 0 s) L γ) :
    Geodesic Ω K (fun t => p + ι (γ t)) := by
  rcases hγ with ⟨hmaps, hsmooth, heq⟩
  have hmaps' : MapsTo (fun t => p + ι (γ t)) (Icc 0 1) Ω := by
    intro t ht
    apply hsub
    have hmem : γ t ∈ ball (0 : Space m) s := hmaps ht
    rw [mem_ball, dist_eq_norm] at hmem ⊢
    simpa using hmem
  have hsmooth' : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun t => p + ι (γ t)) t := by
    intro t ht
    have haff : ContDiff ℝ 2 (fun w : Space m => p + ι w) :=
      contDiff_const.add ι.toContinuousLinearMap.contDiff
    exact haff.contDiffAt.comp t (hsmooth t ht)
  have hderiv1 : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv (fun τ => p + ι (γ τ)) t = ι (deriv γ t) := by
    intro t ht
    have hdiff : DifferentiableAt ℝ γ t := (hsmooth t ht).differentiableAt (by norm_num)
    have hι : HasDerivAt (fun τ => ι (γ τ)) (ι (deriv γ t)) t :=
      ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    exact (hι.const_add p).deriv
  have heq' : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv (fun τ => p + ι (γ τ))) t +
        K (p + ι (γ t)) (deriv (fun τ => p + ι (γ τ)) t) (deriv (fun τ => p + ι (γ τ)) t) = 0 := by
    intro t ht
    have hIoo : Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ht
    have hEq_d1 : deriv (fun τ => p + ι (γ τ)) =ᶠ[nhds t] (fun τ => ι (deriv γ τ)) := by
      filter_upwards [hIoo] with τ hτ
      exact hderiv1 τ (Ioo_subset_Icc_self hτ)
    have hdiff_dγ : DifferentiableAt ℝ (deriv γ) t := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ γ) t :=
        (hsmooth t (Ioo_subset_Icc_self ht)).fderiv_right (by norm_num)
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ γ) t := hfd.differentiableAt (by norm_num)
      exact hdiff_fd.clm_apply (differentiableAt_const (1 : ℝ))
    have hderiv2 : deriv (deriv (fun τ => p + ι (γ τ))) t = ι (deriv (deriv γ) t) := by
      rw [hEq_d1.deriv_eq]
      exact (ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff_dγ.hasDerivAt).deriv
    rw [hderiv2, hderiv1 t (Ioo_subset_Icc_self ht)]
    rw [← hinter (γ t) (hmaps (Ioo_subset_Icc_self ht)) (deriv γ t) (deriv γ t)]
    rw [← map_add, heq t ht, map_zero]
  exact ⟨hmaps', hsmooth', heq'⟩

theorem proof_H3 : OMA.R_arxiv_2609_07551_R1.H3 := by
  intro d Ω K hΩ hK_smooth hK_sym hK_mid p hp s hs hsub D hD_ne hblock
  let m : ℕ := Module.finrank ℝ Dᗮ
  have hm_lt : m < d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal D
    have hfin_d : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
    have hD_pos : 0 < Module.finrank ℝ D := Module.finrank_pos_iff_exists_ne_zero.mpr (by
      obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_ne
      exact ⟨⟨z, hz⟩, by simpa using hzne⟩)
    dsimp [m]
    omega
  -- Orthonormal basis b of Dᗮ and isometric embedding ι : Space m →ₗᵢ[ℝ] Space d
  let b : OrthonormalBasis (Fin m) ℝ Dᗮ := stdOrthonormalBasis ℝ Dᗮ
  let e : Space m ≃ₗᵢ[ℝ] Dᗮ := b.repr.symm
  let ι : Space m →ₗᵢ[ℝ] Space d := Dᗮ.subtypeₗᵢ.comp e.toLinearIsometry
  let π : Space d →L[ℝ] Space m :=
    ({ toFun := fun x : Space d =>
        (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => inner ℝ (b i : Space d) x)
       map_add' := fun x y => by ext i; simp [inner_add_right]
       map_smul' := fun r x => by ext i; simp [inner_smul_right] } :
       Space d →ₗ[ℝ] Space m).toContinuousLinearMap
  have hι_mem : ∀ u : Space m, ι u ∈ Dᗮ := fun u => (e u).property
  have hι_sum : ∀ u : Space m, ι u = ∑ i : Fin m, u i • (b i : Space d) := by
    intro u
    have h1 : e u = ∑ i : Fin m, u i • b i := by
      have h := b.sum_repr (e u)
      simpa [e] using h.symm
    change (e u : Space d) = _
    rw [h1]
    simp
  have hπ_apply : ∀ (x : Space d) (i : Fin m), π x i = inner ℝ (b i : Space d) x := fun _ _ => rfl
  have hinner_adj : ∀ (x : Space d) (u : Space m), inner ℝ (π x) u = inner ℝ x (ι u) := by
    intro x u
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hι_sum u, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_trivial, hπ_apply, real_inner_smul_right, real_inner_comm (b i : Space d) x]
  have hι_π_of_mem : ∀ x : Space d, x ∈ Dᗮ → ι (π x) = x := by
    intro x hx
    rw [hι_sum]
    have hrepr := b.sum_repr ⟨x, hx⟩
    have hval := congrArg Subtype.val hrepr
    simpa [hπ_apply, OrthonormalBasis.repr_apply_apply] using hval
  have hsurj_ι : ∀ x ∈ Dᗮ, ∃ u : Space m, ι u = x := fun x hx => ⟨π x, hι_π_of_mem x hx⟩
  -- Define L : Space m → ConnectionTensor m
  let L : Space m → ConnectionTensor m := fun w => projTensor ι π (K (p + ι w))
  have hball_map : ∀ w ∈ ball (0 : Space m) s, p + ι w ∈ ball p s := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    simpa using hw
  -- K (p + ι w) preserves Dᗮ
  have hinter : ∀ w ∈ ball (0 : Space m) s, ∀ u v : Space m,
      ι (L w u v) = K (p + ι w) (ι u) (ι v) := by
    intro w hw u v
    have hy : p + ι w ∈ ball p s := hball_map w hw
    have hmem : K (p + ι w) (ι u) (ι v) ∈ Dᗮ :=
      mem_orthogonal_of_ideal (hK_sym _ (hsub hy))
        (fun z hz v' => (hblock _ hy z hz).2.2 v') (hι_mem u) (hι_mem v)
    change ι (projTensor ι π (K (p + ι w)) u v) = K (p + ι w) (ι u) (ι v)
    rw [projTensor_apply]
    exact hι_π_of_mem _ hmem
  -- 1. Smoothness of L on ball 0 s
  have hL_smooth : ContDiffOn ℝ ∞ L (ball 0 s) := by
    have haff : ContDiffOn ℝ ∞ (fun w : Space m => p + ι w) (ball 0 s) :=
      (contDiff_const.add ι.toContinuousLinearMap.contDiff).contDiffOn
    have hmaps : MapsTo (fun w : Space m => p + ι w) (ball 0 s) Ω :=
      fun w hw => hsub (hball_map w hw)
    have hΦ : ContDiff ℝ ∞ (projTensor ι π) := (isBoundedLinearMap_projTensor ι π).contDiff
    exact hΦ.comp_contDiffOn (hK_smooth.comp haff hmaps)
  -- 2. Cubic symmetry of L on ball 0 s
  have hL_sym : ∀ w ∈ ball (0 : Space m) s, CubicSymmetric (L w) := by
    intro w hw u v z
    have hsym_K := hK_sym (p + ι w) (hsub (hball_map w hw)) (ι u) (ι v) (ι z)
    constructor
    · change inner ℝ (projTensor ι π (K (p + ι w)) u v) z =
        inner ℝ (projTensor ι π (K (p + ι w)) v u) z
      rw [projTensor_apply, projTensor_apply, hinner_adj, hinner_adj]
      exact hsym_K.1
    · change inner ℝ (projTensor ι π (K (p + ι w)) u v) z =
        inner ℝ (projTensor ι π (K (p + ι w)) u z) v
      rw [projTensor_apply, projTensor_apply, hinner_adj, hinner_adj]
      exact hsym_K.2
  -- 3. Midpoint invariance of L on ball 0 s
  have hL_mid : MidpointInvariant (ball 0 s) L := by
    intro w hw
    obtain ⟨δ, r, hδ, hr, hmid⟩ := hK_mid (p + ι w) (hsub (hball_map w hw))
    refine ⟨δ, r, hδ, hr, ?_⟩
    intro γ η hγ hη hγ0 h0eq h1eq hγ' hη'
    have hγ_lift : Geodesic Ω K (fun t => p + ι (γ t)) :=
      lift_geodesic p hsub ι hinter hγ
    have hinter_neg : ∀ w' ∈ ball (0 : Space m) s, ∀ u v : Space m,
        ι ((-L) w' u v) = (-K) (p + ι w') (ι u) (ι v) := by
      intro w' hw' u v
      change ι (-(L w' u v)) = -(K (p + ι w') (ι u) (ι v))
      rw [map_neg, hinter w' hw' u v]
    have hη_lift : Geodesic Ω (-K) (fun t => p + ι (η t)) :=
      lift_geodesic p hsub ι hinter_neg hη
    have hγ0' : p + ι (γ 0) ∈ ball (p + ι w) δ := by
      rw [mem_ball, dist_eq_norm] at hγ0 ⊢
      have hsub_eq : (p + ι (γ 0)) - (p + ι w) = ι (γ 0 - w) := by
        rw [map_sub]; abel
      rw [hsub_eq, ι.norm_map]
      exact hγ0
    have hdγ0 : deriv (fun t => p + ι (γ t)) 0 = ι (deriv γ 0) := by
      have hdiff : DifferentiableAt ℝ γ 0 := (hγ.2.1 0 (by simp)).differentiableAt (by norm_num)
      have hι : HasDerivAt (fun t => ι (γ t)) (ι (deriv γ 0)) 0 :=
        ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt
      exact (hι.const_add p).deriv
    have hdη0 : deriv (fun t => p + ι (η t)) 0 = ι (deriv η 0) := by
      have hdiff : DifferentiableAt ℝ η 0 := (hη.2.1 0 (by simp)).differentiableAt (by norm_num)
      have hι : HasDerivAt (fun t => ι (η t)) (ι (deriv η 0)) 0 :=
        ι.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt
      exact (hι.const_add p).deriv
    have hres := hmid (fun t => p + ι (γ t)) (fun t => p + ι (η t))
      hγ_lift hη_lift hγ0' (by rw [h0eq]) (by rw [h1eq])
      (by rw [hdγ0, ι.norm_map]; exact hγ')
      (by rw [hdη0, ι.norm_map]; exact hη')
    have hι_eq : ι (γ (1 / 2) + η (1 / 2)) = ι (γ 0 + γ 1) := by
      rw [map_add, map_add]
      have h1 : (p + ι (γ (1 / 2))) + (p + ι (η (1 / 2))) = (p + p) + (ι (γ (1 / 2)) + ι (η (1 / 2))) := by
        abel
      have h2 : (p + ι (γ 0)) + (p + ι (γ 1)) = (p + p) + (ι (γ 0) + ι (γ 1)) := by
        abel
      rw [h1, h2] at hres
      exact add_left_cancel hres
    exact ι.injective hι_eq
  -- 4. Constant L on ball 0 s implies fderiv ℝ K p = 0
  have htransfer : (∀ y ∈ ball (0 : Space m) s, ∀ z ∈ ball (0 : Space m) s, L y = L z) →
      fderiv ℝ K p = 0 := by
    intro hL_const
    have hdiffK : DifferentiableAt ℝ K p :=
      (hK_smooth.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hp)
    have hcomp0 : ∀ w u v : Space m, π ((fderiv ℝ K p (ι w)) (ι u) (ι v)) = 0 := by
      intro w u v
      -- Differentiate t ↦ π (K (p + t • ι w) (ι u) (ι v)) = L (t • w) u v at t = 0
      have hKuv : HasFDerivAt (fun y : Space d => K y (ι u) (ι v))
          ((K p (ι u)).comp (0 : Space d →L[ℝ] Space d) +
            ((K p).comp (0 : Space d →L[ℝ] Space d) + (fderiv ℝ K p).flip (ι u)).flip (ι v)) p :=
        (hdiffK.hasFDerivAt.clm_apply (hasFDerivAt_const (ι u) p)).clm_apply
          (hasFDerivAt_const (ι v) p)
      have hline : HasDerivAt (fun t : ℝ => p + t • ι w) (ι w) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • ι w) ((1 : ℝ) • ι w) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const (ι w)
        simpa using h1.const_add p
      have hKuv0 : HasFDerivAt (fun y : Space d => K y (ι u) (ι v))
          ((K p (ι u)).comp (0 : Space d →L[ℝ] Space d) +
            ((K p).comp (0 : Space d →L[ℝ] Space d) + (fderiv ℝ K p).flip (ι u)).flip (ι v))
          (p + (0 : ℝ) • ι w) := by
        rw [zero_smul, add_zero]
        exact hKuv
      have hcurve := hKuv0.comp_hasDerivAt (0 : ℝ) hline
      have hproj := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
      have hconst_ev : (fun t : ℝ => π (K (p + t • ι w) (ι u) (ι v))) =ᶠ[nhds (0 : ℝ)]
          fun _ => L 0 u v := by
        have hcont : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
        have hnhds : (fun t : ℝ => t • w) ⁻¹' ball (0 : Space m) s ∈ nhds (0 : ℝ) :=
          hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds (mem_ball_self hs))
        filter_upwards [hnhds] with t ht
        have heq_L : L (t • w) = L 0 := hL_const (t • w) ht 0 (mem_ball_self hs)
        have h1 : π (K (p + t • ι w) (ι u) (ι v)) = L (t • w) u v := by
          change π (K (p + t • ι w) (ι u) (ι v)) = projTensor ι π (K (p + ι (t • w))) u v
          rw [projTensor_apply, map_smul]
        rw [h1, heq_L]
      have hd0 : deriv (fun t : ℝ => π (K (p + t • ι w) (ι u) (ι v))) 0 = 0 := by
        rw [hconst_ev.deriv_eq, deriv_const]
      have hd1 := hproj.deriv.symm.trans hd0
      change π ((K p (ι u)) ((0 : Space d →L[ℝ] Space d) (ι w)) +
        ((K p) ((0 : Space d →L[ℝ] Space d) (ι w)) (ι v) +
          ((fderiv ℝ K p) (ι w)) (ι u) (ι v))) = 0 at hd1
      rw [zero_apply, map_zero, zero_add, map_zero, zero_apply, zero_add] at hd1
      exact hd1
    have hblock_p := hblock p (mem_ball_self hs)
    -- Show every inner product ⟪(fderiv ℝ K p l) a b, c⟫ = 0
    have hinner_zero : ∀ l a b c : Space d, inner ℝ ((fderiv ℝ K p l) a b) c = 0 := by
      intro l a b c
      -- Split l = l_D + l_O
      obtain ⟨lD, hlD, lO, hlO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) l
      rw [map_add, FunLike.coe_add, Pi.add_apply, FunLike.coe_add,
        Pi.add_apply, (hblock_p lD hlD).1]
      simp only [zero_apply, zero_add]
      have hsym_dK : CubicSymmetric (fderiv ℝ K p lO) :=
        cubicSymmetric_fderiv hΩ hK_smooth hK_sym hp lO
      have hkill_D : ∀ z ∈ D, ∀ x y : Space d,
          inner ℝ ((fderiv ℝ K p lO) z x) y = 0 ∧
          inner ℝ ((fderiv ℝ K p lO) x z) y = 0 ∧
          inner ℝ ((fderiv ℝ K p lO) x y) z = 0 := by
        intro z hz x y
        have h1 : (fderiv ℝ K p lO) z x = 0 := (hblock_p z hz).2.1 lO x
        refine ⟨by rw [h1, inner_zero_left], ?_, ?_⟩
        · rw [(hsym_dK x z y).1, h1, inner_zero_left]
        · rw [(hsym_dK x y z).2, (hsym_dK x z y).1, (hblock_p z hz).2.1 lO x, inner_zero_left]
      -- Split a, b, c into D + Dᗮ
      obtain ⟨aD, haD, aO, haO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) a
      obtain ⟨bD, hbD, bO, hbO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) b
      obtain ⟨cD, hcD, cO, hcO, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) c
      rw [map_add ((fderiv ℝ K p) lO) aD aO, FunLike.coe_add, Pi.add_apply,
        inner_add_left, (hkill_D aD haD _ _).1, zero_add]
      rw [map_add (((fderiv ℝ K p) lO) aO) bD bO, inner_add_left, (hkill_D bD hbD _ _).2.1, zero_add]
      rw [inner_add_right, (hkill_D cD hcD _ _).2.2, zero_add]
      -- Now lO, aO, bO, cO ∈ Dᗮ
      obtain ⟨w, rfl⟩ := hsurj_ι lO hlO
      obtain ⟨u, rfl⟩ := hsurj_ι aO haO
      obtain ⟨v, rfl⟩ := hsurj_ι bO hbO
      obtain ⟨z, rfl⟩ := hsurj_ι cO hcO
      rw [← hinner_adj, hcomp0 w u v, inner_zero_left]
    apply ContinuousLinearMap.ext; intro l
    apply ContinuousLinearMap.ext; intro a
    apply ContinuousLinearMap.ext; intro b
    have hnorm := hinner_zero l a b ((fderiv ℝ K p l) a b)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hnorm
    exact hnorm
  exact ⟨m, hm_lt, rfl, L, hL_smooth, hL_sym, hL_mid, htransfer⟩

end OMA.P_arxiv_2609_07551_R1_H3

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1.H3 :=
  OMA.P_arxiv_2609_07551_R1_H3.proof_H3
