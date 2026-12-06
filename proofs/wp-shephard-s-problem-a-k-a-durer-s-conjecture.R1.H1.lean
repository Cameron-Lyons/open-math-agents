import OMAReductions.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1

/-!
# Non-Overlapping Star Unfolding of Every Tetrahedron (`wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1.H1`)

We prove that every non-degenerate 3-simplex `P = convexHull ℝ S` (`S.card = 4`,
`0 ∈ interior P`) admits a non-overlapping edge unfolding into `ℝ²`.

Proof overview:
1. Enumerate the 4 vertices `v : Fin 4 → E3`. Since `0 ∈ interior P`, the three edge
   vectors `v 1 - v 0, v 2 - v 0, v 3 - v 0` span `E3`, hence form a basis and give
   affine barycentric coordinates `bary : E3 → Fin 4 → ℝ` characterizing `P`, all
   exposed faces `face I` (`I ⊆ Fin 4`), their affine dimensions `I.card - 1`, and
   strictly positive barycentric coordinates on every facet's `intrinsicInterior`.
2. Choose the star tree `U = {E₀₁, E₁₂, E₂₀}` of uncut edges bounding the base facet
   `F₃ = conv{v₀, v₁, v₂}`. The dual graph on the 4 facets is the star `K_{1,3}`,
   which is connected and acyclic (`IsTree`).
3. Embed `F₃` isometrically into `E2` as triangle `(a, b, c)`, and unfold each of
   the three side facets `F₂, F₀, F₁` across its shared edge with `F₃` onto the
   half-plane opposite the third base vertex.
4. Pairwise disjointness of the 4 open unfolded triangles:
   - The base `F₃` and each flap `F_k` (`k ∈ {0, 1, 2}`) lie on strictly opposite sides
     of their shared edge line.
   - Any two distinct flaps share a base vertex `v_m`. At `v_m`, the Gram determinant
     of the three linearly independent unit edge vectors in `ℝ³` is strictly positive,
     forcing the sum of the three incident face angles `α + β + γ < 2π`. Consequently,
     the two open unfolded angular sectors `(0, β)` and `(β + α, β + α + γ)` around the
     image of `v_m` are strictly disjoint in `ℝ²`.
-/

open Set MeasureTheory
open scoped Topology
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

namespace OMA.P_wp_shephard_R1_H1

/- ## Planar `2D` geometry and open-cone disjointness -/

private def det2 (a b : E2) : ℝ := a 0 * b 1 - a 1 * b 0

private def rot90 (a : E2) : E2 := WithLp.toLp 2 ![-(a 1), a 0]

private def refl2 (a : E2) : E2 := WithLp.toLp 2 ![a 0, -(a 1)]

private lemma inner_e2 (a b : E2) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_e2 (a : E2) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]
  ring

private lemma inner_rot90_self (a : E2) : inner ℝ a (rot90 a) = 0 := by
  rw [inner_e2]
  simp [rot90]
  ring

private lemma inner_rot90_left (a b : E2) : inner ℝ (rot90 a) b = det2 a b := by
  rw [inner_e2]
  simp [rot90, det2]
  ring

private lemma inner_rot90_right (a b : E2) : inner ℝ a (rot90 b) = -det2 a b := by
  rw [inner_e2]
  simp [rot90, det2]
  ring

private lemma inner_rot90_rot90 (a b : E2) : inner ℝ (rot90 a) (rot90 b) = inner ℝ a b := by
  rw [inner_e2, inner_e2]
  simp [rot90]
  ring

private lemma norm_rot90 (a : E2) : ‖rot90 a‖ = ‖a‖ := by
  have hsq : ‖rot90 a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2]
    simp [rot90]
    ring
  nlinarith [norm_nonneg (rot90 a), norm_nonneg a]

private lemma det2_symm (a b : E2) : det2 b a = -det2 a b := by
  unfold det2; ring

private lemma det2_add_right (a b c : E2) : det2 a (b + c) = det2 a b + det2 a c := by
  unfold det2; simp; ring

private lemma det2_add_left (a b c : E2) : det2 (a + b) c = det2 a c + det2 b c := by
  unfold det2; simp; ring

private lemma det2_smul_right (a : E2) (c : ℝ) (b : E2) : det2 a (c • b) = c * det2 a b := by
  unfold det2; simp; ring

private lemma det2_smul_left (c : ℝ) (a b : E2) : det2 (c • a) b = c * det2 a b := by
  unfold det2; simp; ring

private lemma det2_self (a : E2) : det2 a a = 0 := by
  unfold det2; ring

private lemma det2_rot90_right (a b : E2) : det2 a (rot90 b) = inner ℝ a b := by
  rw [inner_e2]; simp [det2, rot90]

private lemma det2_rot90_left (a b : E2) : det2 (rot90 a) b = -inner ℝ a b := by
  rw [det2_symm, det2_rot90_right, real_inner_comm]

private lemma e2_decomp {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    x = inner ℝ u x • u + det2 u x • rot90 u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_e2 u
    rw [hu, one_pow] at this
    linarith
  ext i
  fin_cases i
  · simp [inner_e2, det2, rot90]
    linear_combination -x 0 * hsq
  · simp [inner_e2, det2, rot90]
    linear_combination -x 1 * hsq

private lemma inner_sq_add_det2_sq {u x : E2} (hu : ‖u‖ = 1) :
    (inner ℝ u x) ^ 2 + (det2 u x) ^ 2 = ‖x‖ ^ 2 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_e2 u
    rw [hu, one_pow] at this
    linarith
  rw [inner_e2, det2, norm_sq_e2]
  nlinarith

private lemma refl2_inner (a b : E2) : inner ℝ (refl2 a) (refl2 b) = inner ℝ a b := by
  rw [inner_e2, inner_e2]; simp [refl2]

private lemma refl2_det2 (a b : E2) : det2 (refl2 a) (refl2 b) = -det2 a b := by
  simp [det2, refl2]; ring

private lemma refl2_norm (a : E2) : ‖refl2 a‖ = ‖a‖ := by
  have hsq : ‖refl2 a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2]; simp [refl2]
  nlinarith [norm_nonneg (refl2 a), norm_nonneg a]

private lemma refl2_add (a b : E2) : refl2 (a + b) = refl2 a + refl2 b := by
  ext i
  fin_cases i
  · simp [refl2]
  · simp [refl2]; ring

private lemma refl2_smul (c : ℝ) (a : E2) : refl2 (c • a) = c • refl2 a := by
  ext i; fin_cases i <;> simp [refl2]

private lemma gram_det_pos_of_linearIndependent {U V W : E3}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hli : LinearIndependent ℝ ![U, V, W]) :
    let a := inner ℝ U V
    let b := inner ℝ U W
    let c := inner ℝ V W
    |a| < 1 ∧ |b| < 1 ∧ |c| < 1 ∧ 0 < 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
  intro a b c
  have hUU : inner ℝ U U = 1 := by rw [real_inner_self_eq_norm_sq, hU, one_pow]
  have hVV : inner ℝ V V = 1 := by rw [real_inner_self_eq_norm_sq, hV, one_pow]
  have hWW : inner ℝ W W = 1 := by rw [real_inner_self_eq_norm_sq, hW, one_pow]
  have hpair : ∀ (i j : Fin 3), i ≠ j →
      |inner ℝ (![U, V, W] i) (![U, V, W] j)| < 1 := by
    intro i j hij
    have hni : ‖![U, V, W] i‖ = 1 := by fin_cases i <;> assumption
    have hnj : ‖![U, V, W] j‖ = 1 := by fin_cases j <;> assumption
    have hle : |inner ℝ (![U, V, W] i) (![U, V, W] j)| ≤ 1 := by
      have h := abs_real_inner_le_norm (![U, V, W] i) (![U, V, W] j)
      rwa [hni, hnj, mul_one] at h
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      set t : ℝ := inner ℝ (![U, V, W] i) (![U, V, W] j)
      have ht2 : t ^ 2 = 1 := by
        have : |t| ^ 2 = 1 := by rw [heq, one_pow]
        rwa [sq_abs] at this
      have hdiff0 : ‖![U, V, W] j - t • ![U, V, W] i‖ ^ 2 = 0 := by
        have hcomm : inner ℝ (![U, V, W] j) (![U, V, W] i) = t := real_inner_comm _ _
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hni, hnj, one_pow, hcomm]
        change 1 - t * t - (t * t - t * (t * 1)) = 0
        linear_combination -ht2
      have hvec0 : ![U, V, W] j - t • ![U, V, W] i = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (![U, V, W] j - t • ![U, V, W] i)])
      let f : Fin 3 → ℝ := fun k => if k = j then 1 else if k = i then -t else 0
      have hsum : ∑ k : Fin 3, f k • ![U, V, W] k = 0 := by
        have h1 : ∑ k : Fin 3, f k • ![U, V, W] k =
            (1 : ℝ) • ![U, V, W] j + (-t) • ![U, V, W] i := by
          rw [Fin.sum_univ_three]
          fin_cases i <;> fin_cases j <;> simp_all [f] <;> abel
        rw [h1, one_smul, neg_smul, ← sub_eq_add_neg]
        exact hvec0
      have hf0 := Fintype.linearIndependent_iff.mp hli f hsum j
      simp [f] at hf0
  have ha : |a| < 1 := hpair 0 1 (by decide)
  have hb : |b| < 1 := hpair 0 2 (by decide)
  have hc : |c| < 1 := hpair 1 2 (by decide)
  have h1a2 : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := by
      have h1 : |a| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) ha
      simpa [sq_abs] using h1
    linarith
  set lam : ℝ := (c - a * b) / (1 - a ^ 2)
  let Z : E3 := W - b • U - lam • (V - a • U)
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    let f : Fin 3 → ℝ := ![lam * a - b, -lam, 1]
    have hsum : ∑ k : Fin 3, f k • ![U, V, W] k = 0 := by
      rw [Fin.sum_univ_three]
      change (lam * a - b) • U + (-lam) • V + (1 : ℝ) • W = 0
      rw [one_smul]
      have hrew : (lam * a - b) • U + (-lam) • V + W = Z := by
        dsimp only [Z]
        rw [smul_sub, sub_smul, neg_smul, mul_smul]
        abel
      rw [hrew, hZ0]
    have hf2 := Fintype.linearIndependent_iff.mp hli f hsum 2
    simp [f] at hf2
  have hZ_pos : 0 < inner ℝ Z Z := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hZ_ne)
  have hWU : inner ℝ W U = b := real_inner_comm _ _
  have hVU : inner ℝ V U = a := real_inner_comm _ _
  have hWV : inner ℝ W V = c := real_inner_comm _ _
  have hZU : inner ℝ Z U = 0 := by
    dsimp only [Z]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left,
      inner_smul_left]
    simp only [conj_trivial, hWU, hVU, hUU]
    ring
  have hZV : inner ℝ Z V = 0 := by
    dsimp only [Z]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left,
      inner_smul_left]
    simp only [conj_trivial, hWV, hVV]
    change c - b * a - lam * (1 - a * a) = 0
    dsimp only [lam]
    field_simp [h1a2.ne']
    ring
  have hZZ : inner ℝ Z Z = (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) / (1 - a ^ 2) := by
    have h1 : inner ℝ Z Z = inner ℝ Z W := by
      conv_lhs => rhs; dsimp only [Z]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_sub_right, inner_smul_right, hZU, hZV]
      ring
    rw [h1]
    dsimp only [Z]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left,
      inner_smul_left]
    simp only [conj_trivial, hWW]
    change 1 - b * b - lam * (c - a * b) = _
    dsimp only [lam]
    field_simp [h1a2.ne']
    ring
  have hnum_pos : 0 < 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
    rw [hZZ, div_pos_iff_of_pos_right h1a2] at hZ_pos
    exact hZ_pos
  exact ⟨ha, hb, hc, hnum_pos⟩

private lemma angle_sum_lt_two_pi {a b c : ℝ}
    (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1)
    (hdet : 0 < 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) :
    let α := Real.arccos a
    let β := Real.arccos b
    let γ := Real.arccos c
    0 < α ∧ α < Real.pi ∧ 0 < β ∧ β < Real.pi ∧ 0 < γ ∧ γ < Real.pi ∧
      α + β + γ < 2 * Real.pi := by
  intro α β γ
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  have hc' := abs_lt.mp hc
  have hα0 : 0 < α := Real.arccos_pos.mpr ha'.2
  have hαπ : α < Real.pi := Real.arccos_lt_pi.mpr ha'.1
  have hβ0 : 0 < β := Real.arccos_pos.mpr hb'.2
  have hβπ : β < Real.pi := Real.arccos_lt_pi.mpr hb'.1
  have hγ0 : 0 < γ := Real.arccos_pos.mpr hc'.2
  have hγπ : γ < Real.pi := Real.arccos_lt_pi.mpr hc'.1
  have hca : Real.cos α = a := Real.cos_arccos ha'.1.le ha'.2.le
  have hcb : Real.cos β = b := Real.cos_arccos hb'.1.le hb'.2.le
  have hcc : Real.cos γ = c := Real.cos_arccos hc'.1.le hc'.2.le
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have hsc : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hprod : 0 < (Real.cos (β - γ) - Real.cos α) * (Real.cos α - Real.cos (β + γ)) := by
    rw [Real.cos_sub, Real.cos_add]
    have hs1 := Real.sin_sq_add_cos_sq β
    have hs2 := Real.sin_sq_add_cos_sq γ
    rw [hcb] at hs1
    rw [hcc] at hs2
    rw [hca, hcb, hcc]
    nlinarith
  have hdiff : Real.cos (β + γ) < Real.cos (β - γ) := by
    rw [Real.cos_sub, Real.cos_add]
    nlinarith [mul_pos hsb hsc]
  have hcos_lt : Real.cos (β + γ) < Real.cos α := by
    by_contra hle
    push Not at hle
    have h1 : Real.cos α - Real.cos (β + γ) ≤ 0 := by linarith
    have h2 : Real.cos (β - γ) - Real.cos α > 0 := by linarith
    nlinarith
  have hsum : α + β + γ < 2 * Real.pi := by
    by_cases hbc : β + γ ≤ Real.pi
    · linarith
    · push Not at hbc
      have hmem1 : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hα0.le, hαπ.le⟩
      have hmem2 : 2 * Real.pi - (β + γ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have hcos_eq : Real.cos (2 * Real.pi - (β + γ)) = Real.cos (β + γ) := by
        rw [Real.cos_two_pi_sub]
      have hlt_cos : Real.cos (2 * Real.pi - (β + γ)) < Real.cos α := by rwa [hcos_eq]
      have hlt_ang : α < 2 * Real.pi - (β + γ) := by
        by_contra hge
        push Not at hge
        have := Real.strictAntiOn_cos.antitoneOn hmem2 hmem1 hge
        linarith
      linarith
  exact ⟨hα0, hαπ, hβ0, hβπ, hγ0, hγπ, hsum⟩

private lemma cos_ne_one_of_pos_of_lt_two_pi {δ : ℝ} (h0 : 0 < δ) (h2π : δ < 2 * Real.pi) :
    Real.cos δ ≠ 1 := by
  intro heq
  by_cases hle : δ ≤ Real.pi
  · have hlt := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h0.le, hle⟩ h0
    rw [Real.cos_zero, heq] at hlt
    linarith
  · push Not at hle
    have hpos : 0 < 2 * Real.pi - δ := by linarith
    have hltπ : 2 * Real.pi - δ < Real.pi := by linarith
    have hlt := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos.le, hltπ.le⟩ hpos
    rw [Real.cos_zero, Real.cos_two_pi_sub, heq] at hlt
    linarith

private lemma disjoint_open_cones_pos {u v w₁ w₂ : E2} {α β γ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hα0 : 0 < α) (hαπ : α < Real.pi)
    (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hsum : α + β + γ < 2 * Real.pi)
    (huv : inner ℝ u v = Real.cos α)
    (huw₁ : inner ℝ u w₁ = Real.cos β)
    (hvw₂ : inner ℝ v w₂ = Real.cos γ)
    (hduv : 0 < det2 u v) (hduw₁ : det2 u w₁ < 0) (hdvw₂ : 0 < det2 v w₂) :
    ∀ s r s' r' : ℝ, 0 < s → 0 < r → 0 < s' → 0 < r' →
      s • u + r • w₁ ≠ s' • v + r' • w₂ := by
  let rot : ℝ → E2 := fun θ => Real.cos θ • w₁ + Real.sin θ • rot90 w₁
  have hw₁1 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
  have hr1 : inner ℝ (rot90 w₁) (rot90 w₁) = 1 := by
    rw [inner_rot90_rot90, hw₁1]
  have hrot_inner : ∀ θ₁ θ₂ : ℝ, inner ℝ (rot θ₁) (rot θ₂) = Real.cos (θ₁ - θ₂) := by
    intro θ₁ θ₂
    dsimp only [rot]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hrot_orth : inner ℝ (rot90 w₁) w₁ = 0 := by
      rw [real_inner_comm]; exact inner_rot90_self w₁
    rw [hw₁1, hr1, inner_rot90_self, hrot_orth, Real.cos_sub]
    ring
  have hrot_det : ∀ θ₁ θ₂ : ℝ, det2 (rot θ₁) (rot θ₂) = Real.sin (θ₂ - θ₁) := by
    intro θ₁ θ₂
    dsimp only [rot]
    rw [det2_add_left, det2_add_right, det2_add_right, det2_smul_left, det2_smul_right,
      det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
      det2_smul_left, det2_smul_right, det2_self, det2_self, det2_rot90_right, det2_rot90_left,
      hw₁1, Real.sin_sub]
    ring
  have hrot_norm : ∀ θ : ℝ, ‖rot θ‖ = 1 := by
    intro θ
    have hsq : ‖rot θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hrot_inner, sub_self, Real.cos_zero]
    nlinarith [norm_nonneg (rot θ)]
  have hrot_rot90 : ∀ θ : ℝ, rot90 (rot θ) = rot (θ + Real.pi / 2) := by
    intro θ
    have h1 := e2_decomp hw₁ (rot90 (rot θ))
    have h2 := e2_decomp hw₁ (rot (θ + Real.pi / 2))
    rw [h1, h2]
    have hi : inner ℝ w₁ (rot90 (rot θ)) = inner ℝ w₁ (rot (θ + Real.pi / 2)) := by
      rw [inner_rot90_right]
      have hw0 : w₁ = rot 0 := by simp [rot]
      conv_lhs => rw [hw0]
      conv_rhs => rw [hw0]
      rw [hrot_det, hrot_inner, zero_sub, Real.cos_neg, Real.cos_add_pi_div_two, sub_zero]
    have hd : det2 w₁ (rot90 (rot θ)) = det2 w₁ (rot (θ + Real.pi / 2)) := by
      rw [det2_rot90_right]
      have hw0 : w₁ = rot 0 := by simp [rot]
      conv_lhs => rw [hw0]
      conv_rhs => rw [hw0]
      rw [hrot_inner, hrot_det, zero_sub, Real.cos_neg, sub_zero, Real.sin_add_pi_div_two]
    rw [hi, hd]
  have hsin_eq : ∀ {a b : E2} {θ : ℝ}, ‖a‖ = 1 → ‖b‖ = 1 → 0 < θ → θ < Real.pi →
      inner ℝ a b = Real.cos θ → 0 < det2 a b → det2 a b = Real.sin θ := by
    intro a b θ ha hb hθ0 hθπ hin hdt
    have hsq := inner_sq_add_det2_sq (u := a) (x := b) ha
    rw [hb, one_pow, hin] at hsq
    have hs := Real.sin_sq_add_cos_sq θ
    have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    nlinarith
  have hrot_step : ∀ {θ ψ : ℝ} {b : E2}, ‖b‖ = 1 → 0 < ψ → ψ < Real.pi →
      inner ℝ (rot θ) b = Real.cos ψ → 0 < det2 (rot θ) b → b = rot (θ + ψ) := by
    intro θ ψ b hb hψ0 hψπ hin hdt
    have hdet_eq : det2 (rot θ) b = Real.sin ψ :=
      hsin_eq (hrot_norm θ) hb hψ0 hψπ hin hdt
    have h1 := e2_decomp (hrot_norm θ) b
    have h2 := e2_decomp (hrot_norm θ) (rot (θ + ψ))
    rw [h1, h2, hin, hdet_eq, hrot_inner, hrot_det]
    have hsub1 : θ - (θ + ψ) = -ψ := by ring
    have hsub2 : θ + ψ - θ = ψ := by ring
    rw [hsub1, Real.cos_neg, hsub2]
  have hw₁_eq : w₁ = rot 0 := by simp [rot]
  have hu_eq : u = rot β := by
    have h1 : inner ℝ (rot 0) u = Real.cos β := by
      rw [← hw₁_eq, real_inner_comm, huw₁]
    have h2 : 0 < det2 (rot 0) u := by
      rw [← hw₁_eq, det2_symm]; linarith
    simpa [zero_add] using hrot_step hu hβ0 hβπ h1 h2
  have hv_eq : v = rot (β + α) := by
    rw [hu_eq] at huv hduv
    exact hrot_step hv hα0 hαπ huv hduv
  have hw₂_eq : w₂ = rot (β + α + γ) := by
    rw [hv_eq] at hvw₂ hdvw₂
    exact hrot_step hw₂ hγ0 hγπ hvw₂ hdvw₂
  intro s r s' r' hs hr hs' hr' heq
  set p : E2 := s • u + r • w₁
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hdw₁p : 0 < det2 w₁ p := by
    dsimp only [p]
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, add_zero,
      hw₁_eq, hu_eq, hrot_det, sub_zero]
    exact mul_pos hs hsβ
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0] at hdw₁p; simp [det2] at hdw₁p
  have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  set q : E2 := ‖p‖⁻¹ • p
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_norm_pos.le),
      inv_mul_cancel₀ hp_norm_pos.ne']
  have hq_cone : ∀ {θ ψ : ℝ} {c₁ c₂ : ℝ}, 0 < ψ → ψ < Real.pi → 0 < c₁ → 0 < c₂ →
      p = c₁ • rot θ + c₂ • rot (θ + ψ) →
      ∃ ω : ℝ, 0 < ω ∧ ω < ψ ∧ q = rot (θ + ω) := by
    intro θ ψ c₁ c₂ hψ0 hψπ hc₁ hc₂ hp_eq
    have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ
    have hq_rew : q = ‖p‖⁻¹ • (c₁ • rot θ + c₂ • rot (θ + ψ)) := by
      dsimp only [q]; rw [hp_eq]
    have hd1 : 0 < det2 (rot θ) q := by
      rw [hq_rew, det2_smul_right, det2_add_right, det2_smul_right, det2_smul_right,
        det2_self, mul_zero, zero_add, hrot_det, add_sub_cancel_left]
      exact mul_pos (inv_pos.mpr hp_norm_pos) (mul_pos hc₂ hsψ)
    have hd2 : 0 < det2 q (rot (θ + ψ)) := by
      rw [hq_rew, det2_smul_left, det2_add_left, det2_smul_left, det2_smul_left,
        det2_self, mul_zero, add_zero, hrot_det, add_sub_cancel_left]
      exact mul_pos (inv_pos.mpr hp_norm_pos) (mul_pos hc₁ hsψ)
    have hsq := inner_sq_add_det2_sq (u := rot θ) (x := q) (hrot_norm θ)
    rw [hq_norm, one_pow] at hsq
    have hin_lt : |inner ℝ (rot θ) q| < 1 := by
      have hlt : (inner ℝ (rot θ) q) ^ 2 < 1 := by nlinarith only [hsq, hd1]
      rw [abs_lt]; constructor <;> nlinarith only [hlt]
    have hin' := abs_lt.mp hin_lt
    set ω : ℝ := Real.arccos (inner ℝ (rot θ) q)
    have hω0 : 0 < ω := Real.arccos_pos.mpr hin'.2
    have hωπ : ω < Real.pi := Real.arccos_lt_pi.mpr hin'.1
    have hcosω : inner ℝ (rot θ) q = Real.cos ω := (Real.cos_arccos hin'.1.le hin'.2.le).symm
    have hq_eq : q = rot (θ + ω) := hrot_step hq_norm hω0 hωπ hcosω hd1
    have hsin_pos : 0 < Real.sin (ψ - ω) := by
      rw [hq_eq, hrot_det] at hd2
      have : θ + ψ - (θ + ω) = ψ - ω := by ring
      rwa [this] at hd2
    have hω_lt : ω < ψ := by
      by_contra hge
      push Not at hge
      have hneg : -(Real.pi) < ψ - ω := by linarith
      have hle0 : ψ - ω ≤ 0 := by linarith
      have hsn : Real.sin (ψ - ω) ≤ 0 := by
        have h1 : 0 ≤ -(ψ - ω) := by linarith
        have h2 : -(ψ - ω) ≤ Real.pi := by linarith
        have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
        rw [Real.sin_neg] at h3
        linarith
      linarith
    exact ⟨ω, hω0, hω_lt, hq_eq⟩
  have hp1 : p = r • rot 0 + s • rot (0 + β) := by
    dsimp only [p]
    rw [← hw₁_eq, zero_add, ← hu_eq, add_comm]
  have hp2 : p = s' • rot (β + α) + r' • rot (β + α + γ) := by
    rw [heq, hv_eq, hw₂_eq]
  obtain ⟨ω₁, hω₁0, hω₁β, hq1⟩ := hq_cone hβ0 hβπ hr hs hp1
  obtain ⟨ω₂, hω₂0, hω₂γ, hq2⟩ := hq_cone hγ0 hγπ hs' hr' hp2
  have hcos1 : Real.cos ((β + α + ω₂) - ω₁) = 1 := by
    have h1 : inner ℝ (rot (β + α + ω₂)) (rot (0 + ω₁)) = 1 := by
      rw [← hq2, ← hq1, real_inner_self_eq_norm_sq, hq_norm, one_pow]
    rw [hrot_inner, zero_add] at h1
    exact h1
  exact cos_ne_one_of_pos_of_lt_two_pi (by linarith) (by linarith) hcos1

private lemma disjoint_open_cones_3d {U V W : E3} {u v w₁ w₂ : E2}
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) (hW : ‖W‖ = 1)
    (hli : LinearIndependent ℝ ![U, V, W])
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (huv : inner ℝ u v = inner ℝ U V)
    (huw₁ : inner ℝ u w₁ = inner ℝ U W)
    (hvw₂ : inner ℝ v w₂ = inner ℝ V W)
    (hduv : det2 u v ≠ 0)
    (hopp1 : det2 u v * det2 u w₁ < 0)
    (hopp2 : 0 < det2 u v * det2 v w₂) :
    ∀ s r s' r' : ℝ, 0 < s → 0 < r → 0 < s' → 0 < r' →
      s • u + r • w₁ ≠ s' • v + r' • w₂ := by
  obtain ⟨ha, hb, hc, hdet⟩ := gram_det_pos_of_linearIndependent hU hV hW hli
  obtain ⟨hα0, hαπ, hβ0, hβπ, hγ0, hγπ, hsum⟩ := angle_sum_lt_two_pi ha hb hc hdet
  have hca : inner ℝ u v = Real.cos (Real.arccos (inner ℝ U V)) := by
    rw [huv, Real.cos_arccos (abs_lt.mp ha).1.le (abs_lt.mp ha).2.le]
  have hcb : inner ℝ u w₁ = Real.cos (Real.arccos (inner ℝ U W)) := by
    rw [huw₁, Real.cos_arccos (abs_lt.mp hb).1.le (abs_lt.mp hb).2.le]
  have hcc : inner ℝ v w₂ = Real.cos (Real.arccos (inner ℝ V W)) := by
    rw [hvw₂, Real.cos_arccos (abs_lt.mp hc).1.le (abs_lt.mp hc).2.le]
  rcases lt_or_gt_of_ne hduv with hneg | hpos
  · intro s r s' r' hs hr hs' hr' heq
    have hreq : s • refl2 u + r • refl2 w₁ = s' • refl2 v + r' • refl2 w₂ := by
      have := congrArg refl2 heq
      simpa only [refl2_add, refl2_smul] using this
    exact disjoint_open_cones_pos (by rwa [refl2_norm]) (by rwa [refl2_norm])
      (by rwa [refl2_norm]) (by rwa [refl2_norm])
      hα0 hαπ hβ0 hβπ hγ0 hγπ hsum
      (by rwa [refl2_inner]) (by rwa [refl2_inner]) (by rwa [refl2_inner])
      (by rw [refl2_det2]; linarith)
      (by rw [refl2_det2]; nlinarith)
      (by rw [refl2_det2]; nlinarith)
      s r s' r' hs hr hs' hr' hreq
  · exact disjoint_open_cones_pos hu hv hw₁ hw₂
      hα0 hαπ hβ0 hβπ hγ0 hγπ hsum hca hcb hcc
      hpos (by nlinarith) (by nlinarith)

/- ## Simplex geometry: barycentric coordinates, exposed faces, and intrinsic interiors -/

private lemma affineIndependent_of_card_four_interior {v : Fin 4 → E3}
    (hint : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    AffineIndependent ℝ v := by
  obtain ⟨c, hc⟩ := hint
  let d : Fin 3 → E3 := fun i => v i.succ - v 0
  let W : Submodule ℝ E3 := Submodule.span ℝ (Set.range d)
  have hverts_sub : Set.range v ⊆ {x : E3 | x - v 0 ∈ W} := by
    rintro _ ⟨j, rfl⟩
    change v j - v 0 ∈ W
    refine Fin.cases ?_ ?_ j
    · rw [sub_self]; exact W.zero_mem
    · intro i; exact Submodule.subset_span ⟨i, rfl⟩
  have hconv : Convex ℝ {x : E3 | x - v 0 ∈ W} := by
    intro x hx y hy a b _ _ hab
    change (a • x + b • y) - v 0 ∈ W
    have heq : (a • x + b • y) - v 0 = a • (x - v 0) + b • (y - v 0) := by
      calc (a • x + b • y) - v 0
          = (a • x + b • y) - (a + b) • v 0 := by rw [hab, one_smul]
        _ = a • (x - v 0) + b • (y - v 0) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
  have hhull_sub : convexHull ℝ (Set.range v) ⊆ {x : E3 | x - v 0 ∈ W} :=
    convexHull_min hverts_sub hconv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hc_mem : c - v 0 ∈ W := hhull_sub (hball (Metric.mem_ball_self hr))
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    let t : ℝ := r / (2 * (‖u‖ + 1))
    have hdenom : 0 < 2 * (‖u‖ + 1) := by positivity
    have ht_pos : 0 < t := div_pos hr hdenom
    have hdist : dist (c + t • u) c < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
      nlinarith [norm_nonneg u]
    have hcu : (c + t • u) - v 0 ∈ W := hhull_sub (hball (Metric.mem_ball.mpr hdist))
    have htu : t • u ∈ W := by
      have : ((c + t • u) - v 0) - (c - v 0) = t • u := by abel
      rw [← this]; exact W.sub_mem hcu hc_mem
    rw [← inv_smul_smul₀ ht_pos.ne' u]
    exact W.smul_mem t⁻¹ htu
  have hli : LinearIndependent ℝ d := by
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp [E3]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hW_top.symm) hcard
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin 4)]
  have heq : (fun i : {x : Fin 4 // x ≠ 0} => v i -ᵥ v 0) =
      d ∘ (fun i : {x : Fin 4 // x ≠ 0} => i.1.pred i.2) := by
    ext ⟨i, hi⟩
    simp [d, vsub_eq_sub, Fin.succ_pred]
  rw [heq]
  exact hli.comp _ (fun ⟨a, ha⟩ ⟨b, hb⟩ h => Subtype.ext (by
    have := congrArg Fin.succ h
    simpa [Fin.succ_pred] using this))

private lemma linearIndependent_edges_at {v : Fin 4 → E3} (haff : AffineIndependent ℝ v)
    (i₀ i₁ i₂ i₃ : Fin 4) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    LinearIndependent ℝ ![v i₁ - v i₀, v i₂ - v i₀, v i₃ - v i₀] := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v i₀).mp haff
  let e : Fin 3 → {x : Fin 4 // x ≠ i₀} :=
    ![⟨i₁, h01.symm⟩, ⟨i₂, h02.symm⟩, ⟨i₃, h03.symm⟩]
  have he_inj : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [e, h12, h12.symm, h13, h13.symm, h23, h23.symm] at hab ⊢
  have hcomp := hli.comp e he_inj
  have hfun : (fun x : {x : Fin 4 // x ≠ i₀} => v x -ᵥ v i₀) ∘ e =
      ![v i₁ - v i₀, v i₂ - v i₀, v i₃ - v i₀] := by
    ext k
    fin_cases k <;> simp [e, vsub_eq_sub]
  rwa [hfun] at hcomp

private lemma linearIndependent_unit_edges_at {v : Fin 4 → E3} (haff : AffineIndependent ℝ v)
    (i₀ i₁ i₂ i₃ : Fin 4) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    LinearIndependent ℝ ![‖v i₁ - v i₀‖⁻¹ • (v i₁ - v i₀),
      ‖v i₂ - v i₀‖⁻¹ • (v i₂ - v i₀),
      ‖v i₃ - v i₀‖⁻¹ • (v i₃ - v i₀)] := by
  have hli := linearIndependent_edges_at haff i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23
  have hn1 : ‖v i₁ - v i₀‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haff.injective.ne h01.symm)))
  have hn2 : ‖v i₂ - v i₀‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haff.injective.ne h02.symm)))
  have hn3 : ‖v i₃ - v i₀‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haff.injective.ne h03.symm)))
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg k
  have hg' : ∑ j : Fin 3, (g j * (![‖v i₁ - v i₀‖⁻¹, ‖v i₂ - v i₀‖⁻¹, ‖v i₃ - v i₀‖⁻¹] j)) •
      ![v i₁ - v i₀, v i₂ - v i₀, v i₃ - v i₀] j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    fin_cases j <;> simp [mul_smul]
  have h0 := hli _ hg' k
  fin_cases k
  · exact (mul_eq_zero.mp h0).resolve_right hn1
  · exact (mul_eq_zero.mp h0).resolve_right hn2
  · exact (mul_eq_zero.mp h0).resolve_right hn3

private structure SimplexData (v : Fin 4 → E3) where
  bary : E3 → Fin 4 → ℝ
  lin : Fin 4 → (E3 →L[ℝ] ℝ)
  const : Fin 4 → ℝ
  bary_eq : ∀ x i, bary x i = lin i x + const i
  bary_sum : ∀ x, ∑ i : Fin 4, bary x i = 1
  bary_repr : ∀ x, ∑ i : Fin 4, bary x i • v i = x
  bary_vert : ∀ i j : Fin 4, bary (v i) j = if i = j then 1 else 0

private noncomputable def mkSimplexData {v : Fin 4 → E3} (haff : AffineIndependent ℝ v) :
    SimplexData v := by
  have hli := linearIndependent_edges_at haff 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp [E3]
  let B : Module.Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let coord : Fin 3 → (E3 →L[ℝ] ℝ) := fun j => (B.coord j).toContinuousLinearMap
  let lin : Fin 4 → (E3 →L[ℝ] ℝ) := fun i =>
    Fin.cases (-(coord 0 + coord 1 + coord 2)) coord i
  let const : Fin 4 → ℝ := fun i =>
    Fin.cases (1 + (coord 0 (v 0) + coord 1 (v 0) + coord 2 (v 0)))
      (fun j => -coord j (v 0)) i
  let bary : E3 → Fin 4 → ℝ := fun x i => lin i x + const i
  have hbary_succ : ∀ (x : E3) (j : Fin 3), bary x j.succ = B.repr (x - v 0) j := by
    intro x j
    dsimp only [bary, lin, const, coord]
    simp only [Fin.cases_succ, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      map_sub, Finsupp.sub_apply]
    ring
  have hbary_zero : ∀ x : E3, bary x 0 = 1 - (bary x 1 + bary x 2 + bary x 3) := by
    intro x
    change bary x 0 = 1 - (bary x (Fin.succ 0) + bary x (Fin.succ 1) + bary x (Fin.succ 2))
    dsimp only [bary, lin, const, coord]
    simp only [Fin.cases_zero, Fin.cases_succ, neg_apply, add_apply]
    ring
  refine ⟨bary, lin, const, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro x
    rw [Fin.sum_univ_four, hbary_zero x]
    ring
  · intro x
    rw [Fin.sum_univ_four, hbary_zero x]
    have hsum3 : (B.repr (x - v 0) 0) • (v 1 - v 0) + (B.repr (x - v 0) 1) • (v 2 - v 0) +
        (B.repr (x - v 0) 2) • (v 3 - v 0) = x - v 0 := by
      have htot := B.sum_repr (x - v 0)
      rw [Fin.sum_univ_three] at htot
      have hB0 : B 0 = v 1 - v 0 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
      have hB1 : B 1 = v 2 - v 0 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
      have hB2 : B 2 = v 3 - v 0 := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hB0, hB1, hB2] at htot
      exact htot
    rw [show bary x 1 = B.repr (x - v 0) 0 from hbary_succ x 0,
      show bary x 2 = B.repr (x - v 0) 1 from hbary_succ x 1,
      show bary x 3 = B.repr (x - v 0) 2 from hbary_succ x 2]
    have halg : (1 - (B.repr (x - v 0) 0 + B.repr (x - v 0) 1 + B.repr (x - v 0) 2)) • v 0 +
        B.repr (x - v 0) 0 • v 1 + B.repr (x - v 0) 1 • v 2 + B.repr (x - v 0) 2 • v 3 =
        v 0 + (B.repr (x - v 0) 0 • (v 1 - v 0) + B.repr (x - v 0) 1 • (v 2 - v 0) +
          B.repr (x - v 0) 2 • (v 3 - v 0)) := by
      rw [sub_smul, one_smul, add_smul, add_smul, smul_sub, smul_sub, smul_sub]
      abel
    rw [halg, hsum3, add_sub_cancel]
  · intro i j
    have hrepr0 : ∀ k : Fin 3, B.repr (v 0 - v 0) k = 0 := fun k => by rw [sub_self, map_zero]; rfl
    have hrepr_s : ∀ (a b : Fin 3), B.repr (v a.succ - v 0) b = if a = b then 1 else 0 := by
      intro a b
      have hBa : v a.succ - v 0 = B a := by
        fin_cases a <;> simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hBa, B.repr_self, Finsupp.single_apply]
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · rw [hbary_zero, show bary (v 0) 1 = B.repr (v 0 - v 0) 0 from hbary_succ (v 0) 0,
          show bary (v 0) 2 = B.repr (v 0 - v 0) 1 from hbary_succ (v 0) 1,
          show bary (v 0) 3 = B.repr (v 0 - v 0) 2 from hbary_succ (v 0) 2]
        simp [hrepr0]
      · rw [hbary_succ, hrepr0]
        rw [if_neg (Fin.succ_ne_zero b).symm]
    · refine Fin.cases ?_ (fun b => ?_) j
      · rw [hbary_zero, show bary (v a.succ) 1 = B.repr (v a.succ - v 0) 0 from hbary_succ (v a.succ) 0,
          show bary (v a.succ) 2 = B.repr (v a.succ - v 0) 1 from hbary_succ (v a.succ) 1,
          show bary (v a.succ) 3 = B.repr (v a.succ - v 0) 2 from hbary_succ (v a.succ) 2,
          hrepr_s, hrepr_s, hrepr_s]
        have hne : a.succ ≠ 0 := Fin.succ_ne_zero a
        rw [if_neg hne]
        fin_cases a <;> simp
      · rw [hbary_succ, hrepr_s]
        simp [Fin.succ_inj]

private lemma mem_convexHull_iff_bary {v : Fin 4 → E3} (D : SimplexData v) (x : E3) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∀ i : Fin 4, 0 ≤ D.bary x i := by
  constructor
  · intro hx
    have hsub : convexHull ℝ (Set.range v) ⊆ {y : E3 | ∀ i : Fin 4, 0 ≤ D.bary y i} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩ i
        rw [D.bary_vert]
        split_ifs <;> norm_num
      · intro y hy z hz a b ha hb hab i
        change 0 ≤ D.bary (a • y + b • z) i
        rw [D.bary_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hyi : 0 ≤ D.lin i y + D.const i := by simpa [D.bary_eq] using hy i
        have hzi : 0 ≤ D.lin i z + D.const i := by simpa [D.bary_eq] using hz i
        have : a * D.lin i y + b * D.lin i z + D.const i =
            a * (D.lin i y + D.const i) + b * (D.lin i z + D.const i) := by
          calc a * D.lin i y + b * D.lin i z + D.const i
              = a * D.lin i y + b * D.lin i z + (a + b) * D.const i := by rw [hab, one_mul]
            _ = _ := by ring
        rw [this]
        nlinarith
    exact hsub hx
  · intro hnn
    have hcm := (convex_convexHull ℝ (Set.range v)).sum_mem (t := (Finset.univ : Finset (Fin 4)))
      (w := fun i => D.bary x i) (z := v) (fun i _ => hnn i) (D.bary_sum x)
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    rwa [D.bary_repr x] at hcm

private def face {v : Fin 4 → E3} (D : SimplexData v) (I : Finset (Fin 4)) : Set E3 :=
  {x | x ∈ convexHull ℝ (Set.range v) ∧ ∀ i ∉ I, D.bary x i = 0}

private lemma face_eq_of_isExposed {v : Fin 4 → E3} (D : SimplexData v) {F : Set E3}
    (hexp : IsExposed ℝ (convexHull ℝ (Set.range v)) F) (hne : F.Nonempty) :
    ∃ I : Finset (Fin 4), I.Nonempty ∧ F = face D I := by
  obtain ⟨L, hL⟩ := hexp hne
  let vals : Finset ℝ := Finset.univ.image (fun i : Fin 4 => L (v i))
  have hvals_ne : vals.Nonempty := Finset.univ_nonempty.image _
  let M : ℝ := vals.max' hvals_ne
  let I : Finset (Fin 4) := Finset.univ.filter (fun i => L (v i) = M)
  have hI_ne : I.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hle_M : ∀ i : Fin 4, L (v i) ≤ M := fun i =>
    Finset.le_max' vals (L (v i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hL_eval : ∀ x : E3, L x = ∑ i : Fin 4, D.bary x i * L (v i) := by
    intro x
    conv_lhs => rw [← D.bary_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hL_le : ∀ x ∈ convexHull ℝ (Set.range v), L x ≤ M := by
    intro x hx
    rw [hL_eval x]
    have hnn := (mem_convexHull_iff_bary D x).mp hx
    calc ∑ i : Fin 4, D.bary x i * L (v i)
        ≤ ∑ i : Fin 4, D.bary x i * M := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hle_M i) (hnn i)
      _ = (∑ i : Fin 4, D.bary x i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [D.bary_sum, one_mul]
  have hmax_iff : ∀ x ∈ convexHull ℝ (Set.range v),
      (∀ y ∈ convexHull ℝ (Set.range v), L y ≤ L x) ↔ L x = M := by
    intro x hx
    constructor
    · intro hmax
      apply le_antisymm (hL_le x hx)
      obtain ⟨i₀, hi₀⟩ := hI_ne
      have hi₀_eq : L (v i₀) = M := (Finset.mem_filter.mp hi₀).2
      rw [← hi₀_eq]
      exact hmax (v i₀) (subset_convexHull ℝ _ ⟨i₀, rfl⟩)
    · intro heq y hy
      rw [heq]; exact hL_le y hy
  refine ⟨I, hI_ne, ?_⟩
  rw [hL]
  ext x
  simp only [Set.mem_ofPred_eq, face]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun i hi => ?_⟩
    have hLx : L x = M := (hmax_iff x hx).mp hmax
    have hnn := (mem_convexHull_iff_bary D x).mp hx
    have hlt : L (v i) < M := by
      have hneM : L (v i) ≠ M := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact lt_of_le_of_ne (hle_M i) hneM
    by_contra hbi_ne
    have hbi_pos : 0 < D.bary x i := lt_of_le_of_ne (hnn i) (Ne.symm hbi_ne)
    have hstrict : ∑ j : Fin 4, D.bary x j * L (v j) < ∑ j : Fin 4, D.bary x j * M :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle_M j) (hnn j))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hbi_pos⟩
    rw [← hL_eval x, ← Finset.sum_mul, D.bary_sum, one_mul] at hstrict
    linarith
  · rintro ⟨hx, hzero⟩
    refine ⟨hx, (hmax_iff x hx).mpr ?_⟩
    rw [hL_eval x]
    have heq_sum : ∑ i : Fin 4, D.bary x i * L (v i) = ∑ i : Fin 4, D.bary x i * M := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [(Finset.mem_filter.mp hi).2]
      · rw [hzero i hi, zero_mul, zero_mul]
    rw [heq_sum, ← Finset.sum_mul, D.bary_sum, one_mul]

private lemma isExposed_face {v : Fin 4 → E3} (D : SimplexData v) {I : Finset (Fin 4)}
    (hI : I.Nonempty) : IsExposed ℝ (convexHull ℝ (Set.range v)) (face D I) := by
  intro _
  let L : E3 →L[ℝ] ℝ := ∑ i ∈ I, D.lin i
  let C : ℝ := ∑ i ∈ I, D.const i
  have hLC : ∀ x : E3, L x + C = ∑ i ∈ I, D.bary x i := by
    intro x
    simp only [L, C, FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (D.bary_eq x i).symm
  have hL_le : ∀ x ∈ convexHull ℝ (Set.range v), L x ≤ 1 - C := by
    intro x hx
    have hnn := (mem_convexHull_iff_bary D x).mp hx
    have hsub : ∑ i ∈ I, D.bary x i ≤ ∑ i : Fin 4, D.bary x i :=
      Finset.sum_le_univ_sum_of_nonneg hnn
    rw [D.bary_sum] at hsub
    linarith [hLC x]
  obtain ⟨i₀, hi₀⟩ := hI
  have hLi₀ : L (v i₀) = 1 - C := by
    have h := hLC (v i₀)
    have hsum : ∑ i ∈ I, D.bary (v i₀) i = 1 := by
      rw [Finset.sum_eq_single i₀]
      · rw [D.bary_vert]; simp
      · intro b _ hbi; rw [D.bary_vert]; simp [hbi.symm]
      · intro hnot; exact absurd hi₀ hnot
    linarith
  refine ⟨L, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, face]
  constructor
  · rintro ⟨hx, hzero⟩
    refine ⟨hx, fun y hy => ?_⟩
    have hLx : L x = 1 - C := by
      have h := hLC x
      have hsum : ∑ i ∈ I, D.bary x i = ∑ i : Fin 4, D.bary x i :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hi => hzero i hi
      rw [D.bary_sum] at hsum
      linarith
    rw [hLx]
    exact hL_le y hy
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun i hi => ?_⟩
    have hLx : L x = 1 - C := by
      apply le_antisymm (hL_le x hx)
      rw [← hLi₀]
      exact hmax (v i₀) (subset_convexHull ℝ _ ⟨i₀, rfl⟩)
    have hnn := (mem_convexHull_iff_bary D x).mp hx
    have hsumI : ∑ j ∈ I, D.bary x j = 1 := by linarith [hLC x]
    have hsum_compl : ∑ j ∈ Iᶜ, D.bary x j = 0 := by
      have htot := Finset.sum_add_sum_compl I (fun j => D.bary x j)
      rw [D.bary_sum, hsumI] at htot
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hsum_compl i
      (Finset.mem_compl.mpr hi)

private lemma mem_face_vert {v : Fin 4 → E3} (D : SimplexData v) {I : Finset (Fin 4)}
    {i : Fin 4} (hi : i ∈ I) : v i ∈ face D I := by
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun j hj => ?_⟩
  rw [D.bary_vert]
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  simp [hne]

private lemma face_nonempty {v : Fin 4 → E3} (D : SimplexData v) {I : Finset (Fin 4)}
    (hI : I.Nonempty) : (face D I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  exact ⟨v i, mem_face_vert D hi⟩

private lemma finrank_vectorSpan_face {v : Fin 4 → E3} (haff : AffineIndependent ℝ v)
    (D : SimplexData v) {I : Finset (Fin 4)} (hI : I.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (face D I)) = I.card - 1 := by
  obtain ⟨i₀, hi₀⟩ := hI
  let J : Finset (Fin 4) := I.erase i₀
  let f : J → E3 := fun j => v j.1 - v i₀
  have hli : LinearIndependent ℝ f := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ v i₀).mp haff
    let g : J → {x : Fin 4 // x ≠ i₀} := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      Subtype.ext (by
        have : (g a).1 = (g b).1 := congrArg Subtype.val hab
        exact this)
    exact h.comp g hg_inj
  have hspan_eq : vectorSpan ℝ (face D I) = Submodule.span ℝ (Set.range f) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change x -ᵥ y ∈ Submodule.span ℝ (Set.range f)
      rw [vsub_eq_sub]
      have hdecomp : ∀ z ∈ face D I, z - v i₀ ∈ Submodule.span ℝ (Set.range f) := by
        intro z hz
        have hsumI : ∑ i ∈ I, D.bary z i = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hz.2 i hi)]
          exact D.bary_sum z
        have hreprI : ∑ i ∈ I, D.bary z i • v i = z := by
          rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hz.2 i hi, zero_smul])]
          exact D.bary_repr z
        have hdiff : z - v i₀ = ∑ i ∈ J, D.bary z i • (v i - v i₀) := by
          have h1 : z - v i₀ = ∑ i ∈ I, D.bary z i • (v i - v i₀) := by
            simp only [smul_sub, Finset.sum_sub_distrib, hreprI, ← Finset.sum_smul, hsumI, one_smul]
          rw [h1, ← Finset.add_sum_erase _ _ hi₀, sub_self, smul_zero, zero_add]
        rw [hdiff]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have hxy : x - y = (x - v i₀) - (y - v i₀) := by abel
      rw [hxy]
      exact Submodule.sub_mem _ (hdecomp x hx) (hdecomp y hy)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      rw [SetLike.mem_coe]
      exact vsub_mem_vectorSpan ℝ (mem_face_vert D (Finset.mem_of_mem_erase hj))
        (mem_face_vert D hi₀)
  rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_coe, Finset.card_erase_of_mem hi₀]

private lemma face_injective {v : Fin 4 → E3} (D : SimplexData v) :
    Function.Injective (face D) := by
  intro I J hIJ
  ext i
  constructor
  · intro hi
    have hv : v i ∈ face D J := hIJ ▸ mem_face_vert D hi
    by_contra hnot
    have h0 := hv.2 i hnot
    rw [D.bary_vert] at h0
    simp at h0
  · intro hi
    have hv : v i ∈ face D I := hIJ.symm ▸ mem_face_vert D hi
    by_contra hnot
    have h0 := hv.2 i hnot
    rw [D.bary_vert] at h0
    simp at h0

private lemma face_inter {v : Fin 4 → E3} (D : SimplexData v) (I J : Finset (Fin 4)) :
    face D I ∩ face D J = face D (I ∩ J) := by
  ext x
  simp only [Set.mem_inter_iff, face, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨⟨hx, hI⟩, ⟨_, hJ⟩⟩
    exact ⟨hx, fun i hi => hi.elim (hI i) (hJ i)⟩
  · rintro ⟨hx, hIJ⟩
    exact ⟨⟨hx, fun i hi => hIJ i (Or.inl hi)⟩, ⟨hx, fun i hi => hIJ i (Or.inr hi)⟩⟩

private lemma bary_pos_of_mem_intrinsicInterior_facet {v : Fin 4 → E3} (D : SimplexData v)
    (k : Fin 4) {x : E3} (hx : x ∈ intrinsicInterior ℝ (face D ({k}ᶜ))) :
    ∀ i : Fin 4, i ≠ k → 0 < D.bary x i := by
  have hx_face : x ∈ face D ({k}ᶜ) := intrinsicInterior_subset hx
  have hx_nn := (mem_convexHull_iff_bary D x).mp hx_face.1
  have hxk : D.bary x k = 0 := hx_face.2 k (by simp)
  intro i hik
  rcases lt_or_eq_of_le (hx_nn i) with hpos | hzero
  · exact hpos
  · exfalso
    obtain ⟨j, hjk, hji⟩ : ∃ j : Fin 4, j ≠ k ∧ j ≠ i := by
      have hne : ({k, i}ᶜ : Finset (Fin 4)).Nonempty := Finset.card_pos.mp (by
        have h1 := Finset.card_compl ({k, i} : Finset (Fin 4))
        have h2 : ({k, i} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
        simp only [Fintype.card_fin] at h1
        omega)
      obtain ⟨j, hj⟩ := hne
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, hj.1, hj.2⟩
    rw [mem_intrinsicInterior] at hx
    rcases hx with ⟨y, hy_int, hy_eq⟩
    let S := affineSpan ℝ (face D ({k}ᶜ))
    have hnhds : ((↑) : S → E3) ⁻¹' face D ({k}ᶜ) ∈ 𝓝 y :=
      mem_interior_iff_mem_nhds.mp hy_int
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let d : E3 := v j - v i
    have hd_pos : 0 < ‖d‖ + 1 := by positivity
    let t : ℝ := ε / (2 * (‖d‖ + 1))
    have ht_pos : 0 < t := div_pos hε (by positivity)
    have hmem_S : x + t • d ∈ S := by
      have hvj : v j ∈ S := subset_affineSpan ℝ _ (mem_face_vert D (by simp [hjk]))
      have hvi : v i ∈ S := subset_affineSpan ℝ _ (mem_face_vert D (by simp [hik]))
      have hxS : x ∈ S := hy_eq ▸ y.2
      have hd_dir : d ∈ S.direction := by
        dsimp only [d]
        rw [← vsub_eq_sub]
        exact AffineSubspace.vsub_mem_direction hvj hvi
      have : t • d +ᵥ x ∈ S := AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hd_dir) hxS
      rwa [vadd_eq_add, add_comm] at this
    let z : S := ⟨x + t • d, hmem_S⟩
    have hz_ball : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, hy_eq, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg d]
    have hz_face : (z : E3) ∈ face D ({k}ᶜ) := hball hz_ball
    have hz_nn := (mem_convexHull_iff_bary D (z : E3)).mp hz_face.1 i
    have hbary_z : D.bary (x + t • d) i = -t := by
      rw [D.bary_eq, map_add, map_smul, smul_eq_mul]
      have hxi : D.lin i x + D.const i = 0 := by rw [← D.bary_eq, ← hzero]
      have hvi : D.lin i (v i) + D.const i = 1 := by rw [← D.bary_eq, D.bary_vert]; simp
      have hvj : D.lin i (v j) + D.const i = 0 := by rw [← D.bary_eq, D.bary_vert]; simp [hji]
      have hld : D.lin i d = -1 := by
        dsimp only [d]; rw [map_sub]; linarith
      rw [hld]
      linarith
    change 0 ≤ D.bary (x + t • d) i at hz_nn
    linarith

/- ## Star dual graph `K_{1,3}` is a tree -/

private lemma star_graph_isTree :
    (SimpleGraph.fromRel (fun a b : Fin 4 => (a = 3 ∧ b ≠ 3) ∨ (b = 3 ∧ a ≠ 3))).IsTree := by
  let G := SimpleGraph.fromRel (fun a b : Fin 4 => (a = 3 ∧ b ≠ 3) ∨ (b = 3 ∧ a ≠ 3))
  have hadj : ∀ a b : Fin 4, G.Adj a b ↔ (a = 3 ∧ b ≠ 3) ∨ (b = 3 ∧ a ≠ 3) := by
    intro a b
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
      · exact ⟨hne.symm, Or.inl (Or.inl ⟨rfl, hne⟩)⟩
      · exact ⟨hne, Or.inl (Or.inr ⟨rfl, hne⟩)⟩
  refine ⟨⟨fun a b => ?_⟩, fun u c hc => ?_⟩
  · have hto3 : ∀ x : Fin 4, G.Reachable x 3 := by
      intro x
      by_cases hx : x = 3
      · rw [hx]
      · exact SimpleGraph.Adj.reachable ((hadj x 3).mpr (Or.inr ⟨rfl, hx⟩))
    exact (hto3 a).trans (hto3 b).symm
  · have hlen : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons u v _ h1 p1 =>
      cases p1 with
      | nil => simp at hlen
      | @cons _ w _ h2 p2 =>
        cases p2 with
        | nil => simp at hlen
        | @cons _ z _ h3 p3 =>
          have hnodup : (v :: w :: z :: p3.support.tail).Nodup := by
            simpa [SimpleGraph.Walk.support_cons] using hc.support_nodup
          have h1' := (hadj u v).mp h1
          have h2' := (hadj v w).mp h2
          have h3' := (hadj w z).mp h3
          rcases h1' with ⟨rfl, hv3⟩ | ⟨rfl, hu3⟩
          · rcases h2' with ⟨h, _⟩ | ⟨rfl, _⟩
            · exact hv3 h
            · have hz3 : z ≠ 3 := by
                rcases h3' with ⟨_, hz⟩ | ⟨_, hw⟩
                · exact hz
                · exact absurd rfl hw
              have hmem3 : (3 : Fin 4) ∈ z :: p3.support.tail := by
                have hlast := SimpleGraph.Walk.end_mem_support p3
                simpa [SimpleGraph.Walk.support_cons] using hlast
              have hw_not : (3 : Fin 4) ∉ z :: p3.support.tail :=
                (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
              exact hw_not hmem3
          · rcases h2' with ⟨_, hw3⟩ | ⟨_, hv⟩
            · rcases h3' with ⟨h, _⟩ | ⟨rfl, _⟩
              · exact hw3 h
              · have hv_not : (3 : Fin 4) ∉ w :: 3 :: p3.support.tail :=
                  (List.nodup_cons.mp hnodup).1
                exact hv_not (List.mem_cons_of_mem w List.mem_cons_self)
            · exact absurd rfl hv

/- ## Isometric facet embeddings into `E2` -/

private noncomputable def frameMap (p q s : E3) (p2 q2 n2 : E2) : E3 → E2 :=
  let u1 : E3 := ‖q - p‖⁻¹ • (q - p)
  let w : E3 := (s - p) - inner ℝ (s - p) u1 • u1
  let u2 : E3 := ‖w‖⁻¹ • w
  let e1 : E2 := ‖q2 - p2‖⁻¹ • (q2 - p2)
  fun x => p2 + inner ℝ (x - p) u1 • e1 + inner ℝ (x - p) u2 • n2

private lemma frameMap_props {p q s : E3} {p2 q2 n2 : E2}
    (hpq : q ≠ p)
    (hnoncol : (s - p) - inner ℝ (s - p) (‖q - p‖⁻¹ • (q - p)) • (‖q - p‖⁻¹ • (q - p)) ≠ 0)
    (hdist : ‖q2 - p2‖ = ‖q - p‖)
    (hn2_norm : ‖n2‖ = 1)
    (hn2_orth : inner ℝ (‖q2 - p2‖⁻¹ • (q2 - p2)) n2 = 0) :
    let φ := frameMap p q s p2 q2 n2
    φ p = p2 ∧
    φ q = q2 ∧
    0 < inner ℝ (φ s - p2) n2 ∧
    (∀ x y : E3, x ∈ affineSpan ℝ ({p, q, s} : Set E3) →
      y ∈ affineSpan ℝ ({p, q, s} : Set E3) → dist (φ x) (φ y) = dist x y) ∧
    (∀ a b c : ℝ, a + b + c = 1 →
      φ (a • p + b • q + c • s) = a • φ p + b • φ q + c • φ s) := by
  intro φ
  set u1 : E3 := ‖q - p‖⁻¹ • (q - p)
  set w : E3 := (s - p) - inner ℝ (s - p) u1 • u1
  set u2 : E3 := ‖w‖⁻¹ • w
  set e1 : E2 := ‖q2 - p2‖⁻¹ • (q2 - p2)
  have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hnoncol
  have hu1_norm : ‖u1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp_pos.le), inv_mul_cancel₀ hqp_pos.ne']
  have hu2_norm : ‖u2‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have he1_norm : ‖e1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hdist ▸ hqp_pos.le)),
      inv_mul_cancel₀ (hdist ▸ hqp_pos.ne')]
  have hu11 : inner ℝ u1 u1 = 1 := by rw [real_inner_self_eq_norm_sq, hu1_norm, one_pow]
  have hu22 : inner ℝ u2 u2 = 1 := by rw [real_inner_self_eq_norm_sq, hu2_norm, one_pow]
  have he11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
  have hn22 : inner ℝ n2 n2 = 1 := by rw [real_inner_self_eq_norm_sq, hn2_norm, one_pow]
  have hwu1 : inner ℝ w u1 = 0 := by
    dsimp only [w]
    rw [inner_sub_left, inner_smul_left]
    simp only [conj_trivial, hu11, mul_one, sub_self]
  have hu12 : inner ℝ u2 u1 = 0 := by
    dsimp only [u2]
    rw [inner_smul_left]
    simp only [conj_trivial, hwu1, mul_zero]
  have hu12' : inner ℝ u1 u2 = 0 := by rw [real_inner_comm]; exact hu12
  have hn2_orth' : inner ℝ n2 e1 = 0 := by rw [real_inner_comm]; exact hn2_orth
  have hφ_def : ∀ z : E3, φ z = p2 + inner ℝ (z - p) u1 • e1 + inner ℝ (z - p) u2 • n2 :=
    fun _ => rfl
  have hφp : φ p = p2 := by
    rw [hφ_def]; simp
  have hφq : φ q = q2 := by
    have h1 : inner ℝ (q - p) u1 = ‖q - p‖ := by
      dsimp only [u1]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hqp_pos.ne']
    have h2 : inner ℝ (q - p) u2 = 0 := by
      have hqp_eq : q - p = ‖q - p‖ • u1 := by
        dsimp only [u1]; rw [smul_inv_smul₀ hqp_pos.ne']
      rw [hqp_eq, inner_smul_left, hu12']
      simp
    rw [hφ_def, h1, h2, zero_smul, add_zero, ← hdist]
    dsimp only [e1]
    rw [smul_inv_smul₀ (hdist ▸ hqp_pos.ne'), add_sub_cancel]
  have hφs_n2 : 0 < inner ℝ (φ s - p2) n2 := by
    have hsub : φ s - p2 = inner ℝ (s - p) u1 • e1 + inner ℝ (s - p) u2 • n2 := by
      rw [hφ_def]; abel
    have h1 : inner ℝ (inner ℝ (s - p) u1 • e1) n2 = 0 := by
      rw [inner_smul_left]; simp only [conj_trivial]; rw [hn2_orth, mul_zero]
    have h2 : inner ℝ (inner ℝ (s - p) u2 • n2) n2 = inner ℝ (s - p) u2 := by
      rw [inner_smul_left]; simp only [conj_trivial]; rw [hn22, mul_one]
    rw [hsub, inner_add_left, h1, h2, zero_add]
    have hsu2 : inner ℝ (s - p) u2 = ‖w‖ := by
      have hsp : s - p = w + inner ℝ (s - p) u1 • u1 := by dsimp only [w]; abel
      rw [hsp, inner_add_left, inner_smul_left]
      simp only [conj_trivial, hu12', mul_zero, add_zero]
      dsimp only [u2]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hw_pos.ne']
    rw [hsu2]
    exact hw_pos
  have hisom : ∀ x y : E3, x ∈ affineSpan ℝ ({p, q, s} : Set E3) →
      y ∈ affineSpan ℝ ({p, q, s} : Set E3) → dist (φ x) (φ y) = dist x y := by
    intro x y hx hy
    have hxy_dir : x - y ∈ Submodule.span ℝ ({u1, u2} : Set E3) := by
      have hmem : x -ᵥ y ∈ (affineSpan ℝ ({p, q, s} : Set E3)).direction :=
        AffineSubspace.vsub_mem_direction hx hy
      rw [direction_affineSpan, vsub_eq_sub] at hmem
      have hle : vectorSpan ℝ ({p, q, s} : Set E3) ≤ Submodule.span ℝ ({u1, u2} : Set E3) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a -ᵥ b ∈ Submodule.span ℝ ({u1, u2} : Set E3)
        rw [vsub_eq_sub]
        have hu1_mem : u1 ∈ Submodule.span ℝ ({u1, u2} : Set E3) :=
          Submodule.subset_span (Set.mem_insert u1 {u2})
        have hu2_mem : u2 ∈ Submodule.span ℝ ({u1, u2} : Set E3) :=
          Submodule.subset_span (Set.mem_insert_of_mem u1 (Set.mem_singleton u2))
        have hpt : ∀ z ∈ ({p, q, s} : Set E3), z - p ∈ Submodule.span ℝ ({u1, u2} : Set E3) := by
          intro z hz
          rcases hz with hzp | hzq | hzs
          · rw [hzp, sub_self]; exact Submodule.zero_mem _
          · rw [hzq]
            have : q - p = ‖q - p‖ • u1 := by dsimp only [u1]; rw [smul_inv_smul₀ hqp_pos.ne']
            rw [this]
            exact Submodule.smul_mem _ _ hu1_mem
          · rw [hzs]
            have : s - p = ‖w‖ • u2 + inner ℝ (s - p) u1 • u1 := by
              dsimp only [u2]; rw [smul_inv_smul₀ hw_pos.ne']; dsimp only [w]; abel
            rw [this]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu2_mem) (Submodule.smul_mem _ _ hu1_mem)
        have : a - b = (a - p) - (b - p) := by abel
        rw [this]
        exact Submodule.sub_mem _ (hpt a ha) (hpt b hb)
      exact hle hmem
    have hdecomp : x - y = inner ℝ (x - y) u1 • u1 + inner ℝ (x - y) u2 • u2 := by
      rw [Submodule.mem_span_pair] at hxy_dir
      rcases hxy_dir with ⟨c1, c2, hce⟩
      have hproj : ∀ (a b : E3) (k1 k2 : ℝ), inner ℝ a a = 1 → inner ℝ b a = 0 →
          inner ℝ (k1 • a + k2 • b) a = k1 := by
        intro a b k1 k2 haa hba
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial, haa, hba]; ring
      have hc1 : inner ℝ (c1 • u1 + c2 • u2) u1 = c1 := hproj u1 u2 c1 c2 hu11 hu12
      have hc2 : inner ℝ (c1 • u1 + c2 • u2) u2 = c2 := by
        rw [add_comm]; exact hproj u2 u1 c2 c1 hu22 hu12'
      rw [← hce, hc1, hc2]
    have hφdiff : φ x - φ y = inner ℝ (x - y) u1 • e1 + inner ℝ (x - y) u2 • n2 := by
      rw [hφ_def x, hφ_def y]
      have h1 : inner ℝ (x - p) u1 - inner ℝ (y - p) u1 = inner ℝ (x - y) u1 := by
        rw [← inner_sub_left]; congr 1; abel
      have h2 : inner ℝ (x - p) u2 - inner ℝ (y - p) u2 = inner ℝ (x - y) u2 := by
        rw [← inner_sub_left]; congr 1; abel
      rw [← h1, ← h2, sub_smul, sub_smul]
      abel
    have hsq : dist (φ x) (φ y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hφdiff]
      conv_rhs => rw [hdecomp]
      have hcomb : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
          (a b : F) (c1 c2 : ℝ), inner ℝ a a = 1 → inner ℝ b b = 1 → inner ℝ a b = 0 →
          inner ℝ (c1 • a + c2 • b) (c1 • a + c2 • b) = c1 ^ 2 + c2 ^ 2 := by
        intro F _ _ a b c1 c2 haa hbb hab
        have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right]
        simp only [conj_trivial, haa, hbb, hab, hba]
        ring
      rw [hcomb e1 n2 _ _ he11 hn22 hn2_orth, hcomb u1 u2 _ _ hu11 hu22 hu12']
    nlinarith [dist_nonneg (x := φ x) (y := φ y), dist_nonneg (x := x) (y := y)]
  have haff : ∀ a b c : ℝ, a + b + c = 1 →
      φ (a • p + b • q + c • s) = a • φ p + b • φ q + c • φ s := by
    intro a b c habc
    have hsub : (a • p + b • q + c • s) - p =
        a • (p - p) + b • (q - p) + c • (s - p) := by
      calc (a • p + b • q + c • s) - p
          = (a • p + b • q + c • s) - (a + b + c) • p := by rw [habc, one_smul]
        _ = _ := by rw [add_smul, add_smul, smul_sub, smul_sub, smul_sub]; abel
    rw [hφ_def, hφ_def p, hφ_def q, hφ_def s, hsub,
      inner_add_left, inner_add_left, inner_add_left, inner_add_left]
    simp only [inner_smul_left, conj_trivial, add_smul, mul_smul, smul_add]
    have hp2 : p2 = a • p2 + b • p2 + c • p2 := by rw [← add_smul, ← add_smul, habc, one_smul]
    conv_lhs => rw [hp2]
    abel
  exact ⟨hφp, hφq, hφs_n2, hisom, haff⟩

private lemma frameMap_eq_on_edge {p q s₁ s₂ : E3} {p2 q2 n₁ n₂ : E2}
    (hpq : q ≠ p)
    (_hdist : ‖q2 - p2‖ = ‖q - p‖)
    {x : E3} (hx : ∃ t : ℝ, x = (1 - t) • p + t • q) :
    frameMap p q s₁ p2 q2 n₁ x = frameMap p q s₂ p2 q2 n₂ x := by
  rcases hx with ⟨t, rfl⟩
  set u1 : E3 := ‖q - p‖⁻¹ • (q - p)
  have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hu11 : inner ℝ u1 u1 = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp_pos.le),
      inv_mul_cancel₀ hqp_pos.ne', one_pow]
  have hdiff : ((1 - t) • p + t • q) - p = (t * ‖q - p‖) • u1 := by
    have : ((1 - t) • p + t • q) - p = t • (q - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [this]
    dsimp only [u1]
    rw [mul_smul, smul_inv_smul₀ hqp_pos.ne']
  have horth : ∀ s : E3,
      inner ℝ (((1 - t) • p + t • q) - p)
        (‖(s - p) - inner ℝ (s - p) u1 • u1‖⁻¹ • ((s - p) - inner ℝ (s - p) u1 • u1)) = 0 := by
    intro s
    set cs : ℝ := inner ℝ (s - p) u1
    have hinner0 : inner ℝ u1 ((s - p) - cs • u1) = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm (s - p) u1, hu11]
      dsimp only [cs]; ring
    rw [hdiff, inner_smul_left, inner_smul_right, hinner0]
    simp
  change p2 + inner ℝ (((1 - t) • p + t • q) - p) u1 • (‖q2 - p2‖⁻¹ • (q2 - p2)) +
      inner ℝ (((1 - t) • p + t • q) - p)
        (‖(s₁ - p) - inner ℝ (s₁ - p) u1 • u1‖⁻¹ • ((s₁ - p) - inner ℝ (s₁ - p) u1 • u1)) • n₁ =
    p2 + inner ℝ (((1 - t) • p + t • q) - p) u1 • (‖q2 - p2‖⁻¹ • (q2 - p2)) +
      inner ℝ (((1 - t) • p + t • q) - p)
        (‖(s₂ - p) - inner ℝ (s₂ - p) u1 • u1‖⁻¹ • ((s₂ - p) - inner ℝ (s₂ - p) u1 • u1)) • n₂
  rw [horth s₁, horth s₂, zero_smul, zero_smul]

private noncomputable def outwardNormal (p2 q2 r2 : E2) : E2 :=
  let e1 : E2 := ‖q2 - p2‖⁻¹ • (q2 - p2)
  let n : E2 := rot90 e1
  if inner ℝ (r2 - p2) n < 0 then n else -n

private lemma outwardNormal_props {p2 q2 r2 : E2} (hpq : q2 ≠ p2)
    (hdet : det2 (q2 - p2) (r2 - p2) ≠ 0) :
    let n := outwardNormal p2 q2 r2
    ‖n‖ = 1 ∧
    inner ℝ (‖q2 - p2‖⁻¹ • (q2 - p2)) n = 0 ∧
    inner ℝ (r2 - p2) n < 0 := by
  set e1 : E2 := ‖q2 - p2‖⁻¹ • (q2 - p2)
  have hqp_pos : 0 < ‖q2 - p2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have he1_norm : ‖e1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp_pos.le), inv_mul_cancel₀ hqp_pos.ne']
  have hrn_ne : inner ℝ (r2 - p2) (rot90 e1) ≠ 0 := by
    rw [real_inner_comm, inner_rot90_left, det2_smul_left]
    exact mul_ne_zero (inv_ne_zero hqp_pos.ne') hdet
  dsimp only [outwardNormal]
  split_ifs with hlt
  · exact ⟨by rw [norm_rot90, he1_norm], inner_rot90_self e1, hlt⟩
  · refine ⟨by rw [norm_neg, norm_rot90, he1_norm],
      by rw [inner_neg_right, inner_rot90_self, neg_zero], ?_⟩
    rw [inner_neg_right]
    have hgt : 0 < inner ℝ (r2 - p2) (rot90 e1) :=
      lt_of_le_of_ne (not_lt.mp hlt) hrn_ne.symm
    linarith

private lemma noncollinear_of_affineIndependent {v : Fin 4 → E3} (haff : AffineIndependent ℝ v)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (v k - v i) - inner ℝ (v k - v i) (‖v j - v i‖⁻¹ • (v j - v i)) •
      (‖v j - v i‖⁻¹ • (v j - v i)) ≠ 0 := by
  intro h0
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v i).mp haff
  have hmem : v k - v i =
      (inner ℝ (v k - v i) (‖v j - v i‖⁻¹ • (v j - v i)) * ‖v j - v i‖⁻¹) • (v j - v i) := by
    have h1 := sub_eq_zero.mp h0
    rwa [smul_smul] at h1
  let e : Fin 2 → {x : Fin 4 // x ≠ i} := ![⟨j, hij.symm⟩, ⟨k, hik.symm⟩]
  have he_inj : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [e, hjk, hjk.symm] at hab ⊢
  have hli2 := hli.comp e he_inj
  let c : ℝ := inner ℝ (v k - v i) (‖v j - v i‖⁻¹ • (v j - v i)) * ‖v j - v i‖⁻¹
  have hsum : ∑ m : Fin 2, (![-c, (1 : ℝ)] m) • (v (e m) -ᵥ v i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e, vsub_eq_sub, one_smul, neg_smul]
    rw [hmem]
    dsimp only [c]
    abel
  have h10 := Fintype.linearIndependent_iff.mp hli2 ![-c, 1] hsum 1
  simp at h10

private lemma det2_pos_of_frameMap_verts {a b c : E2}
    (_hab : b ≠ a) (hdet : det2 (b - a) (c - a) ≠ 0) :
    det2 (b - a) (c - a) ≠ 0 ∧ det2 (c - b) (a - b) ≠ 0 ∧ det2 (a - c) (b - c) ≠ 0 := by
  have h1 : det2 (c - b) (a - b) = det2 (b - a) (c - a) := by
    unfold det2; simp; ring
  have h2 : det2 (a - c) (b - c) = det2 (b - a) (c - a) := by
    unfold det2; simp; ring
  exact ⟨hdet, by rwa [h1], by rwa [h2]⟩

private lemma open_triangle_disjoint_base_flap {p2 q2 r2 d2 : E2}
    (hpq : q2 ≠ p2) (hdet : det2 (q2 - p2) (r2 - p2) ≠ 0)
    (hd : 0 < inner ℝ (d2 - p2) (outwardNormal p2 q2 r2)) :
    ∀ (x y : E2),
      (∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ x = a • p2 + b • q2 + c • r2) →
      (∃ a' b' c' : ℝ, 0 < a' ∧ 0 < b' ∧ 0 < c' ∧ a' + b' + c' = 1 ∧ y = a' • p2 + b' • q2 + c' • d2) →
      x ≠ y := by
  obtain ⟨_, horth, hrneg⟩ := outwardNormal_props hpq hdet
  set n := outwardNormal p2 q2 r2
  have hqp_pos : 0 < ‖q2 - p2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hqn : inner ℝ (q2 - p2) n = 0 := by
    have : q2 - p2 = ‖q2 - p2‖ • (‖q2 - p2‖⁻¹ • (q2 - p2)) := by
      rw [smul_inv_smul₀ hqp_pos.ne']
    rw [this, inner_smul_left]
    simp [horth]
  rintro x y ⟨a, b, c, -, -, hc, habc, rfl⟩ ⟨a', b', c', -, -, hc', habc', rfl⟩ heq
  have hx : inner ℝ ((a • p2 + b • q2 + c • r2) - p2) n = c * inner ℝ (r2 - p2) n := by
    have hsub : (a • p2 + b • q2 + c • r2) - p2 = b • (q2 - p2) + c • (r2 - p2) := by
      calc (a • p2 + b • q2 + c • r2) - p2
          = (a • p2 + b • q2 + c • r2) - (a + b + c) • p2 := by rw [habc, one_smul]
        _ = _ := by rw [add_smul, add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, hqn, mul_zero, zero_add]
  have hy : inner ℝ ((a' • p2 + b' • q2 + c' • d2) - p2) n = c' * inner ℝ (d2 - p2) n := by
    have hsub : (a' • p2 + b' • q2 + c' • d2) - p2 = b' • (q2 - p2) + c' • (d2 - p2) := by
      calc (a' • p2 + b' • q2 + c' • d2) - p2
          = (a' • p2 + b' • q2 + c' • d2) - (a' + b' + c') • p2 := by rw [habc', one_smul]
        _ = _ := by rw [add_smul, add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, hqn, mul_zero, zero_add]
  have hlt : inner ℝ ((a • p2 + b • q2 + c • r2) - p2) n < 0 := by
    rw [hx]; exact mul_neg_of_pos_of_neg hc hrneg
  have hgt : 0 < inner ℝ ((a' • p2 + b' • q2 + c' • d2) - p2) n := by
    rw [hy]; exact mul_pos hc' hd
  rw [heq] at hlt
  linarith

private lemma det2_mul_sign_of_outwardNormal {p2 q2 r2 d2 : E2}
    (hpq : q2 ≠ p2) (hdet : det2 (q2 - p2) (r2 - p2) ≠ 0)
    (hd : 0 < inner ℝ (d2 - p2) (outwardNormal p2 q2 r2)) :
    det2 (q2 - p2) (r2 - p2) * det2 (q2 - p2) (d2 - p2) < 0 := by
  have hqp_pos : 0 < ‖q2 - p2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  set e1 : E2 := ‖q2 - p2‖⁻¹ • (q2 - p2)
  have hrel : ∀ z : E2, inner ℝ z (rot90 e1) = ‖q2 - p2‖⁻¹ * det2 (q2 - p2) z := by
    intro z
    rw [real_inner_comm, inner_rot90_left, det2_smul_left]
  dsimp only [outwardNormal] at hd
  split_ifs at hd with hlt
  · rw [hrel] at hlt hd
    have hr : det2 (q2 - p2) (r2 - p2) < 0 := by
      by_contra h; push Not at h
      have := mul_nonneg (inv_nonneg.mpr hqp_pos.le) h
      linarith
    have hd' : 0 < det2 (q2 - p2) (d2 - p2) := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hqp_pos.le) h
      linarith
    exact mul_neg_of_neg_of_pos hr hd'
  · rw [inner_neg_right, hrel] at hd
    rw [hrel] at hlt
    have hr : 0 < det2 (q2 - p2) (r2 - p2) := by
      have hge : 0 ≤ ‖q2 - p2‖⁻¹ * det2 (q2 - p2) (r2 - p2) := not_lt.mp hlt
      have hnn : 0 ≤ det2 (q2 - p2) (r2 - p2) := by
        by_contra h; push Not at h
        have := mul_neg_of_pos_of_neg (inv_pos.mpr hqp_pos) h
        linarith
      exact lt_of_le_of_ne hnn hdet.symm
    have hd' : det2 (q2 - p2) (d2 - p2) < 0 := by
      by_contra h; push Not at h
      have := mul_nonneg (inv_nonneg.mpr hqp_pos.le) h
      linarith
    exact mul_neg_of_pos_of_neg hr hd'

private lemma open_triangle_disjoint_flaps {A B C D3 : E3} {a b c d1 d2 : E2}
    (hli : LinearIndependent ℝ ![‖A - B‖⁻¹ • (A - B), ‖C - B‖⁻¹ • (C - B), ‖D3 - B‖⁻¹ • (D3 - B)])
    (hBA : A ≠ B) (hBC : C ≠ B) (hBD : D3 ≠ B)
    (hba : a ≠ b) (hbc : c ≠ b) (hbd1 : d1 ≠ b) (hbd2 : d2 ≠ b)
    (hdistA : dist a b = dist A B) (hdistC : dist c b = dist C B)
    (hdistAC : dist a c = dist A C)
    (hdistD1 : dist d1 b = dist D3 B) (hdistAD1 : dist a d1 = dist A D3)
    (hdistD2 : dist d2 b = dist D3 B) (hdistCD2 : dist c d2 = dist C D3)
    (hdet : det2 (a - b) (c - b) ≠ 0)
    (hopp1 : det2 (a - b) (c - b) * det2 (a - b) (d1 - b) < 0)
    (hopp2 : det2 (c - b) (a - b) * det2 (c - b) (d2 - b) < 0) :
    ∀ (x y : E2),
      (∃ s t r : ℝ, 0 < s ∧ 0 < t ∧ 0 < r ∧ s + t + r = 1 ∧ x = s • a + t • b + r • d1) →
      (∃ s' t' r' : ℝ, 0 < s' ∧ 0 < t' ∧ 0 < r' ∧ s' + t' + r' = 1 ∧ y = s' • c + t' • b + r' • d2) →
      x ≠ y := by
  have hinner_of_dist : ∀ {P1 Q1 R1 : E3} {p1 q1 r1 : E2},
      dist p1 q1 = dist P1 Q1 → dist r1 q1 = dist R1 Q1 → dist p1 r1 = dist P1 R1 →
      inner ℝ (p1 - q1) (r1 - q1) = inner ℝ (P1 - Q1) (R1 - Q1) := by
    intro P1 Q1 R1 p1 q1 r1 h1 h2 h3
    have h2d : ‖(p1 - q1) - (r1 - q1)‖ ^ 2 = ‖p1 - q1‖ ^ 2 - 2 * inner ℝ (p1 - q1) (r1 - q1) + ‖r1 - q1‖ ^ 2 :=
      norm_sub_sq_real (p1 - q1) (r1 - q1)
    have h3d : ‖(P1 - Q1) - (R1 - Q1)‖ ^ 2 = ‖P1 - Q1‖ ^ 2 - 2 * inner ℝ (P1 - Q1) (R1 - Q1) + ‖R1 - Q1‖ ^ 2 :=
      norm_sub_sq_real (P1 - Q1) (R1 - Q1)
    rw [sub_sub_sub_cancel_right] at h2d h3d
    simp only [dist_eq_norm] at h1 h2 h3
    rw [h1, h2, h3] at h2d
    linarith
  set U : E3 := ‖A - B‖⁻¹ • (A - B)
  set V : E3 := ‖C - B‖⁻¹ • (C - B)
  set W : E3 := ‖D3 - B‖⁻¹ • (D3 - B)
  set u : E2 := ‖a - b‖⁻¹ • (a - b)
  set v : E2 := ‖c - b‖⁻¹ • (c - b)
  set w₁ : E2 := ‖d1 - b‖⁻¹ • (d1 - b)
  set w₂ : E2 := ‖d2 - b‖⁻¹ • (d2 - b)
  have hABp : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBA)
  have hCBp : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC)
  have hDBp : 0 < ‖D3 - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBD)
  have habp : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hba)
  have hcbp : 0 < ‖c - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbc)
  have hd1p : 0 < ‖d1 - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbd1)
  have hd2p : 0 < ‖d2 - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbd2)
  have hna : ‖a - b‖ = ‖A - B‖ := by simpa [dist_eq_norm] using hdistA
  have hnc : ‖c - b‖ = ‖C - B‖ := by simpa [dist_eq_norm] using hdistC
  have hnd1 : ‖d1 - b‖ = ‖D3 - B‖ := by simpa [dist_eq_norm] using hdistD1
  have hnd2 : ‖d2 - b‖ = ‖D3 - B‖ := by simpa [dist_eq_norm] using hdistD2
  have hU : ‖U‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hABp.le), inv_mul_cancel₀ hABp.ne']
  have hV : ‖V‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hCBp.le), inv_mul_cancel₀ hCBp.ne']
  have hW : ‖W‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDBp.le), inv_mul_cancel₀ hDBp.ne']
  have hu : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr habp.le), inv_mul_cancel₀ habp.ne']
  have hv : ‖v‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcbp.le), inv_mul_cancel₀ hcbp.ne']
  have hw₁ : ‖w₁‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd1p.le), inv_mul_cancel₀ hd1p.ne']
  have hw₂ : ‖w₂‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd2p.le), inv_mul_cancel₀ hd2p.ne']
  have huv : inner ℝ u v = inner ℝ U V := by
    dsimp only [u, v, U, V]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hna, hnc, hinner_of_dist hdistA hdistC hdistAC]
  have huw₁ : inner ℝ u w₁ = inner ℝ U W := by
    dsimp only [u, w₁, U, W]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hna, hnd1, hinner_of_dist hdistA hdistD1 hdistAD1]
  have hvw₂ : inner ℝ v w₂ = inner ℝ V W := by
    dsimp only [v, w₂, V, W]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, hnc, hnd2, hinner_of_dist hdistC hdistD2 hdistCD2]
  have hduv : det2 u v ≠ 0 := by
    dsimp only [u, v]
    rw [det2_smul_left, det2_smul_right]
    exact mul_ne_zero (inv_ne_zero habp.ne') (mul_ne_zero (inv_ne_zero hcbp.ne') hdet)
  have hopp1' : det2 u v * det2 u w₁ < 0 := by
    dsimp only [u, v, w₁]
    rw [det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right]
    have hfac : 0 < ‖a - b‖⁻¹ * ‖c - b‖⁻¹ * (‖a - b‖⁻¹ * ‖d1 - b‖⁻¹) := by positivity
    have hrew : ‖a - b‖⁻¹ * (‖c - b‖⁻¹ * det2 (a - b) (c - b)) *
        (‖a - b‖⁻¹ * (‖d1 - b‖⁻¹ * det2 (a - b) (d1 - b))) =
        (‖a - b‖⁻¹ * ‖c - b‖⁻¹ * (‖a - b‖⁻¹ * ‖d1 - b‖⁻¹)) *
          (det2 (a - b) (c - b) * det2 (a - b) (d1 - b)) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg hfac hopp1
  have hopp2' : 0 < det2 u v * det2 v w₂ := by
    dsimp only [u, v, w₂]
    rw [det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right]
    have hfac : 0 < ‖a - b‖⁻¹ * ‖c - b‖⁻¹ * (‖c - b‖⁻¹ * ‖d2 - b‖⁻¹) := by positivity
    have hneg : det2 (a - b) (c - b) = -det2 (c - b) (a - b) := by rw [det2_symm]
    have hrew : ‖a - b‖⁻¹ * (‖c - b‖⁻¹ * det2 (a - b) (c - b)) *
        (‖c - b‖⁻¹ * (‖d2 - b‖⁻¹ * det2 (c - b) (d2 - b))) =
        (‖a - b‖⁻¹ * ‖c - b‖⁻¹ * (‖c - b‖⁻¹ * ‖d2 - b‖⁻¹)) *
          (-(det2 (c - b) (a - b) * det2 (c - b) (d2 - b))) := by rw [hneg]; ring
    rw [hrew]
    exact mul_pos hfac (by linarith)
  rintro x y ⟨s, t, r, hs, _, hr, hstr, rfl⟩ ⟨s', t', r', hs', _, hr', hstr', rfl⟩ heq
  have hsub1 : (s • a + t • b + r • d1) - b = (s * ‖a - b‖) • u + (r * ‖d1 - b‖) • w₁ := by
    have h1 : (s • a + t • b + r • d1) - b = s • (a - b) + r • (d1 - b) := by
      calc (s • a + t • b + r • d1) - b
          = (s • a + t • b + r • d1) - (s + t + r) • b := by rw [hstr, one_smul]
        _ = _ := by rw [add_smul, add_smul, smul_sub, smul_sub]; abel
    rw [h1]
    dsimp only [u, w₁]
    rw [mul_smul, mul_smul, smul_inv_smul₀ habp.ne', smul_inv_smul₀ hd1p.ne']
  have hsub2 : (s' • c + t' • b + r' • d2) - b = (s' * ‖c - b‖) • v + (r' * ‖d2 - b‖) • w₂ := by
    have h1 : (s' • c + t' • b + r' • d2) - b = s' • (c - b) + r' • (d2 - b) := by
      calc (s' • c + t' • b + r' • d2) - b
          = (s' • c + t' • b + r' • d2) - (s' + t' + r') • b := by rw [hstr', one_smul]
        _ = _ := by rw [add_smul, add_smul, smul_sub, smul_sub]; abel
    rw [h1]
    dsimp only [v, w₂]
    rw [mul_smul, mul_smul, smul_inv_smul₀ hcbp.ne', smul_inv_smul₀ hd2p.ne']
  have hcone_eq : (s * ‖a - b‖) • u + (r * ‖d1 - b‖) • w₁ =
      (s' * ‖c - b‖) • v + (r' * ‖d2 - b‖) • w₂ := by
    rw [← hsub1, ← hsub2, heq]
  exact disjoint_open_cones_3d hU hV hW hli hu hv hw₁ hw₂ huv huw₁ hvw₂ hduv hopp1' hopp2'
    (s * ‖a - b‖) (r * ‖d1 - b‖) (s' * ‖c - b‖) (r' * ‖d2 - b‖)
    (mul_pos hs habp) (mul_pos hr hd1p) (mul_pos hs' hcbp) (mul_pos hr' hd2p) hcone_eq

end OMA.P_wp_shephard_R1_H1

open OMA.P_wp_shephard_R1_H1 in
theorem OMA.solution : OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1.H1 := by
  classical
  intro S hcard h0 _hirr
  let eS : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
  let v : Fin 4 → E3 := fun i => (eS i).1
  have hrange : Set.range v = (S : Set E3) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (eS i).2
    · intro hx; exact ⟨eS.symm ⟨x, hx⟩, by simp [v]⟩
  rw [← hrange] at h0 ⊢
  let P : Set E3 := convexHull ℝ (Set.range v)
  have haff : AffineIndependent ℝ v := affineIndependent_of_card_four_interior ⟨0, h0⟩
  let D : SimplexData v := mkSimplexData haff
  let F : Fin 4 → Set E3 := fun k => face D ({k}ᶜ)
  let E_edge : Fin 4 → Fin 4 → Set E3 := fun i j => face D {i, j}
  have hF_inj : Function.Injective F := fun i j hij => by
    have hcompl : ({i}ᶜ : Finset (Fin 4)) = {j}ᶜ := face_injective D hij
    have hsing : ({i} : Finset (Fin 4)) = {j} := compl_injective hcompl
    exact Finset.singleton_injective hsing
  have hF_mem : ∀ k : Fin 4, F k ∈ faces P 2 := by
    intro k
    have hne : ({k}ᶜ : Finset (Fin 4)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard_c : ({k}ᶜ : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_compl]; simp
      rw [hemp, Finset.card_empty] at hcard_c
      omega
    refine ⟨isExposed_face D hne, face_nonempty D hne, ?_⟩
    rw [finrank_vectorSpan_face haff D hne, Finset.card_compl]
    simp
  have hE_mem : ∀ {i j : Fin 4}, i ≠ j → E_edge i j ∈ faces P 1 := by
    intro i j hij
    have hne : ({i, j} : Finset (Fin 4)).Nonempty := ⟨i, by simp⟩
    refine ⟨isExposed_face D hne, face_nonempty D hne, ?_⟩
    rw [finrank_vectorSpan_face haff D hne, Finset.card_pair hij]
  have hfaces2_eq : ∀ G ∈ faces P 2, ∃ k : Fin 4, G = F k := by
    rintro G ⟨hexp, hne, hdim⟩
    obtain ⟨I, hIne, rfl⟩ := face_eq_of_isExposed D hexp hne
    rw [finrank_vectorSpan_face haff D hIne] at hdim
    have hIcard : I.card = 3 := by
      have : 1 ≤ I.card := Finset.card_pos.mpr hIne
      omega
    have hc_card : Iᶜ.card = 1 := by
      have := Finset.card_compl I
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc_card
    refine ⟨k, ?_⟩
    have hIeq : I = {k}ᶜ := by rw [← compl_compl I, hk]
    rw [hIeq]
  have hF_inter : ∀ {i j : Fin 4}, i ≠ j → F i ∩ F j = face D ({i, j}ᶜ) := by
    intro i j _
    dsimp only [F]
    rw [face_inter]
    congr 1
    ext m
    simp
  let U : Set (Set E3) := {E_edge 0 1, E_edge 1 2, E_edge 2 0}
  have hU_sub : U ⊆ faces P 1 := by
    rintro _ (rfl | rfl | rfl)
    · exact hE_mem (by decide)
    · exact hE_mem (by decide)
    · exact hE_mem (by decide)
  have hF32 : F 3 ∩ F 2 = E_edge 0 1 := by
    rw [hF_inter (by decide)]
    exact congrArg (face D) (by decide)
  have hF30 : F 3 ∩ F 0 = E_edge 1 2 := by
    rw [hF_inter (by decide)]
    exact congrArg (face D) (by decide)
  have hF31 : F 3 ∩ F 1 = E_edge 2 0 := by
    rw [hF_inter (by decide)]
    exact congrArg (face D) (by decide)
  have hmemU_iff : ∀ a b : Fin 4, F a ∩ F b ∈ U ↔ (a = 3 ∧ b ≠ 3) ∨ (b = 3 ∧ a ≠ 3) := by
    intro a b
    have hF_inter_neq : ∀ {i j : Fin 4}, i ≠ j → (F i ∩ F j ∈ U ↔
        (i = 3 ∨ j = 3)) := by
      intro i j hij
      rw [hF_inter hij]
      have hiff : face D ({i, j}ᶜ) ∈ U ↔
          ({i, j}ᶜ : Finset (Fin 4)) = {0, 1} ∨
          ({i, j}ᶜ : Finset (Fin 4)) = {1, 2} ∨
          ({i, j}ᶜ : Finset (Fin 4)) = {2, 0} := by
        simp only [U, E_edge, Set.mem_insert_iff, Set.mem_singleton_iff,
          (face_injective D).eq_iff]
      rw [hiff]
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
    by_cases hab : a = b
    · subst hab
      have hnot : F a ∩ F a ∉ U := by
        rw [Set.inter_self]
        intro hmem
        have h1 := (hU_sub hmem).2.2
        have h2 := (hF_mem a).2.2
        omega
      exact ⟨fun h => absurd h hnot, fun h => by rcases h with ⟨h3, hne⟩ | ⟨h3, hne⟩ <;> exact absurd h3 hne⟩
    · rw [hF_inter_neq hab]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, fun h => hab h.symm⟩
        · exact Or.inr ⟨rfl, hab⟩
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
  -- Base embedding into E2
  have hv10 : v 1 ≠ v 0 := haff.injective.ne (by decide)
  have hv21 : v 2 ≠ v 1 := haff.injective.ne (by decide)
  have hv02 : v 0 ≠ v 2 := haff.injective.ne (by decide)
  have hv30 : v 3 ≠ v 0 := haff.injective.ne (by decide)
  have hv31 : v 3 ≠ v 1 := haff.injective.ne (by decide)
  have hv32 : v 3 ≠ v 2 := haff.injective.ne (by decide)
  let a2 : E2 := 0
  let b2 : E2 := WithLp.toLp 2 ![‖v 1 - v 0‖, 0]
  let n0 : E2 := WithLp.toLp 2 ![0, 1]
  have hb2_norm : ‖b2 - a2‖ = ‖v 1 - v 0‖ := by
    rw [sub_zero]
    have hsq : ‖b2‖ ^ 2 = ‖v 1 - v 0‖ ^ 2 := by rw [norm_sq_e2]; simp [b2]
    nlinarith [norm_nonneg b2, norm_nonneg (v 1 - v 0)]
  have hn0_norm : ‖n0‖ = 1 := by
    have hsq : ‖n0‖ ^ 2 = 1 := by rw [norm_sq_e2]; simp [n0]
    nlinarith [norm_nonneg n0]
  have hn0_orth : inner ℝ (‖b2 - a2‖⁻¹ • (b2 - a2)) n0 = 0 := by
    rw [inner_smul_left, inner_e2]
    simp [a2, b2, n0]
  set φ3 : E3 → E2 := frameMap (v 0) (v 1) (v 2) a2 b2 n0
  obtain ⟨hφ3_0, hφ3_1, hφ3_2n, hφ3_isom, hφ3_aff⟩ :=
    frameMap_props (p := v 0) (q := v 1) (s := v 2) (p2 := a2) (q2 := b2) (n2 := n0)
      hv10 (noncollinear_of_affineIndependent haff (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      hb2_norm hn0_norm hn0_orth
  change φ3 (v 0) = a2 at hφ3_0
  change φ3 (v 1) = b2 at hφ3_1
  change ∀ a b c : ℝ, a + b + c = 1 →
    φ3 (a • v 0 + b • v 1 + c • v 2) = a • φ3 (v 0) + b • φ3 (v 1) + c • φ3 (v 2) at hφ3_aff
  let c2 : E2 := φ3 (v 2)
  have hba_ne : b2 ≠ a2 := by
    intro h
    have := hb2_norm
    rw [h, sub_self, norm_zero] at this
    exact hv10 (sub_eq_zero.mp (norm_eq_zero.mp this.symm))
  have hdet_abc : det2 (b2 - a2) (c2 - a2) ≠ 0 := by
    have hc2_y : 0 < c2 1 := by
      have : inner ℝ (c2 - a2) n0 = c2 1 := by rw [inner_e2]; simp [a2, n0]
      linarith [hφ3_2n]
    have hpos : 0 < ‖v 1 - v 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv10)
    have hval : det2 (b2 - a2) (c2 - a2) = ‖v 1 - v 0‖ * c2 1 := by
      unfold det2; simp [a2, b2]
    rw [hval]
    exact (mul_pos hpos hc2_y).ne'
  obtain ⟨hdet01, hdet12, hdet20⟩ := det2_pos_of_frameMap_verts hba_ne hdet_abc
  have hF3_span : ∀ i : Fin 4, i ≠ 3 → v i ∈ affineSpan ℝ ({v 0, v 1, v 2} : Set E3) := by
    intro i hi
    fin_cases i
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact absurd rfl hi
  have hdist_ab : dist b2 a2 = dist (v 1) (v 0) := by
    simp only [dist_eq_norm, hb2_norm]
  have hdist_bc : dist c2 b2 = dist (v 2) (v 1) := by
    rw [← hφ3_1]
    exact hφ3_isom (v 2) (v 1) (hF3_span 2 (by decide)) (hF3_span 1 (by decide))
  have hdist_ca : dist a2 c2 = dist (v 0) (v 2) := by
    rw [← hφ3_0]
    exact hφ3_isom (v 0) (v 2) (hF3_span 0 (by decide)) (hF3_span 2 (by decide))
  have hcb_ne : c2 ≠ b2 := by
    intro h; rw [h, dist_self] at hdist_bc
    exact hv21 (dist_eq_zero.mp hdist_bc.symm)
  have hac_ne : a2 ≠ c2 := by
    intro h; rw [h, dist_self] at hdist_ca
    exact hv02 (dist_eq_zero.mp hdist_ca.symm)
  -- Three flap maps across edges (v0,v1), (v1,v2), (v2,v0)
  let n2 := outwardNormal a2 b2 c2
  let n0' := outwardNormal b2 c2 a2
  let n1 := outwardNormal c2 a2 b2
  obtain ⟨hn2_norm, hn2_orth, _⟩ := outwardNormal_props hba_ne hdet01
  obtain ⟨hn0'_norm, hn0'_orth, _⟩ := outwardNormal_props hcb_ne hdet12
  obtain ⟨hn1_norm, hn1_orth, _⟩ := outwardNormal_props hac_ne hdet20
  set φ2 : E3 → E2 := frameMap (v 0) (v 1) (v 3) a2 b2 n2
  set φ0 : E3 → E2 := frameMap (v 1) (v 2) (v 3) b2 c2 n0'
  set φ1 : E3 → E2 := frameMap (v 2) (v 0) (v 3) c2 a2 n1
  obtain ⟨hφ2_0, hφ2_1, hφ2_3n, hφ2_isom, hφ2_aff⟩ :=
    frameMap_props (p := v 0) (q := v 1) (s := v 3) (p2 := a2) (q2 := b2) (n2 := n2)
      hv10 (noncollinear_of_affineIndependent haff (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide))
      (by simpa [dist_eq_norm] using hdist_ab) hn2_norm hn2_orth
  change φ2 (v 0) = a2 at hφ2_0
  change φ2 (v 1) = b2 at hφ2_1
  change ∀ a b c : ℝ, a + b + c = 1 →
    φ2 (a • v 0 + b • v 1 + c • v 3) = a • φ2 (v 0) + b • φ2 (v 1) + c • φ2 (v 3) at hφ2_aff
  obtain ⟨hφ0_1, hφ0_2, hφ0_3n, hφ0_isom, hφ0_aff⟩ :=
    frameMap_props (p := v 1) (q := v 2) (s := v 3) (p2 := b2) (q2 := c2) (n2 := n0')
      hv21 (noncollinear_of_affineIndependent haff (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide))
      (by simpa [dist_eq_norm] using hdist_bc) hn0'_norm hn0'_orth
  change φ0 (v 1) = b2 at hφ0_1
  change φ0 (v 2) = c2 at hφ0_2
  change ∀ a b c : ℝ, a + b + c = 1 →
    φ0 (a • v 1 + b • v 2 + c • v 3) = a • φ0 (v 1) + b • φ0 (v 2) + c • φ0 (v 3) at hφ0_aff
  obtain ⟨hφ1_2, hφ1_0, hφ1_3n, hφ1_isom, hφ1_aff⟩ :=
    frameMap_props (p := v 2) (q := v 0) (s := v 3) (p2 := c2) (q2 := a2) (n2 := n1)
      hv02 (noncollinear_of_affineIndependent haff (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide))
      (by simpa [dist_eq_norm] using hdist_ca) hn1_norm hn1_orth
  change φ1 (v 2) = c2 at hφ1_2
  change φ1 (v 0) = a2 at hφ1_0
  change ∀ a b c : ℝ, a + b + c = 1 →
    φ1 (a • v 2 + b • v 0 + c • v 3) = a • φ1 (v 2) + b • φ1 (v 0) + c • φ1 (v 3) at hφ1_aff
  let φ : Set E3 → E3 → E2 := fun G =>
    if G = F 3 then φ3 else if G = F 2 then φ2 else if G = F 0 then φ0 else φ1
  have hφ_eq3 : φ (F 3) = φ3 := if_pos rfl
  have hφ_eq2 : φ (F 2) = φ2 := by
    simp only [φ, if_neg (hF_inj.ne (by decide : (2 : Fin 4) ≠ 3)), ite_true]
  have hφ_eq0 : φ (F 0) = φ0 := by
    simp only [φ, if_neg (hF_inj.ne (by decide : (0 : Fin 4) ≠ 3)),
      if_neg (hF_inj.ne (by decide : (0 : Fin 4) ≠ 2)), ite_true]
  have hφ_eq1 : φ (F 1) = φ1 := by
    simp only [φ, if_neg (hF_inj.ne (by decide : (1 : Fin 4) ≠ 3)),
      if_neg (hF_inj.ne (by decide : (1 : Fin 4) ≠ 2)),
      if_neg (hF_inj.ne (by decide : (1 : Fin 4) ≠ 0))]
  have hsum_triple : ∀ {m i j k : Fin 4} {G : Type} [AddCommMonoid G] (g : Fin 4 → G),
      ({m}ᶜ : Finset (Fin 4)) = {i, j, k} → i ≠ j → i ≠ k → j ≠ k → g m = 0 →
      g i + g j + g k = ∑ a : Fin 4, g a := by
    intro m i j k G _ g hset hij hik hjk hgm
    have h1 : ∑ a : Fin 4, g a = ∑ a ∈ ({m}ᶜ : Finset (Fin 4)), g a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have ham : a = m := by simpa using ha
      rw [ham, hgm]
    rw [h1, hset, Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton, add_assoc]
  have hface_sub_span : ∀ {i j k m : Fin 4},
      ({m}ᶜ : Finset (Fin 4)) = {i, j, k} → i ≠ j → i ≠ k → j ≠ k →
      F m ⊆ affineSpan ℝ ({v i, v j, v k} : Set E3) := by
    intro i j k m hset hij hik hjk x hx
    have hxm : D.bary x m = 0 := hx.2 m (by simp)
    have hsum : D.bary x i + D.bary x j + D.bary x k = 1 :=
      (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a) hset hij hik hjk hxm).trans (D.bary_sum x)
    have hrepr : D.bary x i • v i + D.bary x j • v j + D.bary x k • v k = x :=
      (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a • v a) hset hij hik hjk (by rw [hxm, zero_smul])).trans (D.bary_repr x)
    have hvi : v i ∈ affineSpan ℝ ({v i, v j, v k} : Set E3) :=
      subset_affineSpan ℝ _ (Set.mem_insert _ _)
    have hvj : v j ∈ affineSpan ℝ ({v i, v j, v k} : Set E3) :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hvk : v k ∈ affineSpan ℝ ({v i, v j, v k} : Set E3) :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hdir1 : v j - v i ∈ (affineSpan ℝ ({v i, v j, v k} : Set E3)).direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hvj hvi
    have hdir2 : v k - v i ∈ (affineSpan ℝ ({v i, v j, v k} : Set E3)).direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hvk hvi
    have hx_eq : (D.bary x j • (v j - v i) + D.bary x k • (v k - v i)) +ᵥ v i = x := by
      calc (D.bary x j • (v j - v i) + D.bary x k • (v k - v i)) +ᵥ v i
          = D.bary x j • (v j - v i) + D.bary x k • (v k - v i) + (1 : ℝ) • v i := by
            rw [vadd_eq_add, one_smul]
        _ = D.bary x j • (v j - v i) + D.bary x k • (v k - v i) +
            (D.bary x i + D.bary x j + D.bary x k) • v i := by rw [hsum]
        _ = D.bary x i • v i + D.bary x j • v j + D.bary x k • v k := by
            rw [smul_sub, smul_sub, add_smul, add_smul]; abel
        _ = x := hrepr
    rw [← hx_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hdir1) (Submodule.smul_mem _ _ hdir2)) hvi
  have hedge_param : ∀ {i j : Fin 4}, i ≠ j → ∀ x ∈ E_edge i j,
      ∃ t : ℝ, x = (1 - t) • v i + t • v j := by
    intro i j hij x hx
    refine ⟨D.bary x j, ?_⟩
    have hsum : D.bary x i + D.bary x j = 1 := by
      have h1 : ∑ a ∈ ({i, j} : Finset (Fin 4)), D.bary x a = ∑ a : Fin 4, D.bary x a :=
        Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hx.2 a ha
      rw [Finset.sum_pair hij, D.bary_sum] at h1
      exact h1
    have hrepr : D.bary x i • v i + D.bary x j • v j = x := by
      have h1 : ∑ a ∈ ({i, j} : Finset (Fin 4)), D.bary x a • v a = ∑ a : Fin 4, D.bary x a • v a :=
        Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hx.2 a ha, zero_smul]
      rw [Finset.sum_pair hij, D.bary_repr] at h1
      exact h1
    have hi_eq : D.bary x i = 1 - D.bary x j := by linarith
    rw [← hi_eq, hrepr]
  -- Helper for interior points mapped by affine facet maps
  have hint_img : ∀ (m i j k : Fin 4),
      ({m}ᶜ : Finset (Fin 4)) = {i, j, k} → i ≠ j → i ≠ k → j ≠ k →
      ∀ (ψ : E3 → E2),
        (∀ a b c : ℝ, a + b + c = 1 → ψ (a • v i + b • v j + c • v k) = a • ψ (v i) + b • ψ (v j) + c • ψ (v k)) →
        ∀ y ∈ ψ '' intrinsicInterior ℝ (F m),
          ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
            y = a • ψ (v i) + b • ψ (v j) + c • ψ (v k) := by
    intro m i j k hset hij hik hjk ψ hψ_aff y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx_face : x ∈ F m := intrinsicInterior_subset hx
    have hpos := bary_pos_of_mem_intrinsicInterior_facet D m hx
    have him : i ≠ m := by
      have : i ∈ ({m}ᶜ : Finset (Fin 4)) := by rw [hset]; simp
      simpa using this
    have hjm : j ≠ m := by
      have : j ∈ ({m}ᶜ : Finset (Fin 4)) := by rw [hset]; simp
      simpa using this
    have hkm : k ≠ m := by
      have : k ∈ ({m}ᶜ : Finset (Fin 4)) := by rw [hset]; simp
      simpa using this
    have hxm : D.bary x m = 0 := hx_face.2 m (by simp)
    have hsum : D.bary x i + D.bary x j + D.bary x k = 1 :=
      (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a) hset hij hik hjk hxm).trans (D.bary_sum x)
    have hrepr : D.bary x i • v i + D.bary x j • v j + D.bary x k • v k = x :=
      (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a • v a) hset hij hik hjk (by rw [hxm, zero_smul])).trans (D.bary_repr x)
    refine ⟨D.bary x i, D.bary x j, D.bary x k, hpos i him, hpos j hjm, hpos k hkm, hsum, ?_⟩
    rw [← hψ_aff _ _ _ hsum, hrepr]
  -- Assemble the 5 unfolding properties
  refine ⟨U, φ, hU_sub, ?_, ?_, ?_, ?_⟩
  · -- 1. Dual graph is a tree (isomorphic to star K_{1,3} on Fin 4)
    let eF : Fin 4 ≃ faces P 2 :=
      Equiv.ofBijective (fun k => ⟨F k, hF_mem k⟩)
        ⟨fun i j h => hF_inj (congrArg Subtype.val h),
         fun ⟨G, hG⟩ => by obtain ⟨k, rfl⟩ := hfaces2_eq G hG; exact ⟨k, rfl⟩⟩
    let iso : SimpleGraph.Iso
        (SimpleGraph.fromRel (fun a b : Fin 4 => (a = 3 ∧ b ≠ 3) ∨ (b = 3 ∧ a ≠ 3)))
        (SimpleGraph.fromRel (fun G H : faces P 2 => (G : Set E3) ∩ H ∈ U)) := {
      toEquiv := eF
      map_rel_iff' := by
        intro a b
        rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
        have hne_iff : eF a ≠ eF b ↔ a ≠ b := eF.injective.ne_iff
        have h1 : ((eF a : Set E3) ∩ (eF b : Set E3) ∈ U) ↔ (a = 3 ∧ b ≠ 3) ∨ (b = 3 ∧ a ≠ 3) :=
          hmemU_iff a b
        have h2 : ((eF b : Set E3) ∩ (eF a : Set E3) ∈ U) ↔ (b = 3 ∧ a ≠ 3) ∨ (a = 3 ∧ b ≠ 3) :=
          hmemU_iff b a
        rw [hne_iff, h1, h2]
    }
    exact iso.isTree_iff.mp star_graph_isTree
  · -- 2. Each facet is mapped isometrically
    intro G hG x hx y hy
    obtain ⟨k, rfl⟩ := hfaces2_eq G hG
    match k with
    | 0 =>
      rw [hφ_eq0]
      exact hφ0_isom x y
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx)
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
    | 1 =>
      rw [hφ_eq1]
      exact hφ1_isom x y
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx)
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
    | 2 =>
      rw [hφ_eq2]
      exact hφ2_isom x y
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx)
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
    | 3 =>
      rw [hφ_eq3]
      exact hφ3_isom x y
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx)
        (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
  · -- 3. Gluing along uncut edges
    intro G hG H hH hGH x hx
    obtain ⟨a, rfl⟩ := hfaces2_eq G hG
    obtain ⟨b, rfl⟩ := hfaces2_eq H hH
    have hab := (hmemU_iff a b).mp hGH
    have hglue3 : ∀ k : Fin 4, k ≠ 3 → ∀ x ∈ F 3 ∩ F k, φ (F 3) x = φ (F k) x := by
      intro k hk z hz
      match k with
      | 0 =>
        rw [hφ_eq3, hφ_eq0]
        rw [hF30] at hz
        obtain ⟨t, rfl⟩ := hedge_param (by decide) z hz
        have hleft : φ3 ((1 - t) • v 1 + t • v 2) = (1 - t) • b2 + t • c2 := by
          have h := hφ3_aff 0 (1 - t) t (by ring)
          rw [zero_smul, zero_add, zero_smul, zero_add, hφ3_1] at h
          exact h
        have hright : φ0 ((1 - t) • v 1 + t • v 2) = (1 - t) • b2 + t • c2 := by
          have h := hφ0_aff (1 - t) t 0 (by ring)
          rw [zero_smul, add_zero, zero_smul, add_zero, hφ0_1, hφ0_2] at h
          exact h
        rw [hleft, hright]
      | 1 =>
        rw [hφ_eq3, hφ_eq1]
        rw [hF31] at hz
        obtain ⟨t, rfl⟩ := hedge_param (by decide) z hz
        have hleft : φ3 ((1 - t) • v 2 + t • v 0) = (1 - t) • c2 + t • a2 := by
          have h := hφ3_aff t 0 (1 - t) (by ring)
          rw [zero_smul, add_zero, zero_smul, add_zero, hφ3_0] at h
          rw [add_comm ((1 - t) • v 2) (t • v 0), h, add_comm]
        have hright : φ1 ((1 - t) • v 2 + t • v 0) = (1 - t) • c2 + t • a2 := by
          have h := hφ1_aff (1 - t) t 0 (by ring)
          rw [zero_smul, add_zero, zero_smul, add_zero, hφ1_2, hφ1_0] at h
          exact h
        rw [hleft, hright]
      | 2 =>
        rw [hφ_eq3, hφ_eq2]
        rw [hF32] at hz
        exact frameMap_eq_on_edge hv10 hb2_norm (hedge_param (by decide) z hz)
      | 3 => exact absurd rfl hk
    rcases hab with ⟨rfl, hb3⟩ | ⟨rfl, ha3⟩
    · exact hglue3 b hb3 x hx
    · exact (hglue3 a ha3 x ⟨hx.2, hx.1⟩).symm
  · -- 4. Pairwise disjointness of open unfolded facets
    let d2 := φ2 (v 3)
    let d0 := φ0 (v 3)
    let d1 := φ1 (v 3)
    have hdisj_32 : Disjoint (φ3 '' intrinsicInterior ℝ (F 3)) (φ2 '' intrinsicInterior ℝ (F 2)) := by
      rw [Set.disjoint_left]
      intro y hy3 hy2
      have h3 := hint_img 3 0 1 2 (by decide) (by decide) (by decide) (by decide) φ3 hφ3_aff y hy3
      have h2 := hint_img 2 0 1 3 (by decide) (by decide) (by decide) (by decide) φ2 hφ2_aff y hy2
      rw [hφ3_0, hφ3_1] at h3
      rw [hφ2_0, hφ2_1] at h2
      exact open_triangle_disjoint_base_flap hba_ne hdet01 hφ2_3n y y h3 h2 rfl
    have hdisj_30 : Disjoint (φ3 '' intrinsicInterior ℝ (F 3)) (φ0 '' intrinsicInterior ℝ (F 0)) := by
      rw [Set.disjoint_left]
      intro y hy3 hy0
      have h3' := hint_img 3 0 1 2 (by decide) (by decide) (by decide) (by decide) φ3 hφ3_aff y hy3
      have h3 : ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ y = a • b2 + b • c2 + c • a2 := by
        rcases h3' with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
        refine ⟨b, c, a, hb, hc, ha, by linarith, ?_⟩
        rw [hφ3_0, hφ3_1]; abel
      have h0' := hint_img 0 1 2 3 (by decide) (by decide) (by decide) (by decide) φ0 hφ0_aff y hy0
      rw [hφ0_1, hφ0_2] at h0'
      exact open_triangle_disjoint_base_flap hcb_ne hdet12 hφ0_3n y y h3 h0' rfl
    have hdisj_31 : Disjoint (φ3 '' intrinsicInterior ℝ (F 3)) (φ1 '' intrinsicInterior ℝ (F 1)) := by
      rw [Set.disjoint_left]
      intro y hy3 hy1
      have h3' := hint_img 3 0 1 2 (by decide) (by decide) (by decide) (by decide) φ3 hφ3_aff y hy3
      have h3 : ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ y = a • c2 + b • a2 + c • b2 := by
        rcases h3' with ⟨a, b, c, ha, hb, hc, habc, rfl⟩
        refine ⟨c, a, b, hc, ha, hb, by linarith, ?_⟩
        rw [hφ3_0, hφ3_1]; abel
      have h1' := hint_img 1 2 0 3 (by decide) (by decide) (by decide) (by decide) φ1 hφ1_aff y hy1
      rw [hφ1_2, hφ1_0] at h1'
      exact open_triangle_disjoint_base_flap hac_ne hdet20 hφ1_3n y y h3 h1' rfl
    -- Distances of flap vertices
    have hdist_d2_0 : dist d2 a2 = dist (v 3) (v 0) := by
      rw [← hφ2_0]; exact hφ2_isom (v 3) (v 0) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hdist_d2_1 : dist d2 b2 = dist (v 3) (v 1) := by
      rw [← hφ2_1]; exact hφ2_isom (v 3) (v 1) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hdist_d0_1 : dist d0 b2 = dist (v 3) (v 1) := by
      rw [← hφ0_1]; exact hφ0_isom (v 3) (v 1) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hdist_d0_2 : dist d0 c2 = dist (v 3) (v 2) := by
      rw [← hφ0_2]; exact hφ0_isom (v 3) (v 2) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hdist_d1_2 : dist d1 c2 = dist (v 3) (v 2) := by
      rw [← hφ1_2]; exact hφ1_isom (v 3) (v 2) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hdist_d1_0 : dist d1 a2 = dist (v 3) (v 0) := by
      rw [← hφ1_0]; exact hφ1_isom (v 3) (v 0) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hd2_a : d2 ≠ a2 := fun h => hv30 (dist_eq_zero.mp (by rw [← hdist_d2_0, h, dist_self]))
    have hd2_b : d2 ≠ b2 := fun h => hv31 (dist_eq_zero.mp (by rw [← hdist_d2_1, h, dist_self]))
    have hd0_b : d0 ≠ b2 := fun h => hv31 (dist_eq_zero.mp (by rw [← hdist_d0_1, h, dist_self]))
    have hd0_c : d0 ≠ c2 := fun h => hv32 (dist_eq_zero.mp (by rw [← hdist_d0_2, h, dist_self]))
    have hd1_c : d1 ≠ c2 := fun h => hv32 (dist_eq_zero.mp (by rw [← hdist_d1_2, h, dist_self]))
    have hd1_a : d1 ≠ a2 := fun h => hv30 (dist_eq_zero.mp (by rw [← hdist_d1_0, h, dist_self]))
    -- Three flap-vs-flap disjointness proofs (at b2, c2, a2 respectively)
    have hdisj_20 : Disjoint (φ2 '' intrinsicInterior ℝ (F 2)) (φ0 '' intrinsicInterior ℝ (F 0)) := by
      rw [Set.disjoint_left]
      intro y hy2 hy0
      have h2 := hint_img 2 0 1 3 (by decide) (by decide) (by decide) (by decide) φ2 hφ2_aff y hy2
      rw [hφ2_0, hφ2_1] at h2
      have h0' := hint_img 0 1 2 3 (by decide) (by decide) (by decide) (by decide) φ0 hφ0_aff y hy0
      have h0'' : ∃ s' t' r' : ℝ, 0 < s' ∧ 0 < t' ∧ 0 < r' ∧ s' + t' + r' = 1 ∧
          y = s' • c2 + t' • b2 + r' • d0 := by
        rcases h0' with ⟨t', s', r', ht', hs', hr', hsum, rfl⟩
        refine ⟨s', t', r', hs', ht', hr', by linarith, ?_⟩
        rw [hφ0_1, hφ0_2]; abel
      have hsign1 : det2 (a2 - b2) (c2 - b2) * det2 (a2 - b2) (d2 - b2) < 0 := by
        have h := det2_mul_sign_of_outwardNormal hba_ne hdet01 hφ2_3n
        have he1 : det2 (a2 - b2) (c2 - b2) = -det2 (b2 - a2) (c2 - a2) := by unfold det2; simp; ring
        have he2 : det2 (a2 - b2) (d2 - b2) = -det2 (b2 - a2) (d2 - a2) := by unfold det2; simp; ring
        rw [he1, he2]; linarith
      have hsign2 : det2 (c2 - b2) (a2 - b2) * det2 (c2 - b2) (d0 - b2) < 0 :=
        det2_mul_sign_of_outwardNormal hcb_ne hdet12 hφ0_3n
      have hdet_b : det2 (a2 - b2) (c2 - b2) ≠ 0 := by
        have he : det2 (a2 - b2) (c2 - b2) = -det2 (b2 - a2) (c2 - a2) := by unfold det2; simp; ring
        rw [he]; exact neg_ne_zero.mpr hdet01
      exact open_triangle_disjoint_flaps
        (linearIndependent_unit_edges_at haff 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hv10.symm hv21 hv31 hba_ne.symm hcb_ne hd2_b hd0_b
        (by rw [dist_comm a2 b2, dist_comm (v 0) (v 1)]; exact hdist_ab)
        hdist_bc
        hdist_ca
        hdist_d2_1 (by rw [dist_comm a2 d2, dist_comm (v 0) (v 3)]; exact hdist_d2_0)
        hdist_d0_1 (by rw [dist_comm c2 d0, dist_comm (v 2) (v 3)]; exact hdist_d0_2)
        hdet_b hsign1 hsign2 y y h2 h0'' rfl
    have hdisj_01 : Disjoint (φ0 '' intrinsicInterior ℝ (F 0)) (φ1 '' intrinsicInterior ℝ (F 1)) := by
      rw [Set.disjoint_left]
      intro y hy0 hy1
      have h0' := hint_img 0 1 2 3 (by decide) (by decide) (by decide) (by decide) φ0 hφ0_aff y hy0
      rw [hφ0_1, hφ0_2] at h0'
      have h1' := hint_img 1 2 0 3 (by decide) (by decide) (by decide) (by decide) φ1 hφ1_aff y hy1
      have h1'' : ∃ s' t' r' : ℝ, 0 < s' ∧ 0 < t' ∧ 0 < r' ∧ s' + t' + r' = 1 ∧
          y = s' • a2 + t' • c2 + r' • d1 := by
        rcases h1' with ⟨t', s', r', ht', hs', hr', hsum, rfl⟩
        refine ⟨s', t', r', hs', ht', hr', by linarith, ?_⟩
        rw [hφ1_2, hφ1_0]; abel
      have hsign1 : det2 (b2 - c2) (a2 - c2) * det2 (b2 - c2) (d0 - c2) < 0 := by
        have h := det2_mul_sign_of_outwardNormal hcb_ne hdet12 hφ0_3n
        have he1 : det2 (b2 - c2) (a2 - c2) = -det2 (c2 - b2) (a2 - b2) := by unfold det2; simp; ring
        have he2 : det2 (b2 - c2) (d0 - c2) = -det2 (c2 - b2) (d0 - b2) := by unfold det2; simp; ring
        rw [he1, he2]; linarith
      have hsign2 : det2 (a2 - c2) (b2 - c2) * det2 (a2 - c2) (d1 - c2) < 0 :=
        det2_mul_sign_of_outwardNormal hac_ne hdet20 hφ1_3n
      have hdet_c : det2 (b2 - c2) (a2 - c2) ≠ 0 := by
        have he : det2 (b2 - c2) (a2 - c2) = -det2 (c2 - b2) (a2 - b2) := by unfold det2; simp; ring
        rw [he]; exact neg_ne_zero.mpr hdet12
      exact open_triangle_disjoint_flaps
        (linearIndependent_unit_edges_at haff 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hv21.symm hv02 hv32 hcb_ne.symm hac_ne hd0_c hd1_c
        (by rw [dist_comm b2 c2, dist_comm (v 1) (v 2)]; exact hdist_bc)
        hdist_ca
        hdist_ab
        hdist_d0_2 (by rw [dist_comm b2 d0, dist_comm (v 1) (v 3)]; exact hdist_d0_1)
        hdist_d1_2 (by rw [dist_comm a2 d1, dist_comm (v 0) (v 3)]; exact hdist_d1_0)
        hdet_c hsign1 hsign2 y y h0' h1'' rfl
    have hdisj_12 : Disjoint (φ1 '' intrinsicInterior ℝ (F 1)) (φ2 '' intrinsicInterior ℝ (F 2)) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have h1' := hint_img 1 2 0 3 (by decide) (by decide) (by decide) (by decide) φ1 hφ1_aff y hy1
      rw [hφ1_2, hφ1_0] at h1'
      have h2' := hint_img 2 0 1 3 (by decide) (by decide) (by decide) (by decide) φ2 hφ2_aff y hy2
      have h2'' : ∃ s' t' r' : ℝ, 0 < s' ∧ 0 < t' ∧ 0 < r' ∧ s' + t' + r' = 1 ∧
          y = s' • b2 + t' • a2 + r' • d2 := by
        rcases h2' with ⟨t', s', r', ht', hs', hr', hsum, rfl⟩
        refine ⟨s', t', r', hs', ht', hr', by linarith, ?_⟩
        rw [hφ2_0, hφ2_1]; abel
      have hsign1 : det2 (c2 - a2) (b2 - a2) * det2 (c2 - a2) (d1 - a2) < 0 := by
        have h := det2_mul_sign_of_outwardNormal hac_ne hdet20 hφ1_3n
        have he1 : det2 (c2 - a2) (b2 - a2) = -det2 (a2 - c2) (b2 - c2) := by unfold det2; simp; ring
        have he2 : det2 (c2 - a2) (d1 - a2) = -det2 (a2 - c2) (d1 - c2) := by unfold det2; simp; ring
        rw [he1, he2]; linarith
      have hsign2 : det2 (b2 - a2) (c2 - a2) * det2 (b2 - a2) (d2 - a2) < 0 :=
        det2_mul_sign_of_outwardNormal hba_ne hdet01 hφ2_3n
      have hdet_a : det2 (c2 - a2) (b2 - a2) ≠ 0 := by
        have he : det2 (c2 - a2) (b2 - a2) = -det2 (a2 - c2) (b2 - c2) := by unfold det2; simp; ring
        rw [he]; exact neg_ne_zero.mpr hdet20
      exact open_triangle_disjoint_flaps
        (linearIndependent_unit_edges_at haff 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hv02.symm hv10 hv30 hac_ne.symm hba_ne hd1_a hd2_a
        (by rw [dist_comm c2 a2, dist_comm (v 2) (v 0)]; exact hdist_ca)
        hdist_ab
        hdist_bc
        hdist_d1_0 (by rw [dist_comm c2 d1, dist_comm (v 2) (v 3)]; exact hdist_d1_2)
        hdist_d2_0 (by rw [dist_comm b2 d2, dist_comm (v 1) (v 3)]; exact hdist_d2_1)
        hdet_a hsign1 hsign2 y y h1' h2'' rfl
    intro G hG H hH hGH
    obtain ⟨a, rfl⟩ := hfaces2_eq G hG
    obtain ⟨b, rfl⟩ := hfaces2_eq H hH
    have hab : a ≠ b := fun h => hGH (congrArg F h)
    match a, b with
    | 0, 0 => exact absurd rfl hab
    | 0, 1 => rw [hφ_eq0, hφ_eq1]; exact hdisj_01
    | 0, 2 => rw [hφ_eq0, hφ_eq2]; exact hdisj_20.symm
    | 0, 3 => rw [hφ_eq0, hφ_eq3]; exact hdisj_30.symm
    | 1, 0 => rw [hφ_eq1, hφ_eq0]; exact hdisj_01.symm
    | 1, 1 => exact absurd rfl hab
    | 1, 2 => rw [hφ_eq1, hφ_eq2]; exact hdisj_12
    | 1, 3 => rw [hφ_eq1, hφ_eq3]; exact hdisj_31.symm
    | 2, 0 => rw [hφ_eq2, hφ_eq0]; exact hdisj_20
    | 2, 1 => rw [hφ_eq2, hφ_eq1]; exact hdisj_12.symm
    | 2, 2 => exact absurd rfl hab
    | 2, 3 => rw [hφ_eq2, hφ_eq3]; exact hdisj_32.symm
    | 3, 0 => rw [hφ_eq3, hφ_eq0]; exact hdisj_30
    | 3, 1 => rw [hφ_eq3, hφ_eq1]; exact hdisj_31
    | 3, 2 => rw [hφ_eq3, hφ_eq2]; exact hdisj_32
    | 3, 3 => exact absurd rfl hab
