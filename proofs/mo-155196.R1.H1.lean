import OMAReductions.R_mo_155196_R1

/-!
# Proof of `mo-155196.R1.H1`

Every finite arrangement of lines in `ℝ²` can be extended to a finite arrangement
of lines all of whose bounded complementary components are open convex polygons
with at most four vertices (`interior (convexHull ℝ (Set.range v))` for `v : Fin 4 → Plane`).

We follow Bogdanov's radial construction:
1. Choose a point `A ∈ Plane` avoiding all lines of the arrangement and translate
   so that `A = 0`.
2. Add the coordinate axes, the parallel line through `0` for every original line,
   and the line through `0` and every pairwise intersection point of two non-parallel
   original lines.
3. Any bounded complementary component `C` of the extended arrangement lies in a
   single open angular wedge `W = {a • u₁ + b • u₂ | a > 0 ∧ b > 0}` between two
   consecutive radial lines through `0`. In `(a, b)`-coordinates, no original line
   has opposite-sign coefficients and no two active original lines intersect in `W`,
   so they are totally ordered across `W`. Hence `C` is cut out inside `W` by either
   one upper line (forming an open triangle) or one lower and one upper line
   (forming an open trapezoid/quadrilateral), each equal to the interior of the
   convex hull of four vertices.
-/

namespace OMA.Proof_mo_155196_R1_H1

open Set Filter Topology
open OMA.S_mo_155196

/-- Construct a point in `Plane = EuclideanSpace ℝ (Fin 2)` from two coordinates. -/
private noncomputable def pt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] private lemma pt_zero (x y : ℝ) : pt x y 0 = x := by
  simp [pt]

@[simp] private lemma pt_one (x y : ℝ) : pt x y 1 = y := by
  simp [pt]

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Line through `p` with direction vector `v ≠ 0`. -/
private noncomputable def mkLine (p v : Plane) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' p (Submodule.span ℝ ({v} : Set Plane))

private lemma isLine_mkLine {p v : Plane} (hv : v ≠ 0) : IsLine (mkLine p v) := by
  refine ⟨⟨p, AffineSubspace.self_mem_mk' p _⟩, ?_⟩
  rw [mkLine, AffineSubspace.direction_mk', finrank_span_singleton hv]

/-- Every `IsLine L` is cut out by a nonzero linear equation `a * z 0 + b * z 1 = c`. -/
private lemma isLine_eq_linear {L : AffineSubspace ℝ Plane} (hL : IsLine L) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z : Plane, z ∈ L ↔ a * z 0 + b * z 1 = c := by
  obtain ⟨⟨p, hp⟩, hdim⟩ := hL
  have hne_bot : L.direction ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hdir : L.direction = Submodule.span ℝ ({v} : Set Plane) := by
    apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hv_mem
    · rw [hdim, finrank_span_singleton hv_ne]
  have hv_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (plane_ext h.1 h.2)
  refine ⟨-v 1, v 0, (-v 1) * p 0 + v 0 * p 1, ?_, ?_⟩
  · rcases hv_coord with h0 | h1
    · exact Or.inr h0
    · exact Or.inl (neg_ne_zero.mpr h1)
  · intro z
    constructor
    · intro hz
      have hsub : z -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hz hp
      rw [hdir, Submodule.mem_span_singleton] at hsub
      obtain ⟨t, ht⟩ := hsub
      have h0 : z 0 - p 0 = t * v 0 := by
        have := congrArg (fun w : Plane => w 0) ht
        simpa [vsub_eq_sub] using this.symm
      have h1 : z 1 - p 1 = t * v 1 := by
        have := congrArg (fun w : Plane => w 1) ht
        simpa [vsub_eq_sub] using this.symm
      linear_combination -v 1 * h0 + v 0 * h1
    · intro heq
      have hmem_dir : z -ᵥ p ∈ L.direction := by
        rw [hdir, Submodule.mem_span_singleton]
        rcases hv_coord with h0 | h1
        · refine ⟨(z 0 - p 0) / v 0, plane_ext ?_ ?_⟩
          · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply]
            field_simp
          · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply]
            rw [div_mul_eq_mul_div, div_eq_iff h0]
            nlinarith
        · refine ⟨(z 1 - p 1) / v 1, plane_ext ?_ ?_⟩
          · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply]
            rw [div_mul_eq_mul_div, div_eq_iff h1]
            nlinarith
          · simp only [PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply]
            field_simp
      have := AffineSubspace.vadd_mem_of_mem_direction hmem_dir hp
      simpa using this

/-- Every `IsLine L` not containing `0` has equation `a * z 0 + b * z 1 = 1`. -/
private lemma isLine_eq_one_of_zero_notMem {L : AffineSubspace ℝ Plane} (hL : IsLine L)
    (h0 : (0 : Plane) ∉ L) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z : Plane, z ∈ L ↔ a * z 0 + b * z 1 = 1 := by
  obtain ⟨a, b, c, hab, hiff⟩ := isLine_eq_linear hL
  have hc : c ≠ 0 := by
    intro hc0
    apply h0
    rw [hiff]
    simp [hc0]
  refine ⟨a / c, b / c, ?_, ?_⟩
  · rcases hab with ha | hb
    · exact Or.inl (div_ne_zero ha hc)
    · exact Or.inr (div_ne_zero hb hc)
  · intro z
    rw [hiff]
    constructor
    · intro h
      have : (a * z 0 + b * z 1) / c = 1 := by rw [h, div_self hc]
      linarith [show a / c * z 0 + b / c * z 1 = (a * z 0 + b * z 1) / c by ring]
    · intro h
      have : (a * z 0 + b * z 1) / c = 1 := by
        linarith [show a / c * z 0 + b / c * z 1 = (a * z 0 + b * z 1) / c by ring]
      exact (div_eq_one_iff_eq hc).mp this

/-- Every `IsLine L` containing `0` has equation `a * z 0 + b * z 1 = 0`. -/
private lemma isLine_eq_zero_of_zero_mem {L : AffineSubspace ℝ Plane} (hL : IsLine L)
    (h0 : (0 : Plane) ∈ L) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z : Plane, z ∈ L ↔ a * z 0 + b * z 1 = 0 := by
  obtain ⟨a, b, c, hab, hiff⟩ := isLine_eq_linear hL
  have hc : c = 0 := by
    have := (hiff 0).mp h0
    simpa using this.symm
  exact ⟨a, b, hab, fun z => by rw [hiff, hc]⟩

/-- A finite set of lines cannot cover `Plane`. -/
private lemma exists_point_notMem_lines {lines : Set (AffineSubspace ℝ Plane)}
    (hfin : lines.Finite) (hline : ∀ L ∈ lines, IsLine L) :
    ∃ A : Plane, ∀ L ∈ lines, A ∉ L := by
  classical
  let S := hfin.toFinset
  have hS : ∀ L ∈ S, IsLine L := fun L hL => hline L (hfin.mem_toFinset.mp hL)
  -- For each L in S, pick its equation (a_L, b_L, c_L)
  let eqOf : AffineSubspace ℝ Plane → ℝ × ℝ × ℝ := fun L =>
    if h : IsLine L then
      let a := Classical.choose (isLine_eq_linear h)
      let hb := Classical.choose_spec (isLine_eq_linear h)
      let b := Classical.choose hb
      let hc := Classical.choose_spec hb
      let c := Classical.choose hc
      (a, b, c)
    else (1, 0, 0)
  have heq : ∀ L ∈ S,
      let t := eqOf L
      (t.1 ≠ 0 ∨ t.2.1 ≠ 0) ∧ ∀ z : Plane, z ∈ L ↔ t.1 * z 0 + t.2.1 * z 1 = t.2.2 := by
    intro L hL
    have h := hS L hL
    simp only [eqOf, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (isLine_eq_linear h)))
  -- Pick y0 avoiding all horizontal lines (a = 0)
  let badY : Finset ℝ := S.image (fun L => (eqOf L).2.2 / (eqOf L).2.1)
  obtain ⟨y₀, hy₀⟩ := Infinite.exists_notMem_finset badY
  -- Now for each L in S, either a_L ≠ 0 (unique x solution) or a_L = 0 (never hits y0)
  let badX : Finset ℝ := S.image (fun L => ((eqOf L).2.2 - (eqOf L).2.1 * y₀) / (eqOf L).1)
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset badX
  refine ⟨pt x₀ y₀, fun L hL hmem => ?_⟩
  have hLS : L ∈ S := hfin.mem_toFinset.mpr hL
  obtain ⟨hab, hiff⟩ := heq L hLS
  have hval := (hiff (pt x₀ y₀)).mp hmem
  simp only [pt_zero, pt_one] at hval
  by_cases ha : (eqOf L).1 = 0
  · have hb : (eqOf L).2.1 ≠ 0 := hab.resolve_left (not_not.mpr ha)
    rw [ha, zero_mul, zero_add] at hval
    have hy : y₀ = (eqOf L).2.2 / (eqOf L).2.1 := eq_div_of_mul_eq hb (by linarith)
    exact hy₀ (Finset.mem_image.mpr ⟨L, hLS, hy.symm⟩)
  · have hx : x₀ = ((eqOf L).2.2 - (eqOf L).2.1 * y₀) / (eqOf L).1 :=
      eq_div_of_mul_eq ha (by linarith)
    exact hx₀ (Finset.mem_image.mpr ⟨L, hLS, hx.symm⟩)

/-- Connected component of `Complement ext` equals the open half-space cell containing `x`. -/
private lemma connectedComponentIn_eq_cell {ext : Set (AffineSubspace ℝ Plane)}
    (hfin : ext.Finite) (hline : ∀ L ∈ ext, IsLine L)
    (φ : AffineSubspace ℝ Plane → Plane → ℝ)
    (hφ_cont : ∀ L ∈ ext, Continuous (φ L))
    (hφ_aff : ∀ L ∈ ext, ∀ p q : Plane, ∀ a b : ℝ, a + b = 1 →
      φ L (a • p + b • q) = a * φ L p + b * φ L q)
    (hφ_zero : ∀ L ∈ ext, ∀ z : Plane, z ∈ L ↔ φ L z = 0)
    {x : Plane} (hx : x ∈ OMA.S_mo_155196.Complement ext) :
    connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
      {z : Plane | ∀ L ∈ ext, 0 < φ L x * φ L z} := by
  let U : Set Plane := {z : Plane | ∀ L ∈ ext, 0 < φ L x * φ L z}
  have hx_ne : ∀ L ∈ ext, φ L x ≠ 0 := by
    intro L hL h0
    have hxL : x ∈ L := (hφ_zero L hL x).mpr h0
    exact hx (Set.mem_iUnion₂.mpr ⟨L, hL, hxL⟩)
  have hxU : x ∈ U := fun L hL => mul_self_pos.mpr (hx_ne L hL)
  have hU_sub : U ⊆ OMA.S_mo_155196.Complement ext := by
    intro z hz hmem
    obtain ⟨L, hL, hzL⟩ := Set.mem_iUnion₂.mp hmem
    have h0 : φ L z = 0 := (hφ_zero L hL z).mp hzL
    have hpos := hz L hL
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hU_conv : Convex ℝ U := by
    intro p hp q hq a b ha hb hab L hL
    rw [hφ_aff L hL p q a b hab]
    have h1 := hp L hL
    have h2 := hq L hL
    have heq : φ L x * (a * φ L p + b * φ L q) =
        a * (φ L x * φ L p) + b * (φ L x * φ L q) := by ring
    rw [heq]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hU_conn : IsConnected U := ⟨⟨x, hxU⟩, hU_conv.isPreconnected⟩
  have hsub1 : U ⊆ connectedComponentIn (OMA.S_mo_155196.Complement ext) x :=
    hU_conn.isPreconnected.subset_connectedComponentIn hxU hU_sub
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ L ∈ ext, {z : Plane | 0 < φ L x * φ L z} := by
      ext z
      simp [U]
    rw [hEq]
    exact hfin.isOpen_biInter fun L hL =>
      isOpen_lt continuous_const (continuous_const.mul (hφ_cont L hL))
  have hV_open : IsOpen (⋃ L ∈ ext, {z : Plane | φ L x * φ L z < 0}) := by
    apply isOpen_biUnion
    intro L hL
    exact isOpen_lt (continuous_const.mul (hφ_cont L hL)) continuous_const
  let V : Set Plane := ⋃ L ∈ ext, {z : Plane | φ L x * φ L z < 0}
  have hC_conn : IsPreconnected (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) :=
    isPreconnected_connectedComponentIn
  have hC_cover : connectedComponentIn (OMA.S_mo_155196.Complement ext) x ⊆ U ∪ V := by
    intro z hz
    have hz_comp : z ∈ OMA.S_mo_155196.Complement ext :=
      connectedComponentIn_subset (OMA.S_mo_155196.Complement ext) x hz
    by_cases h : z ∈ U
    · exact Or.inl h
    · right
      simp only [U, Set.mem_ofPred_eq, not_forall, not_lt] at h
      obtain ⟨L, hL, hle⟩ := h
      have hne : φ L z ≠ 0 := fun h0 =>
        hz_comp (Set.mem_iUnion₂.mpr ⟨L, hL, (hφ_zero L hL z).mpr h0⟩)
      have hne_mul : φ L x * φ L z ≠ 0 := mul_ne_zero (hx_ne L hL) hne
      exact Set.mem_iUnion₂.mpr ⟨L, hL, lt_of_le_of_ne hle hne_mul⟩
  have hC_disj : (connectedComponentIn (OMA.S_mo_155196.Complement ext) x ∩ (U ∩ V)).Nonempty → False := by
    rintro ⟨z, -, hzU, hzV⟩
    obtain ⟨L, hL, hneg⟩ := Set.mem_iUnion₂.mp hzV
    exact not_lt.mpr hneg.le (hzU L hL)
  have hC_inter_U : (connectedComponentIn (OMA.S_mo_155196.Complement ext) x ∩ U).Nonempty :=
    ⟨x, mem_connectedComponentIn hx, hxU⟩
  have hC_not_V : ¬ (connectedComponentIn (OMA.S_mo_155196.Complement ext) x ∩ V).Nonempty := by
    intro hC_inter_V
    exact hC_disj (hC_conn U V hU_open hV_open hC_cover hC_inter_U hC_inter_V)
  have hsub2 : connectedComponentIn (OMA.S_mo_155196.Complement ext) x ⊆ U := by
    intro z hz
    rcases hC_cover hz with hzU | hzV
    · exact hzU
    · exact absurd ⟨z, hz, hzV⟩ hC_not_V
  exact Set.Subset.antisymm hsub2 hsub1

/-- Open triangle in standard coordinates equals `interior (convexHull ℝ (Set.range v))`. -/
private lemma open_triangle_eq_interior_convexHull {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let v : Fin 4 → Plane := ![pt 0 0, pt 0 0, pt (1 / α) 0, pt 0 (1 / β)]
    {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧ α * q 0 + β * q 1 < 1} =
      interior (convexHull ℝ (Set.range v)) := by
  intro v
  let U : Set Plane := {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧ α * q 0 + β * q 1 < 1}
  let K : Set Plane := {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ α * q 0 + β * q 1 ≤ 1}
  have hK_conv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    simp only [K, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hrange_sub : Set.range v ⊆ K := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change pt 0 0 ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      exact ⟨le_rfl, le_rfl, by norm_num⟩
    · change pt 0 0 ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      exact ⟨le_rfl, le_rfl, by norm_num⟩
    · change pt (1 / α) 0 ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      exact ⟨by positivity, le_rfl, by rw [mul_zero, add_zero, mul_one_div_cancel hα.ne']⟩
    · change pt 0 (1 / β) ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      exact ⟨le_rfl, by positivity, by rw [mul_zero, zero_add, mul_one_div_cancel hβ.ne']⟩
  have hK_eq : convexHull ℝ (Set.range v) = K := by
    apply Set.Subset.antisymm
    · exact convexHull_min hrange_sub hK_conv
    · intro q hq
      simp only [K, Set.mem_ofPred_eq] at hq
      let w₁ := α * q 0
      let w₂ := β * q 1
      let w₀ := 1 - w₁ - w₂
      have hw₀ : 0 ≤ w₀ := by dsimp [w₀, w₁, w₂]; linarith
      have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; nlinarith
      have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; nlinarith
      have hv0 : pt 0 0 ∈ convexHull ℝ (Set.range v) :=
        subset_convexHull ℝ _ ⟨0, rfl⟩
      have hv2 : pt (1 / α) 0 ∈ convexHull ℝ (Set.range v) :=
        subset_convexHull ℝ _ ⟨2, rfl⟩
      have hv3 : pt 0 (1 / β) ∈ convexHull ℝ (Set.range v) :=
        subset_convexHull ℝ _ ⟨3, rfl⟩
      have hconv := convex_convexHull ℝ (Set.range v)
      have hsum : q = w₀ • pt 0 0 + w₁ • pt (1 / α) 0 + w₂ • pt 0 (1 / β) := by
        apply plane_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, w₁, w₂, w₀]
          field_simp [hα.ne']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, w₁, w₂, w₀]
          field_simp [hβ.ne']; ring
      rw [hsum]
      by_cases h12 : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by dsimp [w₀]; linarith
        simpa [hw1_0, hw2_0, hw0_1] using hv0
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hmid : (w₁ / (w₁ + w₂)) • pt (1 / α) 0 + (w₂ / (w₁ + w₂)) • pt 0 (1 / β) ∈
            convexHull ℝ (Set.range v) := by
          apply hconv hv2 hv3 (by positivity) (by positivity)
          rw [← add_div, div_self h12]
        have hcomb := hconv hv0 hmid hw₀ h12_pos.le (by dsimp [w₀]; ring)
        have heq : w₀ • pt 0 0 + (w₁ + w₂) •
            ((w₁ / (w₁ + w₂)) • pt (1 / α) 0 + (w₂ / (w₁ + w₂)) • pt 0 (1 / β)) =
            w₀ • pt 0 0 + w₁ • pt (1 / α) 0 + w₂ • pt 0 (1 / β) := by
          apply plane_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
            field_simp [h12]; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
            field_simp [h12]; ring
        rwa [heq] at hcomb
  rw [hK_eq]
  have hU_open : IsOpen U := by
    have h0 : Continuous (fun q : Plane => q 0) := EuclideanSpace.proj 0 |>.continuous
    have h1 : Continuous (fun q : Plane => q 1) := EuclideanSpace.proj 1 |>.continuous
    have hEq : U = {q | 0 < q 0} ∩ ({q | 0 < q 1} ∩ {q | α * q 0 + β * q 1 < 1}) := by
      ext q; simp [U]
    rw [hEq]
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h1).inter
        (isOpen_lt ((continuous_const.mul h0).add (continuous_const.mul h1)) continuous_const))
  have hU_sub : U ⊆ K := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  apply Set.Subset.antisymm
  · exact interior_maximal hU_sub hU_open
  · intro q hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    have hdist_pt : ∀ dx dy : ℝ, |dx| < ε / 2 → |dy| < ε / 2 →
        pt (q 0 + dx) (q 1 + dy) ∈ K := by
      intro dx dy hdx hdy
      apply hball
      rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsq : ∑ i : Fin 2, dist (pt (q 0 + dx) (q 1 + dy) i) (q i) ^ 2 < ε ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [pt_zero, pt_one, Real.dist_eq, add_sub_cancel_left]
        have h1 : |dx| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg dx]
        have h2 : |dy| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg dy]
        nlinarith [sq_abs dx, sq_abs dy]
      calc Real.sqrt (∑ i : Fin 2, dist (pt (q 0 + dx) (q 1 + dy) i) (q i) ^ 2)
          < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsq
        _ = ε := Real.sqrt_sq hε.le
    have h1 := hdist_pt (-(ε / 4)) 0 (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      (by simp; linarith)
    have h2 := hdist_pt 0 (-(ε / 4)) (by simp; linarith)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have h3 := hdist_pt (ε / 4) 0 (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp; linarith)
    simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one] at h1 h2 h3
    exact ⟨by linarith, by linarith, by nlinarith⟩

/-- Open trapezoid in standard coordinates equals `interior (convexHull ℝ (Set.range v))`. -/
private lemma open_trapezoid_eq_interior_convexHull {α₁ β₁ α₂ β₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ ≤ α₁) (hβ₂ : 0 < β₂) (hβ : β₂ ≤ β₁) :
    let v : Fin 4 → Plane := ![pt (1 / α₁) 0, pt (1 / α₂) 0, pt 0 (1 / β₂), pt 0 (1 / β₁)]
    {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧ 1 < α₁ * q 0 + β₁ * q 1 ∧ α₂ * q 0 + β₂ * q 1 < 1} =
      interior (convexHull ℝ (Set.range v)) := by
  intro v
  have hα₁ : 0 < α₁ := lt_of_lt_of_le hα₂ hα
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₂ hβ
  let U : Set Plane :=
    {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧ 1 < α₁ * q 0 + β₁ * q 1 ∧ α₂ * q 0 + β₂ * q 1 < 1}
  let K : Set Plane :=
    {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 1 ≤ α₁ * q 0 + β₁ * q 1 ∧ α₂ * q 0 + β₂ * q 1 ≤ 1}
  have hK_conv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    simp only [K, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hrange_sub : Set.range v ⊆ K := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change pt (1 / α₁) 0 ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      refine ⟨by positivity, le_rfl, by rw [mul_zero, add_zero, mul_one_div_cancel hα₁.ne'], ?_⟩
      rw [mul_zero, add_zero, mul_one_div, div_le_one hα₁]
      exact hα
    · change pt (1 / α₂) 0 ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      refine ⟨by positivity, le_rfl, ?_, by rw [mul_zero, add_zero, mul_one_div_cancel hα₂.ne']⟩
      rw [mul_zero, add_zero, mul_one_div, one_le_div hα₂]
      exact hα
    · change pt 0 (1 / β₂) ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      refine ⟨le_rfl, by positivity, ?_, by rw [mul_zero, zero_add, mul_one_div_cancel hβ₂.ne']⟩
      rw [mul_zero, zero_add, mul_one_div, one_le_div hβ₂]
      exact hβ
    · change pt 0 (1 / β₁) ∈ K
      simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one]
      refine ⟨le_rfl, by positivity, by rw [mul_zero, zero_add, mul_one_div_cancel hβ₁.ne'], ?_⟩
      rw [mul_zero, zero_add, mul_one_div, div_le_one hβ₁]
      exact hβ
  have hK_eq : convexHull ℝ (Set.range v) = K := by
    apply Set.Subset.antisymm
    · exact convexHull_min hrange_sub hK_conv
    · intro q hq
      simp only [K, Set.mem_ofPred_eq] at hq
      obtain ⟨hq0, hq1, hr1_ge, hr2_le⟩ := hq
      let r₁ := α₁ * q 0 + β₁ * q 1
      let r₂ := α₂ * q 0 + β₂ * q 1
      have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
      have hr2_pos : 0 < r₂ := by
        dsimp [r₂]
        by_contra hle
        push Not at hle
        have hq0_0 : q 0 = 0 := by nlinarith
        have hq1_0 : q 1 = 0 := by nlinarith
        rw [hq0_0, hq1_0] at hr1_ge
        linarith
      have hconv := convex_convexHull ℝ (Set.range v)
      have hv0 : pt (1 / α₁) 0 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨0, rfl⟩
      have hv1 : pt (1 / α₂) 0 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨1, rfl⟩
      have hv2 : pt 0 (1 / β₂) ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨2, rfl⟩
      have hv3 : pt 0 (1 / β₁) ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨3, rfl⟩
      have hqlo_mem : (1 / r₁) • q ∈ convexHull ℝ (Set.range v) := by
        have h := hconv hv0 hv3 (by positivity : 0 ≤ α₁ * q 0 / r₁)
          (by positivity : 0 ≤ β₁ * q 1 / r₁)
          (by rw [← add_div]; exact div_self hr1_pos.ne')
        have heq : (α₁ * q 0 / r₁) • pt (1 / α₁) 0 + (β₁ * q 1 / r₁) • pt 0 (1 / β₁) =
            (1 / r₁) • q := by
          apply plane_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
            field_simp [hα₁.ne', hr1_pos.ne']; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
            field_simp [hβ₁.ne', hr1_pos.ne']; ring
        rwa [heq] at h
      have hqhi_mem : (1 / r₂) • q ∈ convexHull ℝ (Set.range v) := by
        have h := hconv hv1 hv2 (by positivity : 0 ≤ α₂ * q 0 / r₂)
          (by positivity : 0 ≤ β₂ * q 1 / r₂)
          (by rw [← add_div]; exact div_self hr2_pos.ne')
        have heq : (α₂ * q 0 / r₂) • pt (1 / α₂) 0 + (β₂ * q 1 / r₂) • pt 0 (1 / β₂) =
            (1 / r₂) • q := by
          apply plane_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
            field_simp [hα₂.ne', hr2_pos.ne']; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
            field_simp [hβ₂.ne', hr2_pos.ne']; ring
        rwa [heq] at h
      by_cases hrr : r₁ = r₂
      · have hr1_eq : r₁ = 1 := by linarith
        simpa [hr1_eq] using hqlo_mem
      · have hdiff_pos : 0 < r₁ - r₂ := by
          have : r₂ ≤ r₁ := by dsimp [r₁, r₂]; linarith
          exact lt_of_le_of_ne (sub_nonneg.mpr this) (Ne.symm (sub_ne_zero.mpr hrr))
        let μ₁ := r₁ * (1 - r₂) / (r₁ - r₂)
        let μ₂ := r₂ * (r₁ - 1) / (r₁ - r₂)
        have hμ₁ : 0 ≤ μ₁ := div_nonneg (mul_nonneg hr1_pos.le (by dsimp [r₂]; linarith)) hdiff_pos.le
        have hμ₂ : 0 ≤ μ₂ := div_nonneg (mul_nonneg hr2_pos.le (by dsimp [r₁]; linarith)) hdiff_pos.le
        have hμsum : μ₁ + μ₂ = 1 := by
          dsimp [μ₁, μ₂]
          field_simp [hdiff_pos.ne']
          ring
        have hcomb := hconv hqlo_mem hqhi_mem hμ₁ hμ₂ hμsum
        have heq : μ₁ • ((1 / r₁) • q) + μ₂ • ((1 / r₂) • q) = q := by
          rw [smul_smul, smul_smul, ← add_smul]
          have hcoef : μ₁ * (1 / r₁) + μ₂ * (1 / r₂) = 1 := by
            dsimp [μ₁, μ₂]
            field_simp [hdiff_pos.ne', hr1_pos.ne', hr2_pos.ne']
            ring
          rw [hcoef, one_smul]
        rwa [heq] at hcomb
  rw [hK_eq]
  have hU_open : IsOpen U := by
    have h0 : Continuous (fun q : Plane => q 0) := EuclideanSpace.proj 0 |>.continuous
    have h1 : Continuous (fun q : Plane => q 1) := EuclideanSpace.proj 1 |>.continuous
    have hEq : U = {q | 0 < q 0} ∩ ({q | 0 < q 1} ∩
        ({q | 1 < α₁ * q 0 + β₁ * q 1} ∩ {q | α₂ * q 0 + β₂ * q 1 < 1})) := by
      ext q; simp [U]
    rw [hEq]
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt continuous_const h1).inter
        ((isOpen_lt continuous_const ((continuous_const.mul h0).add (continuous_const.mul h1))).inter
          (isOpen_lt ((continuous_const.mul h0).add (continuous_const.mul h1)) continuous_const)))
  have hU_sub : U ⊆ K := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  apply Set.Subset.antisymm
  · exact interior_maximal hU_sub hU_open
  · intro q hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    have hdist_pt : ∀ dx dy : ℝ, |dx| < ε / 2 → |dy| < ε / 2 →
        pt (q 0 + dx) (q 1 + dy) ∈ K := by
      intro dx dy hdx hdy
      apply hball
      rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsq : ∑ i : Fin 2, dist (pt (q 0 + dx) (q 1 + dy) i) (q i) ^ 2 < ε ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [pt_zero, pt_one, Real.dist_eq, add_sub_cancel_left]
        have h1 : |dx| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg dx]
        have h2 : |dy| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg dy]
        nlinarith [sq_abs dx, sq_abs dy]
      calc Real.sqrt (∑ i : Fin 2, dist (pt (q 0 + dx) (q 1 + dy) i) (q i) ^ 2)
          < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsq
        _ = ε := Real.sqrt_sq hε.le
    have h1 := hdist_pt (-(ε / 4)) 0 (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      (by simp; linarith)
    have h2 := hdist_pt 0 (-(ε / 4)) (by simp; linarith)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have h3 := hdist_pt (ε / 4) 0 (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp; linarith)
    simp only [K, Set.mem_ofPred_eq, pt_zero, pt_one] at h1 h2 h3
    exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- Given a finite family of radial lines through `0` containing both axes and missing `x`,
find two basis vectors `u₁, u₂` on radial lines framing an open wedge `{a • u₁ + b • u₂ | a > 0, b > 0}`
containing `x` and disjoint from all radial lines. -/
private lemma exists_wedge_basis (radLines : Finset (AffineSubspace ℝ Plane)) (x : Plane)
    (eqExt : AffineSubspace ℝ Plane → ℝ × ℝ × ℝ)
    (heqExt : ∀ L ∈ radLines,
      ((eqExt L).1 ≠ 0 ∨ (eqExt L).2.1 ≠ 0) ∧
      ∀ z : Plane, z ∈ L ↔ (eqExt L).1 * z 0 + (eqExt L).2.1 * z 1 = (eqExt L).2.2)
    (hrad_zero : ∀ L ∈ radLines, (0 : Plane) ∈ L)
    (xAxis yAxis : AffineSubspace ℝ Plane)
    (hxAxis_rad : xAxis ∈ radLines) (hyAxis_rad : yAxis ∈ radLines)
    (hxAxis_mem : ∀ z : Plane, z ∈ xAxis ↔ z 1 = 0)
    (hyAxis_mem : ∀ z : Plane, z ∈ yAxis ↔ z 0 = 0)
    (hx_not_rad : ∀ L ∈ radLines, x ∉ L) :
    ∃ u₁ u₂ p₀ : Plane,
      (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0) ∧
      (∃ L ∈ radLines, ∀ t : ℝ, t • u₁ ∈ L) ∧
      (∃ L ∈ radLines, ∀ t : ℝ, t • u₂ ∈ L) ∧
      (∀ L ∈ radLines, ∀ q : Plane, 0 < q 0 → 0 < q 1 → q 0 • u₁ + q 1 • u₂ ∉ L) ∧
      (0 < p₀ 0 ∧ 0 < p₀ 1 ∧ p₀ 0 • u₁ + p₀ 1 • u₂ = x) := by
  classical
  have hx1_ne : x 1 ≠ 0 := fun h => hx_not_rad xAxis hxAxis_rad ((hxAxis_mem x).mpr h)
  have hx0_ne : x 0 ≠ 0 := fun h => hx_not_rad yAxis hyAxis_rad ((hyAxis_mem x).mpr h)
  let s₀ : ℝ := if 0 < x 0 then 1 else -1
  let s₁ : ℝ := if 0 < x 1 then 1 else -1
  have hs₀_sq : s₀ * s₀ = 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs₁_sq : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₀_ne : s₀ ≠ 0 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs₁_ne : s₁ ≠ 0 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₀x : 0 < s₀ * x 0 := by
    dsimp [s₀]
    split_ifs with h
    · linarith
    · have : x 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hx0_ne
      linarith
  have hs₁x : 0 < s₁ * x 1 := by
    dsimp [s₁]
    split_ifs with h
    · linarith
    · have : x 1 < 0 := lt_of_le_of_ne (not_lt.mp h) hx1_ne
      linarith
  let slopeOf : AffineSubspace ℝ Plane → ℝ := fun L =>
    -(s₀ * (eqExt L).1) / (s₁ * (eqExt L).2.1)
  have hrad_c0 : ∀ L ∈ radLines, (eqExt L).2.2 = 0 := by
    intro L hL
    have h0 := ((heqExt L hL).2 0).mp (hrad_zero L hL)
    simpa using h0.symm
  have hrad_slope_iff : ∀ L ∈ radLines, ∀ z : Plane, 0 < s₀ * z 0 → 0 < s₁ * z 1 →
      (z ∈ L ↔ 0 < slopeOf L ∧ (s₁ * z 1) / (s₀ * z 0) = slopeOf L) := by
    intro L hL z hz0 hz1
    rw [(heqExt L hL).2 z, hrad_c0 L hL]
    have hab := (heqExt L hL).1
    have hrewrite : (eqExt L).1 * z 0 + (eqExt L).2.1 * z 1 =
        (s₀ * (eqExt L).1) * (s₀ * z 0) + (s₁ * (eqExt L).2.1) * (s₁ * z 1) := by
      linear_combination -(eqExt L).1 * z 0 * hs₀_sq - (eqExt L).2.1 * z 1 * hs₁_sq
    rw [hrewrite]
    constructor
    · intro h0
      have hb : (eqExt L).2.1 ≠ 0 := by
        intro hb0
        have ha : (eqExt L).1 ≠ 0 := hab.resolve_right (not_not.mpr hb0)
        rw [hb0, mul_zero, zero_mul, add_zero] at h0
        have h1 := mul_eq_zero.mp h0
        rcases h1 with h1 | h1
        · exact mul_ne_zero hs₀_ne ha h1
        · linarith
      have hsb : s₁ * (eqExt L).2.1 ≠ 0 := mul_ne_zero hs₁_ne hb
      have heq_m : (s₁ * z 1) / (s₀ * z 0) = slopeOf L := by
        dsimp only [slopeOf]
        rw [div_eq_div_iff hz0.ne' hsb]
        linarith
      exact ⟨heq_m ▸ div_pos hz1 hz0, heq_m⟩
    · rintro ⟨hm_pos, heq_m⟩
      have hsb : s₁ * (eqExt L).2.1 ≠ 0 := by
        intro hsb0
        simp [slopeOf, hsb0] at hm_pos
      dsimp only [slopeOf] at heq_m
      rw [div_eq_div_iff hz0.ne' hsb] at heq_m
      linarith
  let mx : ℝ := (s₁ * x 1) / (s₀ * x 0)
  let Mpos : Finset ℝ := (radLines.image slopeOf).filter (fun m => 0 < m)
  let Mlo : Finset ℝ := Mpos.filter (fun m => m < mx)
  let Mhi : Finset ℝ := Mpos.filter (fun m => mx < m)
  let u₁ : Plane := if h : Mlo.Nonempty then pt s₀ (s₁ * Mlo.max' h) else pt s₀ 0
  let u₂ : Plane := if h : Mhi.Nonempty then pt s₀ (s₁ * Mhi.min' h) else pt 0 s₁
  have hu1_0 : s₀ * u₁ 0 = 1 := by
    dsimp only [u₁]; split_ifs <;> simp [hs₀_sq]
  have hu1_1_nonneg : 0 ≤ s₁ * u₁ 1 := by
    dsimp only [u₁]
    split_ifs with h
    · simp only [pt_one]
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem Mlo h)).1).2
      have : s₁ * (s₁ * Mlo.max' h) = (s₁ * s₁) * Mlo.max' h := by ring
      rw [this, hs₁_sq, one_mul]
      exact hm.le
    · simp
  have hu2_0_nonneg : 0 ≤ s₀ * u₂ 0 := by
    dsimp only [u₂]
    split_ifs <;> simp [hs₀_sq]
  have hu2_1_pos : 0 < s₁ * u₂ 1 := by
    dsimp only [u₂]
    split_ifs with h
    · simp only [pt_one]
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem Mhi h)).1).2
      have : s₁ * (s₁ * Mhi.min' h) = (s₁ * s₁) * Mhi.min' h := by ring
      rw [this, hs₁_sq, one_mul]
      exact hm
    · simp [hs₁_sq]
  let detU : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  have hdetU_pos : 0 < s₀ * s₁ * detU := by
    have heq : s₀ * s₁ * detU = (s₀ * u₁ 0) * (s₁ * u₂ 1) - (s₁ * u₁ 1) * (s₀ * u₂ 0) := by
      dsimp only [detU]; ring
    rw [heq, hu1_0, one_mul]
    dsimp only [u₁, u₂]
    by_cases hlo : Mlo.Nonempty <;> by_cases hhi : Mhi.Nonempty
    · simp only [dif_pos hlo, dif_pos hhi, pt_zero, pt_one]
      have h1 : Mlo.max' hlo < mx := (Finset.mem_filter.mp (Finset.max'_mem Mlo hlo)).2
      have h2 : mx < Mhi.min' hhi := (Finset.mem_filter.mp (Finset.min'_mem Mhi hhi)).2
      have e1 : s₁ * (s₁ * Mhi.min' hhi) = Mhi.min' hhi := by
        calc s₁ * (s₁ * Mhi.min' hhi) = (s₁ * s₁) * Mhi.min' hhi := by ring
          _ = Mhi.min' hhi := by rw [hs₁_sq, one_mul]
      have e2 : s₁ * (s₁ * Mlo.max' hlo) = Mlo.max' hlo := by
        calc s₁ * (s₁ * Mlo.max' hlo) = (s₁ * s₁) * Mlo.max' hlo := by ring
          _ = Mlo.max' hlo := by rw [hs₁_sq, one_mul]
      rw [e1, e2, hs₀_sq, mul_one]
      linarith
    · simp [dif_pos hlo, dif_neg hhi, hs₁_sq]
    · simp only [dif_neg hlo, dif_pos hhi, pt_zero, pt_one, mul_zero, zero_mul, sub_zero]
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem Mhi hhi)).1).2
      have : s₁ * (s₁ * Mhi.min' hhi) = (s₁ * s₁) * Mhi.min' hhi := by ring
      rw [this, hs₁_sq, one_mul]
      exact hm
    · simp [dif_neg hlo, dif_neg hhi, hs₁_sq]
  have hdetU_ne : detU ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdetU_pos
    exact lt_irrefl 0 hdetU_pos
  have hu1_line_mem : ∃ L ∈ radLines, ∀ t : ℝ, t • u₁ ∈ L := by
    dsimp only [u₁]
    split_ifs with hlo
    · have hm_mem := Finset.mem_filter.mp (Finset.max'_mem Mlo hlo)
      have hm_pos := (Finset.mem_filter.mp hm_mem.1).2
      obtain ⟨L, hL, hslope⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm_mem.1).1
      refine ⟨L, hL, fun t => ?_⟩
      by_cases ht0 : t = 0
      · rw [ht0, zero_smul]; exact hrad_zero L hL
      · have h1 : pt s₀ (s₁ * Mlo.max' hlo) ∈ L := by
          rw [hrad_slope_iff L hL _ (by simp [hs₀_sq]) (by
            simp only [pt_one]
            have : s₁ * (s₁ * Mlo.max' hlo) = (s₁ * s₁) * Mlo.max' hlo := by ring
            rw [this, hs₁_sq, one_mul]; exact hm_pos)]
          refine ⟨hslope.symm ▸ hm_pos, ?_⟩
          simp only [pt_zero, pt_one, hs₀_sq, div_one]
          have : s₁ * (s₁ * Mlo.max' hlo) = (s₁ * s₁) * Mlo.max' hlo := by ring
          rw [this, hs₁_sq, one_mul, hslope]
        rw [(heqExt L hL).2, hrad_c0 L hL] at h1 ⊢
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination t * h1
    · refine ⟨xAxis, hxAxis_rad, fun t => ?_⟩
      rw [hxAxis_mem]
      simp
  have hu2_line_mem : ∃ L ∈ radLines, ∀ t : ℝ, t • u₂ ∈ L := by
    dsimp only [u₂]
    split_ifs with hhi
    · have hm_mem := Finset.mem_filter.mp (Finset.min'_mem Mhi hhi)
      have hm_pos := (Finset.mem_filter.mp hm_mem.1).2
      obtain ⟨L, hL, hslope⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm_mem.1).1
      refine ⟨L, hL, fun t => ?_⟩
      by_cases ht0 : t = 0
      · rw [ht0, zero_smul]; exact hrad_zero L hL
      · have h1 : pt s₀ (s₁ * Mhi.min' hhi) ∈ L := by
          rw [hrad_slope_iff L hL _ (by simp [hs₀_sq]) (by
            simp only [pt_one]
            have : s₁ * (s₁ * Mhi.min' hhi) = (s₁ * s₁) * Mhi.min' hhi := by ring
            rw [this, hs₁_sq, one_mul]; exact hm_pos)]
          refine ⟨hslope.symm ▸ hm_pos, ?_⟩
          simp only [pt_zero, pt_one, hs₀_sq, div_one]
          have : s₁ * (s₁ * Mhi.min' hhi) = (s₁ * s₁) * Mhi.min' hhi := by ring
          rw [this, hs₁_sq, one_mul, hslope]
        rw [(heqExt L hL).2, hrad_c0 L hL] at h1 ⊢
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination t * h1
    · refine ⟨yAxis, hyAxis_rad, fun t => ?_⟩
      rw [hyAxis_mem]
      simp
  have hrad_disj_wedge : ∀ L ∈ radLines, ∀ q : Plane, 0 < q 0 → 0 < q 1 →
      q 0 • u₁ + q 1 • u₂ ∉ L := by
    intro L hL q hq0 hq1 hmem
    have hz0 : 0 < s₀ * (q 0 • u₁ + q 1 • u₂) 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : s₀ * (q 0 * u₁ 0 + q 1 * u₂ 0) = q 0 * (s₀ * u₁ 0) + q 1 * (s₀ * u₂ 0) := by ring
      rw [this, hu1_0, mul_one]
      exact add_pos_of_pos_of_nonneg hq0 (mul_nonneg hq1.le hu2_0_nonneg)
    have hz1 : 0 < s₁ * (q 0 • u₁ + q 1 • u₂) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : s₁ * (q 0 * u₁ 1 + q 1 * u₂ 1) = q 0 * (s₁ * u₁ 1) + q 1 * (s₁ * u₂ 1) := by ring
      rw [this]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hq0.le hu1_1_nonneg) (mul_pos hq1 hu2_1_pos)
    obtain ⟨hm_pos, hslope⟩ := (hrad_slope_iff L hL _ hz0 hz1).mp hmem
    have hm_Mpos : slopeOf L ∈ Mpos :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨L, hL, rfl⟩, hm_pos⟩
    have hm_ne_mx : slopeOf L ≠ mx := by
      intro hmeq
      have hxL : x ∈ L := (hrad_slope_iff L hL x hs₀x hs₁x).mpr ⟨hm_pos, hmeq.symm⟩
      exact hx_not_rad L hL hxL
    rcases lt_or_gt_of_ne hm_ne_mx with hlt | hgt
    · have hMlo_mem : slopeOf L ∈ Mlo := Finset.mem_filter.mpr ⟨hm_Mpos, hlt⟩
      have hlo : Mlo.Nonempty := ⟨slopeOf L, hMlo_mem⟩
      have hle_max : slopeOf L ≤ Mlo.max' hlo := Finset.le_max' Mlo _ hMlo_mem
      have hu1_1_eq : s₁ * u₁ 1 = Mlo.max' hlo := by
        dsimp only [u₁]
        rw [dif_pos hlo, pt_one]
        calc s₁ * (s₁ * Mlo.max' hlo) = (s₁ * s₁) * Mlo.max' hlo := by ring
          _ = Mlo.max' hlo := by rw [hs₁_sq, one_mul]
      have hstrict : Mlo.max' hlo * (s₀ * (q 0 • u₁ + q 1 • u₂) 0) <
          s₁ * (q 0 • u₁ + q 1 • u₂) 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have e0 : s₀ * (q 0 * u₁ 0 + q 1 * u₂ 0) = q 0 * (s₀ * u₁ 0) + q 1 * (s₀ * u₂ 0) := by ring
        have e1 : s₁ * (q 0 * u₁ 1 + q 1 * u₂ 1) = q 0 * (s₁ * u₁ 1) + q 1 * (s₁ * u₂ 1) := by ring
        rw [e0, e1, hu1_0, hu1_1_eq, mul_one]
        have hd : s₀ * s₁ * detU = s₁ * u₂ 1 - Mlo.max' hlo * (s₀ * u₂ 0) := by
          dsimp only [detU]
          have : s₀ * s₁ * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) =
              (s₀ * u₁ 0) * (s₁ * u₂ 1) - (s₁ * u₁ 1) * (s₀ * u₂ 0) := by ring
          rw [this, hu1_0, hu1_1_eq, one_mul]
        have hpos : 0 < q 1 * (s₀ * s₁ * detU) := mul_pos hq1 hdetU_pos
        linarith [show q 0 * Mlo.max' hlo + q 1 * (s₁ * u₂ 1) -
            Mlo.max' hlo * (q 0 + q 1 * (s₀ * u₂ 0)) = q 1 * (s₀ * s₁ * detU) by rw [hd]; ring]
      rw [← hslope] at hle_max
      have := (div_le_iff₀ hz0).mp hle_max
      linarith
    · have hMhi_mem : slopeOf L ∈ Mhi := Finset.mem_filter.mpr ⟨hm_Mpos, hgt⟩
      have hhi : Mhi.Nonempty := ⟨slopeOf L, hMhi_mem⟩
      have hmin_le : Mhi.min' hhi ≤ slopeOf L := Finset.min'_le Mhi _ hMhi_mem
      have hu2_0_eq : s₀ * u₂ 0 = 1 := by
        dsimp only [u₂]; rw [dif_pos hhi, pt_zero, hs₀_sq]
      have hu2_1_eq : s₁ * u₂ 1 = Mhi.min' hhi := by
        dsimp only [u₂]
        rw [dif_pos hhi, pt_one]
        calc s₁ * (s₁ * Mhi.min' hhi) = (s₁ * s₁) * Mhi.min' hhi := by ring
          _ = Mhi.min' hhi := by rw [hs₁_sq, one_mul]
      have hstrict : s₁ * (q 0 • u₁ + q 1 • u₂) 1 <
          Mhi.min' hhi * (s₀ * (q 0 • u₁ + q 1 • u₂) 0) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have e0 : s₀ * (q 0 * u₁ 0 + q 1 * u₂ 0) = q 0 * (s₀ * u₁ 0) + q 1 * (s₀ * u₂ 0) := by ring
        have e1 : s₁ * (q 0 * u₁ 1 + q 1 * u₂ 1) = q 0 * (s₁ * u₁ 1) + q 1 * (s₁ * u₂ 1) := by ring
        rw [e0, e1, hu1_0, hu2_0_eq, hu2_1_eq, mul_one, mul_one]
        have hd : s₀ * s₁ * detU = Mhi.min' hhi - s₁ * u₁ 1 := by
          dsimp only [detU]
          have : s₀ * s₁ * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) =
              (s₀ * u₁ 0) * (s₁ * u₂ 1) - (s₁ * u₁ 1) * (s₀ * u₂ 0) := by ring
          rw [this, hu1_0, hu2_0_eq, hu2_1_eq, one_mul, mul_one]
        have hpos : 0 < q 0 * (s₀ * s₁ * detU) := mul_pos hq0 hdetU_pos
        linarith [show Mhi.min' hhi * (q 0 + q 1) -
            (q 0 * (s₁ * u₁ 1) + q 1 * Mhi.min' hhi) = q 0 * (s₀ * s₁ * detU) by rw [hd]; ring]
      rw [← hslope] at hmin_le
      have := (le_div_iff₀ hz0).mp hmin_le
      linarith
  let p₀ : Plane := pt ((x 0 * u₂ 1 - x 1 * u₂ 0) / detU) ((u₁ 0 * x 1 - u₁ 1 * x 0) / detU)
  have hp₀_eq : p₀ 0 • u₁ + p₀ 1 • u₂ = x := by
    apply plane_ext
    · simp only [p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdetU_ne]
      dsimp only [detU]; ring
    · simp only [p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdetU_ne]
      dsimp only [detU]; ring
  have hp₀_pos : 0 < p₀ 0 ∧ 0 < p₀ 1 := by
    have hnum0 : 0 < s₀ * s₁ * (x 0 * u₂ 1 - x 1 * u₂ 0) := by
      have heq : s₀ * s₁ * (x 0 * u₂ 1 - x 1 * u₂ 0) =
          (s₀ * x 0) * (s₁ * u₂ 1) - (s₁ * x 1) * (s₀ * u₂ 0) := by ring
      rw [heq]
      dsimp only [u₂]
      split_ifs with hhi
      · simp only [pt_zero, pt_one, hs₀_sq, mul_one]
        have hm : mx < Mhi.min' hhi := (Finset.mem_filter.mp (Finset.min'_mem Mhi hhi)).2
        have : s₁ * (s₁ * Mhi.min' hhi) = Mhi.min' hhi := by
          calc s₁ * (s₁ * Mhi.min' hhi) = (s₁ * s₁) * Mhi.min' hhi := by ring
            _ = Mhi.min' hhi := by rw [hs₁_sq, one_mul]
        rw [this]
        have := (div_lt_iff₀ hs₀x).mp hm
        linarith
      · simp only [pt_zero, pt_one, hs₁_sq, mul_one, mul_zero, sub_zero]
        exact hs₀x
    have hnum1 : 0 < s₀ * s₁ * (u₁ 0 * x 1 - u₁ 1 * x 0) := by
      have heq : s₀ * s₁ * (u₁ 0 * x 1 - u₁ 1 * x 0) =
          (s₀ * u₁ 0) * (s₁ * x 1) - (s₁ * u₁ 1) * (s₀ * x 0) := by ring
      rw [heq, hu1_0, one_mul]
      dsimp only [u₁]
      split_ifs with hlo
      · simp only [pt_one]
        have hm : Mlo.max' hlo < mx := (Finset.mem_filter.mp (Finset.max'_mem Mlo hlo)).2
        have : s₁ * (s₁ * Mlo.max' hlo) = Mlo.max' hlo := by
          calc s₁ * (s₁ * Mlo.max' hlo) = (s₁ * s₁) * Mlo.max' hlo := by ring
            _ = Mlo.max' hlo := by rw [hs₁_sq, one_mul]
        rw [this]
        have := (lt_div_iff₀ hs₀x).mp hm
        linarith
      · simp only [pt_one, mul_zero, zero_mul, sub_zero]
        exact hs₁x
    have hp0_val : p₀ 0 = (s₀ * s₁ * (x 0 * u₂ 1 - x 1 * u₂ 0)) / (s₀ * s₁ * detU) := by
      simp only [p₀, pt_zero]
      rw [mul_div_mul_left _ _ (mul_ne_zero hs₀_ne hs₁_ne)]
    have hp1_val : p₀ 1 = (s₀ * s₁ * (u₁ 0 * x 1 - u₁ 1 * x 0)) / (s₀ * s₁ * detU) := by
      simp only [p₀, pt_one]
      rw [mul_div_mul_left _ _ (mul_ne_zero hs₀_ne hs₁_ne)]
    exact ⟨hp0_val ▸ div_pos hnum0 hdetU_pos, hp1_val ▸ div_pos hnum1 hdetU_pos⟩
  exact ⟨u₁, u₂, p₀, hdetU_ne, hu1_line_mem, hu2_line_mem, hrad_disj_wedge,
    hp₀_pos.1, hp₀_pos.2, hp₀_eq⟩

/-- A bounded cell in the first quadrant cut out by non-crossing positive-orthant linear inequalities
is the interior of the convex hull of 4 points (either a triangle or a trapezoid). -/
private lemma exists_quad_of_wedge_cell {ι : Type*} [DecidableEq ι]
    (U : Set Plane) (hU_bdd : Bornology.IsBounded U)
    (S : Finset ι) (α β : ι → ℝ) (p₀ : Plane)
    (hp₀_pos : 0 < p₀ 0 ∧ 0 < p₀ 1)
    (hU_char : U = {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧
      ∀ L ∈ S, 0 < (1 - (α L * p₀ 0 + β L * p₀ 1)) * (1 - (α L * q 0 + β L * q 1))})
    (hαβ_same_sign : ∀ L ∈ S, (0 ≤ α L ∧ 0 ≤ β L) ∨ (α L ≤ 0 ∧ β L ≤ 0))
    (hp₀_ne1 : ∀ L ∈ S, 0 ≤ α L → 0 ≤ β L → α L * p₀ 0 + β L * p₀ 1 ≠ 1)
    (hno_cross : ∀ L₁ ∈ S, ∀ L₂ ∈ S, 0 ≤ α L₁ → 0 ≤ β L₁ → 0 ≤ α L₂ → 0 ≤ β L₂ →
      α L₂ * p₀ 0 + β L₂ * p₀ 1 ≤ α L₁ * p₀ 0 + β L₁ * p₀ 1 →
      ∀ q : Plane, 0 < q 0 → 0 < q 1 → α L₂ * q 0 + β L₂ * q 1 ≤ α L₁ * q 0 + β L₁ * q 1) :
    ∃ v : Fin 4 → Plane, U = interior (convexHull ℝ (Set.range v)) := by
  classical
  let ψ : ι → Plane → ℝ := fun L q => α L * q 0 + β L * q 1
  let Spos : Finset ι := S.filter (fun L => 0 ≤ α L ∧ 0 ≤ β L)
  let Slo : Finset ι := Spos.filter (fun L => 1 < ψ L p₀)
  let Shi : Finset ι := Spos.filter (fun L => ψ L p₀ < 1)
  have hU_lo_hi : U = {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧
      (∀ L ∈ Slo, 1 < ψ L q) ∧ (∀ L ∈ Shi, ψ L q < 1)} := by
    rw [hU_char]
    ext q
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hq0, hq1, hall⟩
      refine ⟨hq0, hq1, ?_, ?_⟩
      · intro L hL
        have hL' := Finset.mem_filter.mp hL
        have hpos := hall L (Finset.mem_filter.mp hL'.1).1
        have hneg : 1 - ψ L p₀ < 0 := by linarith [hL'.2]
        have : 1 - ψ L q < 0 := neg_of_mul_pos_right hpos hneg.le
        linarith
      · intro L hL
        have hL' := Finset.mem_filter.mp hL
        have hpos := hall L (Finset.mem_filter.mp hL'.1).1
        have hp : 0 < 1 - ψ L p₀ := by linarith [hL'.2]
        have : 0 < 1 - ψ L q := pos_of_mul_pos_right hpos hp.le
        linarith
    · rintro ⟨hq0, hq1, hlo, hhi⟩
      refine ⟨hq0, hq1, fun L hLS => ?_⟩
      rcases hαβ_same_sign L hLS with hnn | hnp
      · have hLp : L ∈ Spos := Finset.mem_filter.mpr ⟨hLS, hnn⟩
        rcases lt_or_gt_of_ne (hp₀_ne1 L hLS hnn.1 hnn.2) with hlt | hgt
        · have hqlt := hhi L (Finset.mem_filter.mpr ⟨hLp, hlt⟩)
          exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hqlt)
        · have hqgt := hlo L (Finset.mem_filter.mpr ⟨hLp, hgt⟩)
          exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (sub_neg.mpr hqgt)
      · have h1 : ψ L p₀ ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonpos_of_nonneg hnp.1 hp₀_pos.1.le)
            (mul_nonpos_of_nonpos_of_nonneg hnp.2 hp₀_pos.2.le)
        have h2 : ψ L q ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonpos_of_nonneg hnp.1 hq0.le)
            (mul_nonpos_of_nonpos_of_nonneg hnp.2 hq1.le)
        exact mul_pos (by linarith) (by linarith)
  have hShi_ne : Shi.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hU_bdd
    let t : ℝ := max 1 ((|R| + 1) / p₀ 0)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_mem : t • p₀ ∈ U := by
      rw [hU_lo_hi]
      refine ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (by linarith) hp₀_pos.1,
        by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (by linarith) hp₀_pos.2, ?_, ?_⟩
      · intro L hL
        have hL' := Finset.mem_filter.mp hL
        have hψ_t : ψ L (t • p₀) = t * ψ L p₀ := by simp [ψ]; ring
        rw [hψ_t]
        calc (1 : ℝ) < ψ L p₀ := hL'.2
          _ = 1 * ψ L p₀ := (one_mul _).symm
          _ ≤ t * ψ L p₀ := mul_le_mul_of_nonneg_right ht1 (by linarith [hL'.2])
      · intro L hL; rw [hempty] at hL; exact absurd hL (Finset.notMem_empty _)
    have hnorm : ‖t • p₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ht_mem
    have hcoord : t * p₀ 0 ≤ ‖t • p₀‖ := by
      have h0 : |(t • p₀) 0| ≤ ‖t • p₀‖ := PiLp.norm_apply_le (t • p₀) 0
      have hpos : 0 ≤ t * p₀ 0 := mul_nonneg (by linarith) hp₀_pos.1.le
      simpa [abs_of_nonneg hpos] using h0
    have hbig : |R| + 1 ≤ t * p₀ 0 := by
      have h1 : (|R| + 1) / p₀ 0 ≤ t := le_max_right _ _
      exact (div_le_iff₀ hp₀_pos.1).mp h1
    linarith [le_abs_self R]
  obtain ⟨Lhi, hLhi_mem, hLhi_max⟩ := Finset.exists_max_image Shi (fun L => ψ L p₀) hShi_ne
  have hLhi_pos : Lhi ∈ Spos := (Finset.mem_filter.mp hLhi_mem).1
  have hLhi_S : Lhi ∈ S := (Finset.mem_filter.mp hLhi_pos).1
  have hLhi_lt : ψ Lhi p₀ < 1 := (Finset.mem_filter.mp hLhi_mem).2
  have hα_hi_nn : 0 ≤ α Lhi := (Finset.mem_filter.mp hLhi_pos).2.1
  have hβ_hi_nn : 0 ≤ β Lhi := (Finset.mem_filter.mp hLhi_pos).2.2
  have hα_hi_pos : 0 < α Lhi := by
    refine lt_of_le_of_ne hα_hi_nn (fun h0 => ?_)
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hU_bdd
    let a : ℝ := max (p₀ 0) (|R| + 1)
    let q : Plane := pt a (p₀ 1)
    have hq_mem : q ∈ U := by
      rw [hU_lo_hi]
      refine ⟨by simp [q]; linarith [le_max_left (p₀ 0) (|R| + 1), hp₀_pos.1],
              by simp [q]; exact hp₀_pos.2, ?_, ?_⟩
      · intro L hL
        have hL' := Finset.mem_filter.mp hL
        have hαL : 0 ≤ α L := (Finset.mem_filter.mp hL'.1).2.1
        have ha_ge : p₀ 0 ≤ a := le_max_left _ _
        simp only [ψ, q, pt_zero, pt_one]
        have : ψ L p₀ = α L * p₀ 0 + β L * p₀ 1 := rfl
        have hmul : α L * p₀ 0 ≤ α L * a := mul_le_mul_of_nonneg_left ha_ge hαL
        linarith [hL'.2]
      · intro L hL
        have hL_pos := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
        have hle := hno_cross Lhi hLhi_S L hL_pos.1 hα_hi_nn hβ_hi_nn hL_pos.2.1 hL_pos.2.2
          (hLhi_max L hL) q
          (by simp [q]; linarith [le_max_left (p₀ 0) (|R| + 1), hp₀_pos.1])
          (by simp [q]; exact hp₀_pos.2)
        have hhi_eq : ψ Lhi q = ψ Lhi p₀ := by
          simp [ψ, q, ← h0]
        linarith
    have hnorm : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hq_mem
    have hcoord : a ≤ ‖q‖ := by
      have h0 : |q 0| ≤ ‖q‖ := PiLp.norm_apply_le q 0
      have ha_pos : 0 ≤ a := by linarith [le_max_left (p₀ 0) (|R| + 1), hp₀_pos.1]
      simpa [q, abs_of_nonneg ha_pos] using h0
    linarith [le_max_right (p₀ 0) (|R| + 1), le_abs_self R]
  have hβ_hi_pos : 0 < β Lhi := by
    refine lt_of_le_of_ne hβ_hi_nn (fun h0 => ?_)
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hU_bdd
    let b : ℝ := max (p₀ 1) (|R| + 1)
    let q : Plane := pt (p₀ 0) b
    have hq_mem : q ∈ U := by
      rw [hU_lo_hi]
      refine ⟨by simp [q]; exact hp₀_pos.1,
              by simp [q]; linarith [le_max_left (p₀ 1) (|R| + 1), hp₀_pos.2], ?_, ?_⟩
      · intro L hL
        have hL' := Finset.mem_filter.mp hL
        have hβL : 0 ≤ β L := (Finset.mem_filter.mp hL'.1).2.2
        have hb_ge : p₀ 1 ≤ b := le_max_left _ _
        simp only [ψ, q, pt_zero, pt_one]
        have : ψ L p₀ = α L * p₀ 0 + β L * p₀ 1 := rfl
        have hmul : β L * p₀ 1 ≤ β L * b := mul_le_mul_of_nonneg_left hb_ge hβL
        linarith [hL'.2]
      · intro L hL
        have hL_pos := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
        have hle := hno_cross Lhi hLhi_S L hL_pos.1 hα_hi_nn hβ_hi_nn hL_pos.2.1 hL_pos.2.2
          (hLhi_max L hL) q
          (by simp [q]; exact hp₀_pos.1)
          (by simp [q]; linarith [le_max_left (p₀ 1) (|R| + 1), hp₀_pos.2])
        have hhi_eq : ψ Lhi q = ψ Lhi p₀ := by
          simp [ψ, q, ← h0]
        linarith
    have hnorm : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hq_mem
    have hcoord : b ≤ ‖q‖ := by
      have h1 : |q 1| ≤ ‖q‖ := PiLp.norm_apply_le q 1
      have hb_pos : 0 ≤ b := by linarith [le_max_left (p₀ 1) (|R| + 1), hp₀_pos.2]
      simpa [q, abs_of_nonneg hb_pos] using h1
    linarith [le_max_right (p₀ 1) (|R| + 1), le_abs_self R]
  by_cases hSlo : Slo.Nonempty
  · obtain ⟨Llo, hLlo_mem, hLlo_min⟩ := Finset.exists_min_image Slo (fun L => ψ L p₀) hSlo
    have hLlo_pos : Llo ∈ Spos := (Finset.mem_filter.mp hLlo_mem).1
    have hLlo_S : Llo ∈ S := (Finset.mem_filter.mp hLlo_pos).1
    have hα_lo_nn : 0 ≤ α Llo := (Finset.mem_filter.mp hLlo_pos).2.1
    have hβ_lo_nn : 0 ≤ β Llo := (Finset.mem_filter.mp hLlo_pos).2.2
    have hLlo_gt : 1 < ψ Llo p₀ := (Finset.mem_filter.mp hLlo_mem).2
    have hα_le : α Lhi ≤ α Llo := by
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (α Lhi - α Llo) / (2 * (|β Llo - β Lhi| + 1))
      have hδ : 0 < δ := by positivity
      have hle := hno_cross Llo hLlo_S Lhi hLhi_S hα_lo_nn hβ_lo_nn hα_hi_nn hβ_hi_nn
        (by linarith) (pt 1 δ) (by simp) (by simp; exact hδ)
      simp only [pt_zero, pt_one, mul_one] at hle
      have hbound : (β Llo - β Lhi) * δ ≤ (α Lhi - α Llo) / 2 := by
        have h1 : (β Llo - β Lhi) * δ ≤ |β Llo - β Lhi| * δ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
        have h2 : |β Llo - β Lhi| * δ ≤ (|β Llo - β Lhi| + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
        have h3 : (|β Llo - β Lhi| + 1) * δ = (α Lhi - α Llo) / 2 := by
          dsimp only [δ]; field_simp
        linarith
      linarith
    have hβ_le : β Lhi ≤ β Llo := by
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (β Lhi - β Llo) / (2 * (|α Llo - α Lhi| + 1))
      have hδ : 0 < δ := by positivity
      have hle := hno_cross Llo hLlo_S Lhi hLhi_S hα_lo_nn hβ_lo_nn hα_hi_nn hβ_hi_nn
        (by linarith) (pt δ 1) (by simp; exact hδ) (by simp)
      simp only [pt_zero, pt_one, mul_one] at hle
      have hbound : (α Llo - α Lhi) * δ ≤ (β Lhi - β Llo) / 2 := by
        have h1 : (α Llo - α Lhi) * δ ≤ |α Llo - α Lhi| * δ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
        have h2 : |α Llo - α Lhi| * δ ≤ (|α Llo - α Lhi| + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
        have h3 : (|α Llo - α Lhi| + 1) * δ = (β Lhi - β Llo) / 2 := by
          dsimp only [δ]; field_simp
        linarith
      linarith
    have hU_trap : U = {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧
        1 < α Llo * q 0 + β Llo * q 1 ∧ α Lhi * q 0 + β Lhi * q 1 < 1} := by
      rw [hU_lo_hi]
      ext q
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hq0, hq1, hlo, hhi⟩
        exact ⟨hq0, hq1, hlo Llo hLlo_mem, hhi Lhi hLhi_mem⟩
      · rintro ⟨hq0, hq1, hlo, hhi⟩
        refine ⟨hq0, hq1, ?_, ?_⟩
        · intro L hL
          have hL_pos := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
          have hle := hno_cross L hL_pos.1 Llo hLlo_S hL_pos.2.1 hL_pos.2.2 hα_lo_nn hβ_lo_nn
            (hLlo_min L hL) q hq0 hq1
          exact lt_of_lt_of_le hlo hle
        · intro L hL
          have hL_pos := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
          have hle := hno_cross Lhi hLhi_S L hL_pos.1 hα_hi_nn hβ_hi_nn hL_pos.2.1 hL_pos.2.2
            (hLhi_max L hL) q hq0 hq1
          exact lt_of_le_of_lt hle hhi
    refine ⟨![pt (1 / α Llo) 0, pt (1 / α Lhi) 0, pt 0 (1 / β Lhi), pt 0 (1 / β Llo)], ?_⟩
    rw [hU_trap]
    exact open_trapezoid_eq_interior_convexHull hα_hi_pos hα_le hβ_hi_pos hβ_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hSlo
    have hU_tri : U = {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧ α Lhi * q 0 + β Lhi * q 1 < 1} := by
      rw [hU_lo_hi]
      ext q
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hq0, hq1, _, hhi⟩
        exact ⟨hq0, hq1, hhi Lhi hLhi_mem⟩
      · rintro ⟨hq0, hq1, hhi⟩
        refine ⟨hq0, hq1, fun L hL => by rw [hSlo] at hL; exact absurd hL (Finset.notMem_empty _), ?_⟩
        intro L hL
        have hL_pos := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
        have hle := hno_cross Lhi hLhi_S L hL_pos.1 hα_hi_nn hβ_hi_nn hL_pos.2.1 hL_pos.2.2
          (hLhi_max L hL) q hq0 hq1
        exact lt_of_le_of_lt hle hhi
    refine ⟨![pt 0 0, pt 0 0, pt (1 / α Lhi) 0, pt 0 (1 / β Lhi)], ?_⟩
    rw [hU_tri]
    exact open_triangle_eq_interior_convexHull hα_hi_pos hβ_hi_pos

/-- Core case of `mo-155196.R1.H1`: the origin `0` lies on no line of `lines`. -/
private lemma exists_ext_of_zero_notMem (lines : Set (AffineSubspace ℝ Plane))
    (hfin : lines.Finite) (hline : ∀ L ∈ lines, IsLine L)
    (hzero : ∀ L ∈ lines, (0 : Plane) ∉ L) :
    ∃ ext : Set (AffineSubspace ℝ Plane),
      ext.Finite ∧ lines ⊆ ext ∧ (∀ L ∈ ext, IsLine L) ∧
        ∀ x ∈ OMA.S_mo_155196.Complement ext,
          Bornology.IsBounded
              (connectedComponentIn (OMA.S_mo_155196.Complement ext) x) →
            ∃ v : Fin 4 → Plane,
              connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
                interior (convexHull ℝ (Set.range v)) := by
  classical
  let S : Finset (AffineSubspace ℝ Plane) := hfin.toFinset
  have hS_line : ∀ L ∈ S, IsLine L := fun L hL => hline L (hfin.mem_toFinset.mp hL)
  have hS_zero : ∀ L ∈ S, (0 : Plane) ∉ L := fun L hL => hzero L (hfin.mem_toFinset.mp hL)
  let coef : AffineSubspace ℝ Plane → ℝ × ℝ := fun L =>
    if h : IsLine L ∧ (0 : Plane) ∉ L then
      let ex := isLine_eq_one_of_zero_notMem h.1 h.2
      (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
    else (1, 0)
  have hcoef : ∀ L ∈ S,
      ((coef L).1 ≠ 0 ∨ (coef L).2 ≠ 0) ∧
      ∀ z : Plane, z ∈ L ↔ (coef L).1 * z 0 + (coef L).2 * z 1 = 1 := by
    intro L hL
    have h : IsLine L ∧ (0 : Plane) ∉ L := ⟨hS_line L hL, hS_zero L hL⟩
    simp only [coef, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (isLine_eq_one_of_zero_notMem h.1 h.2))
  let parLine : AffineSubspace ℝ Plane → AffineSubspace ℝ Plane := fun L =>
    mkLine 0 (pt (-(coef L).2) (coef L).1)
  have hpar_isLine : ∀ L ∈ S, IsLine (parLine L) := by
    intro L hL
    apply isLine_mkLine
    intro h0
    rcases (hcoef L hL).1 with ha | hb
    · have := congrArg (fun w : Plane => w 1) h0
      simp at this
      exact ha this
    · have := congrArg (fun w : Plane => w 0) h0
      simp at this
      exact hb this
  have hpar_mem : ∀ L ∈ S, ∀ z : Plane, z ∈ parLine L ↔ (coef L).1 * z 0 + (coef L).2 * z 1 = 0 := by
    intro L hL z
    simp only [parLine, mkLine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      have h0 : t * (-(coef L).2) = z 0 := by simpa using congrArg (fun w : Plane => w 0) ht
      have h1 : t * (coef L).1 = z 1 := by simpa using congrArg (fun w : Plane => w 1) ht
      linear_combination -(coef L).1 * h0 - (coef L).2 * h1
    · intro heq
      rcases (hcoef L hL).1 with ha | hb
      · refine ⟨z 1 / (coef L).1, plane_ext ?_ ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul, pt_zero]
          rw [div_mul_eq_mul_div, div_eq_iff ha]
          linear_combination -heq
        · simp only [PiLp.smul_apply, smul_eq_mul, pt_one]
          field_simp
      · refine ⟨-z 0 / (coef L).2, plane_ext ?_ ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul, pt_zero]
          field_simp
        · simp only [PiLp.smul_apply, smul_eq_mul, pt_one]
          rw [div_mul_eq_mul_div, div_eq_iff hb]
          linear_combination -heq
  let detPair : AffineSubspace ℝ Plane → AffineSubspace ℝ Plane → ℝ := fun L₁ L₂ =>
    (coef L₁).1 * (coef L₂).2 - (coef L₂).1 * (coef L₁).2
  let interPt : AffineSubspace ℝ Plane → AffineSubspace ℝ Plane → Plane := fun L₁ L₂ =>
    pt (((coef L₂).2 - (coef L₁).2) / detPair L₁ L₂)
       (((coef L₁).1 - (coef L₂).1) / detPair L₁ L₂)
  have hinter_mem : ∀ L₁ ∈ S, ∀ L₂ ∈ S, detPair L₁ L₂ ≠ 0 →
      interPt L₁ L₂ ∈ L₁ ∧ interPt L₁ L₂ ∈ L₂ ∧ interPt L₁ L₂ ≠ 0 := by
    intro L₁ hL₁ L₂ hL₂ hdet
    have h1 : interPt L₁ L₂ ∈ L₁ := by
      rw [(hcoef L₁ hL₁).2]
      simp only [interPt, pt_zero, pt_one]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      dsimp only [detPair]; ring
    have h2 : interPt L₁ L₂ ∈ L₂ := by
      rw [(hcoef L₂ hL₂).2]
      simp only [interPt, pt_zero, pt_one]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      dsimp only [detPair]; ring
    have hne : interPt L₁ L₂ ≠ 0 := fun h0 => hS_zero L₁ hL₁ (h0 ▸ h1)
    exact ⟨h1, h2, hne⟩
  let xAxis : AffineSubspace ℝ Plane := mkLine 0 (pt 1 0)
  let yAxis : AffineSubspace ℝ Plane := mkLine 0 (pt 0 1)
  have hxAxis_line : IsLine xAxis :=
    isLine_mkLine (by intro h; have := congrArg (fun w : Plane => w 0) h; simp at this)
  have hyAxis_line : IsLine yAxis :=
    isLine_mkLine (by intro h; have := congrArg (fun w : Plane => w 1) h; simp at this)
  have hxAxis_mem : ∀ z : Plane, z ∈ xAxis ↔ z 1 = 0 := by
    intro z
    simp only [xAxis, mkLine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      have := congrArg (fun w : Plane => w 1) ht
      simpa using this.symm
    · intro h1
      exact ⟨z 0, plane_ext (by simp) (by simp [h1])⟩
  have hyAxis_mem : ∀ z : Plane, z ∈ yAxis ↔ z 0 = 0 := by
    intro z
    simp only [yAxis, mkLine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      have := congrArg (fun w : Plane => w 0) ht
      simpa using this.symm
    · intro h0
      exact ⟨z 1, plane_ext (by simp [h0]) (by simp)⟩
  let pairs := (S ×ˢ S).filter (fun p => detPair p.1 p.2 ≠ 0)
  let radLines : Finset (AffineSubspace ℝ Plane) :=
    {xAxis, yAxis} ∪ S.image parLine ∪ pairs.image (fun p => mkLine 0 (interPt p.1 p.2))
  let extFin : Finset (AffineSubspace ℝ Plane) := S ∪ radLines
  let ext : Set (AffineSubspace ℝ Plane) := (extFin : Set (AffineSubspace ℝ Plane))
  have hrad_isLine : ∀ L ∈ radLines, IsLine L := by
    intro L hL
    simp only [radLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hL
    rcases hL with ((rfl | rfl) | ⟨L', hL', rfl⟩) | ⟨p, hp, rfl⟩
    · exact hxAxis_line
    · exact hyAxis_line
    · exact hpar_isLine L' hL'
    · have hp' := Finset.mem_filter.mp hp
      have hp12 := Finset.mem_product.mp hp'.1
      exact isLine_mkLine (hinter_mem p.1 hp12.1 p.2 hp12.2 hp'.2).2.2
  have hrad_zero : ∀ L ∈ radLines, (0 : Plane) ∈ L := by
    intro L hL
    simp only [radLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hL
    rcases hL with ((rfl | rfl) | ⟨L', _, rfl⟩) | ⟨p, _, rfl⟩
    · exact AffineSubspace.self_mem_mk' 0 _
    · exact AffineSubspace.self_mem_mk' 0 _
    · exact AffineSubspace.self_mem_mk' 0 _
    · exact AffineSubspace.self_mem_mk' 0 _
  have hext_line : ∀ L ∈ ext, IsLine L := by
    intro L hL
    simp only [ext, extFin, Finset.mem_coe, Finset.mem_union] at hL
    rcases hL with hS | hR
    · exact hS_line L hS
    · exact hrad_isLine L hR
  refine ⟨ext, extFin.finite_toSet, ?_, hext_line, ?_⟩
  · intro L hL
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hL))
  intro x hx hbdd
  let eqExt : AffineSubspace ℝ Plane → ℝ × ℝ × ℝ := fun L =>
    if h : IsLine L then
      let a := Classical.choose (isLine_eq_linear h)
      let hb := Classical.choose_spec (isLine_eq_linear h)
      let b := Classical.choose hb
      let hc := Classical.choose_spec hb
      let c := Classical.choose hc
      (a, b, c)
    else (1, 0, 0)
  have heqExt : ∀ L ∈ ext,
      ((eqExt L).1 ≠ 0 ∨ (eqExt L).2.1 ≠ 0) ∧
      ∀ z : Plane, z ∈ L ↔ (eqExt L).1 * z 0 + (eqExt L).2.1 * z 1 = (eqExt L).2.2 := by
    intro L hL
    have h := hext_line L hL
    simp only [eqExt, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (isLine_eq_linear h)))
  let φ : AffineSubspace ℝ Plane → Plane → ℝ := fun L z =>
    (eqExt L).1 * z 0 + (eqExt L).2.1 * z 1 - (eqExt L).2.2
  have hcomp_eq : connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
      {z : Plane | ∀ L ∈ ext, 0 < φ L x * φ L z} := by
    apply connectedComponentIn_eq_cell extFin.finite_toSet hext_line φ
    · intro L _
      have h0 : Continuous (fun z : Plane => z 0) := (EuclideanSpace.proj 0).continuous
      have h1 : Continuous (fun z : Plane => z 1) := (EuclideanSpace.proj 1).continuous
      exact ((continuous_const.mul h0).add (continuous_const.mul h1)).sub continuous_const
    · intro L _ p q a b hab
      simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (eqExt L).2.2 * hab
    · intro L hL z
      rw [(heqExt L hL).2 z]
      simp [φ, sub_eq_zero]
    · exact hx
  have hrad_c0 : ∀ L ∈ radLines, (eqExt L).2.2 = 0 := by
    intro L hL
    have hLext : L ∈ ext := Finset.mem_coe.mpr (Finset.mem_union_right _ hL)
    have h0 := ((heqExt L hLext).2 0).mp (hrad_zero L hL)
    simpa using h0.symm
  have hxAxis_rad : xAxis ∈ radLines :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hyAxis_rad : yAxis ∈ radLines :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hx_not_rad : ∀ L ∈ radLines, x ∉ L := fun L hL hxL =>
    hx (Set.mem_iUnion₂.mpr ⟨L, Finset.mem_coe.mpr (Finset.mem_union_right _ hL), hxL⟩)
  obtain ⟨u₁, u₂, p₀, hdetU_ne, hu1_line_mem, hu2_line_mem, hrad_disj_wedge,
      hp₀_pos0, hp₀_pos1, hp₀_sum⟩ :=
    exists_wedge_basis radLines x eqExt
      (fun L hL => heqExt L (Finset.mem_coe.mpr (Finset.mem_union_right _ hL)))
      hrad_zero xAxis yAxis hxAxis_rad hyAxis_rad hxAxis_mem hyAxis_mem hx_not_rad
  let detU : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  let Tlin : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun q => q 0 • u₁ + q 1 • u₂
      invFun := fun z => pt ((z 0 * u₂ 1 - z 1 * u₂ 0) / detU) ((u₁ 0 * z 1 - u₁ 1 * z 0) / detU)
      map_add' := fun p q => by
        apply plane_ext <;> simp <;> ring
      map_smul' := fun r q => by
        apply plane_ext <;> simp <;> ring
      left_inv := fun q => by
        apply plane_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
          rw [div_eq_iff hdetU_ne]; dsimp only [detU]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
          rw [div_eq_iff hdetU_ne]; dsimp only [detU]; ring
      right_inv := fun z => by
        apply plane_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdetU_ne]
          dsimp only [detU]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdetU_ne]
          dsimp only [detU]; ring }
  let T : Plane ≃L[ℝ] Plane := Tlin.toContinuousLinearEquiv
  have hT_apply : ∀ q : Plane, T q = q 0 • u₁ + q 1 • u₂ := fun _ => rfl
  have hp₀_eq : T p₀ = x := hp₀_sum
  let C : Set Plane := connectedComponentIn (OMA.S_mo_155196.Complement ext) x
  let U : Set Plane := T.symm '' C
  have hC_eq_TU : C = T '' U := by
    ext z
    simp [U]
  have hU_bdd : Bornology.IsBounded U :=
    T.symm.lipschitz.isBounded_image hbdd
  let α : AffineSubspace ℝ Plane → ℝ := fun L => (coef L).1 * u₁ 0 + (coef L).2 * u₁ 1
  let β : AffineSubspace ℝ Plane → ℝ := fun L => (coef L).1 * u₂ 0 + (coef L).2 * u₂ 1
  let ψ : AffineSubspace ℝ Plane → Plane → ℝ := fun L q => α L * q 0 + β L * q 1
  have hψ_iff : ∀ L ∈ S, ∀ q : Plane, T q ∈ L ↔ ψ L q = 1 := by
    intro L hL q
    rw [(hcoef L hL).2 (T q), hT_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ψ, α, β]
    constructor <;> intro h <;> linarith
  have hψ_par : ∀ L ∈ S, ∀ q : Plane, T q ∈ parLine L ↔ ψ L q = 0 := by
    intro L hL q
    rw [hpar_mem L hL (T q), hT_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ψ, α, β]
    constructor <;> intro h <;> linarith
  have hS_scale : ∀ L ∈ S, (eqExt L).2.2 ≠ 0 ∧
      ∀ w : Plane, φ L (T w) = (eqExt L).2.2 * (ψ L w - 1) := by
    intro L hL
    have hLext : L ∈ ext := Finset.mem_coe.mpr (Finset.mem_union_left _ hL)
    have hc_ne : (eqExt L).2.2 ≠ 0 := by
      intro hc0
      apply hS_zero L hL
      rw [(heqExt L hLext).2 0]
      simp [hc0]
    have hcoef_eq : (eqExt L).1 = (eqExt L).2.2 * (coef L).1 ∧
        (eqExt L).2.1 = (eqExt L).2.2 * (coef L).2 := by
      rcases (hcoef L hL).1 with ha | hb
      · have hz1 : pt (1 / (coef L).1) 0 ∈ L := by
          rw [(hcoef L hL).2]; simp; field_simp
        have ha_eq : (eqExt L).1 = (eqExt L).2.2 * (coef L).1 := by
          have h := ((heqExt L hLext).2 _).mp hz1
          simp only [pt_zero, pt_one, mul_zero, add_zero] at h
          rw [mul_one_div, div_eq_iff ha] at h
          exact h
        have hz2 : pt ((1 - (coef L).2) / (coef L).1) 1 ∈ L := by
          rw [(hcoef L hL).2]; simp; field_simp; ring
        have hb_eq : (eqExt L).2.1 = (eqExt L).2.2 * (coef L).2 := by
          have h := ((heqExt L hLext).2 _).mp hz2
          simp only [pt_zero, pt_one, mul_one] at h
          rw [ha_eq] at h
          have : (eqExt L).2.2 * (coef L).1 * ((1 - (coef L).2) / (coef L).1) =
              (eqExt L).2.2 * (1 - (coef L).2) := by field_simp
          linarith
        exact ⟨ha_eq, hb_eq⟩
      · have hz1 : pt 0 (1 / (coef L).2) ∈ L := by
          rw [(hcoef L hL).2]; simp; field_simp
        have hb_eq : (eqExt L).2.1 = (eqExt L).2.2 * (coef L).2 := by
          have h := ((heqExt L hLext).2 _).mp hz1
          simp only [pt_zero, pt_one, mul_zero, zero_add] at h
          rw [mul_one_div, div_eq_iff hb] at h
          exact h
        have hz2 : pt 1 ((1 - (coef L).1) / (coef L).2) ∈ L := by
          rw [(hcoef L hL).2]; simp; field_simp; ring
        have ha_eq : (eqExt L).1 = (eqExt L).2.2 * (coef L).1 := by
          have h := ((heqExt L hLext).2 _).mp hz2
          simp only [pt_zero, pt_one, mul_one] at h
          rw [hb_eq] at h
          have : (eqExt L).2.2 * (coef L).2 * ((1 - (coef L).1) / (coef L).2) =
              (eqExt L).2.2 * (1 - (coef L).1) := by field_simp
          linarith
        exact ⟨ha_eq, hb_eq⟩
    refine ⟨hc_ne, fun w => ?_⟩
    rw [hT_apply]
    simp only [φ, ψ, α, β, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoef_eq.1, hcoef_eq.2]
    ring
  have hU_char : U = {q : Plane | 0 < q 0 ∧ 0 < q 1 ∧
      ∀ L ∈ S, 0 < (1 - (α L * p₀ 0 + β L * p₀ 1)) * (1 - (α L * q 0 + β L * q 1))} := by
    ext q
    simp only [U, C, Set.mem_image, Set.mem_ofPred_eq]
    have hmem_iff : (∃ z ∈ connectedComponentIn (OMA.S_mo_155196.Complement ext) x, T.symm z = q) ↔
        T q ∈ connectedComponentIn (OMA.S_mo_155196.Complement ext) x := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
      · intro h
        exact ⟨T q, h, T.symm_apply_apply q⟩
    rw [hmem_iff, hcomp_eq]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hall
      have hq1_pos : 0 < q 1 := by
        obtain ⟨L₁, hL₁, hL₁_mem⟩ := hu1_line_mem
        have hL₁_ext : L₁ ∈ ext := Finset.mem_coe.mpr (Finset.mem_union_right _ hL₁)
        have hu1_L₁ : φ L₁ u₁ = 0 := by
          have := hL₁_mem 1
          rw [one_smul, (heqExt L₁ hL₁_ext).2] at this
          simp only [φ, this, sub_self]
        have hlin : ∀ w : Plane, φ L₁ (T w) = w 1 * φ L₁ u₂ := by
          intro w
          have hc0 := hrad_c0 L₁ hL₁
          rw [hT_apply]
          simp only [φ, hc0, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu1_L₁ ⊢
          linear_combination w 0 * hu1_L₁
        have hpos := hall L₁ hL₁_ext
        rw [← hp₀_eq, hlin p₀, hlin q] at hpos
        have hne : φ L₁ u₂ ≠ 0 := by
          intro h0
          rw [h0, mul_zero, mul_zero, mul_zero] at hpos
          exact lt_irrefl (0 : ℝ) hpos
        have hsq : 0 < (φ L₁ u₂) ^ 2 := sq_pos_of_ne_zero hne
        have hprod : 0 < (p₀ 1 * (φ L₁ u₂) ^ 2) * q 1 := by
          have : (p₀ 1 * (φ L₁ u₂) ^ 2) * q 1 = (p₀ 1 * φ L₁ u₂) * (q 1 * φ L₁ u₂) := by ring
          rw [this]
          exact hpos
        exact pos_of_mul_pos_right hprod (mul_pos hp₀_pos1 hsq).le
      have hq0_pos : 0 < q 0 := by
        obtain ⟨L₂, hL₂, hL₂_mem⟩ := hu2_line_mem
        have hL₂_ext : L₂ ∈ ext := Finset.mem_coe.mpr (Finset.mem_union_right _ hL₂)
        have hu2_L₂ : φ L₂ u₂ = 0 := by
          have := hL₂_mem 1
          rw [one_smul, (heqExt L₂ hL₂_ext).2] at this
          simp only [φ, this, sub_self]
        have hlin : ∀ w : Plane, φ L₂ (T w) = w 0 * φ L₂ u₁ := by
          intro w
          have hc0 := hrad_c0 L₂ hL₂
          rw [hT_apply]
          simp only [φ, hc0, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu2_L₂ ⊢
          linear_combination w 1 * hu2_L₂
        have hpos := hall L₂ hL₂_ext
        rw [← hp₀_eq, hlin p₀, hlin q] at hpos
        have hne : φ L₂ u₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero, mul_zero, mul_zero] at hpos
          exact lt_irrefl (0 : ℝ) hpos
        have hsq : 0 < (φ L₂ u₁) ^ 2 := sq_pos_of_ne_zero hne
        have hprod : 0 < (p₀ 0 * (φ L₂ u₁) ^ 2) * q 0 := by
          have : (p₀ 0 * (φ L₂ u₁) ^ 2) * q 0 = (p₀ 0 * φ L₂ u₁) * (q 0 * φ L₂ u₁) := by ring
          rw [this]
          exact hpos
        exact pos_of_mul_pos_right hprod (mul_pos hp₀_pos0 hsq).le
      refine ⟨hq0_pos, hq1_pos, fun L hL => ?_⟩
      have hLext : L ∈ ext := Finset.mem_coe.mpr (Finset.mem_union_left _ hL)
      have hpos := hall L hLext
      obtain ⟨hc_ne, hscale⟩ := hS_scale L hL
      rw [← hp₀_eq, hscale p₀, hscale q] at hpos
      have hc2 : 0 < (eqExt L).2.2 ^ 2 := sq_pos_of_ne_zero hc_ne
      have hprod : 0 < (eqExt L).2.2 ^ 2 * ((1 - ψ L p₀) * (1 - ψ L q)) := by
        have : (eqExt L).2.2 ^ 2 * ((1 - ψ L p₀) * (1 - ψ L q)) =
            (eqExt L).2.2 * (ψ L p₀ - 1) * ((eqExt L).2.2 * (ψ L q - 1)) := by ring
        rw [this]
        exact hpos
      exact pos_of_mul_pos_right hprod hc2.le
    · rintro ⟨hq0, hq1, hS_sign⟩ L hLext
      simp only [ext, extFin, Finset.mem_coe, Finset.mem_union] at hLext
      rcases hLext with hLS | hLrad
      · obtain ⟨hc_ne, hscale⟩ := hS_scale L hLS
        rw [← hp₀_eq, hscale p₀, hscale q]
        have hpos := hS_sign L hLS
        have hc2 : 0 < (eqExt L).2.2 ^ 2 := sq_pos_of_ne_zero hc_ne
        have : (eqExt L).2.2 * (ψ L p₀ - 1) * ((eqExt L).2.2 * (ψ L q - 1)) =
            (eqExt L).2.2 ^ 2 * ((1 - ψ L p₀) * (1 - ψ L q)) := by ring
        rw [this]
        exact mul_pos hc2 hpos
      · have hLext' : L ∈ ext := Finset.mem_coe.mpr (Finset.mem_union_right _ hLrad)
        have hnot_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            φ L (T ((1 - t) • p₀ + t • q)) ≠ 0 := by
          intro t ht h0
          have hw0 : 0 < ((1 - t) • p₀ + t • q) 0 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            by_cases ht0 : t = 0
            · rw [ht0]; linarith [hp₀_pos0]
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              exact add_pos_of_nonneg_of_pos
                (mul_nonneg (sub_nonneg.mpr ht.2) hp₀_pos0.le) (mul_pos ht_pos hq0)
          have hw1 : 0 < ((1 - t) • p₀ + t • q) 1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            by_cases ht0 : t = 0
            · rw [ht0]; linarith [hp₀_pos1]
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              exact add_pos_of_nonneg_of_pos
                (mul_nonneg (sub_nonneg.mpr ht.2) hp₀_pos1.le) (mul_pos ht_pos hq1)
          have hmem : T ((1 - t) • p₀ + t • q) ∈ L := by
            rw [(heqExt L hLext').2]
            simp only [φ, sub_eq_zero] at h0
            exact h0
          exact hrad_disj_wedge L hLrad _ hw0 hw1 hmem
        have hval_p0 : φ L x ≠ 0 := by
          rw [← hp₀_eq]
          simpa using hnot_zero 0 ⟨le_rfl, zero_le_one⟩
        have hval_q : φ L (T q) ≠ 0 := by
          simpa using hnot_zero 1 ⟨zero_le_one, le_rfl⟩
        by_contra hle
        push Not at hle
        have hneg : φ L x * φ L (T q) < 0 := lt_of_le_of_ne hle (mul_ne_zero hval_p0 hval_q)
        let tstar : ℝ := φ L x / (φ L x - φ L (T q))
        have hdenom_ne : φ L x - φ L (T q) ≠ 0 := by
          intro hd
          have heq : φ L x = φ L (T q) := sub_eq_zero.mp hd
          rw [heq] at hneg
          exact not_lt.mpr (mul_self_nonneg _) hneg
        have ht_mem : tstar ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [tstar]
          rcases lt_or_gt_of_ne hval_p0 with h1 | h1
          · have h2 : 0 < φ L (T q) := pos_of_mul_neg_right hneg h1.le
            have hd : φ L x - φ L (T q) < 0 := by linarith
            constructor
            · exact div_nonneg_of_nonpos h1.le hd.le
            · have hdiff : 0 ≤ 1 - φ L x / (φ L x - φ L (T q)) := by
                have heq : 1 - φ L x / (φ L x - φ L (T q)) =
                    φ L (T q) / (φ L (T q) - φ L x) := by
                  have hne1 : φ L x - φ L (T q) ≠ 0 := hd.ne
                  have hne2 : φ L (T q) - φ L x ≠ 0 := by linarith
                  field_simp
                  ring
                rw [heq]
                exact div_nonneg h2.le (by linarith)
              linarith
          · have h2 : φ L (T q) < 0 := neg_of_mul_neg_right hneg h1.le
            have hd : 0 < φ L x - φ L (T q) := by linarith
            constructor
            · exact div_nonneg h1.le hd.le
            · rw [div_le_one hd]; linarith
        have hzero_t : φ L (T ((1 - tstar) • p₀ + tstar • q)) = 0 := by
          have hc0 := hrad_c0 L hLrad
          have hlin : φ L (T ((1 - tstar) • p₀ + tstar • q)) =
              (1 - tstar) * φ L x + tstar * φ L (T q) := by
            rw [map_add, map_smul, map_smul, hp₀_eq]
            simp only [φ, hc0, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hlin]
          dsimp only [tstar]
          field_simp [hdenom_ne]
          ring
        exact hnot_zero tstar ht_mem hzero_t
  have hαβ_same_sign : ∀ L ∈ S, (0 ≤ α L ∧ 0 ≤ β L) ∨ (α L ≤ 0 ∧ β L ≤ 0) := by
    intro L hL
    by_contra h
    push Not at h
    have hpar_rad : parLine L ∈ radLines :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨L, hL, rfl⟩))
    by_cases hα : 0 < α L
    · have hβ : β L < 0 := h.1 hα.le
      have hmem : T (pt (-β L) (α L)) ∈ parLine L := by
        rw [hψ_par L hL]
        simp [ψ]; ring
      exact hrad_disj_wedge (parLine L) hpar_rad (pt (-β L) (α L)) (by simp; linarith)
        (by simp; linarith) hmem
    · have hα' : α L ≤ 0 := not_lt.mp hα
      have hβ : 0 < β L := by
        by_contra hβ'
        exact (not_lt.mpr (not_lt.mp hβ')) (h.2 hα')
      have hα_neg : α L < 0 := lt_of_le_of_ne hα' (fun h0 => by
        have := h.1 (by linarith)
        linarith)
      have hmem : T (pt (β L) (-α L)) ∈ parLine L := by
        rw [hψ_par L hL]
        simp [ψ]; ring
      exact hrad_disj_wedge (parLine L) hpar_rad (pt (β L) (-α L)) (by simp; linarith)
        (by simp; linarith) hmem
  have hSpos_nonzero : ∀ L ∈ S, 0 ≤ α L → 0 ≤ β L → 0 < α L ∨ 0 < β L := by
    intro L hL hα0 hβ0
    by_contra h
    push Not at h
    have hα_eq : α L = 0 := le_antisymm h.1 hα0
    have hβ_eq : β L = 0 := le_antisymm h.2 hβ0
    have h1 : (coef L).1 * u₁ 0 + (coef L).2 * u₁ 1 = 0 := hα_eq
    have h2 : (coef L).1 * u₂ 0 + (coef L).2 * u₂ 1 = 0 := hβ_eq
    have hc1 : (coef L).1 * detU = 0 := by dsimp [detU]; linear_combination u₂ 1 * h1 - u₁ 1 * h2
    have hc2 : (coef L).2 * detU = 0 := by dsimp [detU]; linear_combination u₁ 0 * h2 - u₂ 0 * h1
    rcases (hcoef L hL).1 with ha | hb
    · exact mul_ne_zero ha hdetU_ne hc1
    · exact mul_ne_zero hb hdetU_ne hc2
  have hp₀_ne1 : ∀ L ∈ S, 0 ≤ α L → 0 ≤ β L → α L * p₀ 0 + β L * p₀ 1 ≠ 1 := by
    intro L hLS _ _ h1
    have hxL : x ∈ L := hp₀_eq ▸ (hψ_iff L hLS p₀).mpr h1
    exact hx (Set.mem_iUnion₂.mpr ⟨L, Finset.mem_coe.mpr (Finset.mem_union_left _ hLS), hxL⟩)
  have hno_inter_wedge : ∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ →
      ∀ w : Plane, 0 < w 0 → 0 < w 1 → T w ∈ L₁ → T w ∈ L₂ → False := by
    intro L₁ h1S L₂ h2S hEq w hw0 hw1 hwL₁ hwL₂
    by_cases hdet : detPair L₁ L₂ = 0
    · apply hEq
      ext z
      rw [(hcoef L₁ h1S).2 z, (hcoef L₂ h2S).2 z]
      have h1w := ((hcoef L₁ h1S).2 (T w)).mp hwL₁
      have h2w := ((hcoef L₂ h2S).2 (T w)).mp hwL₂
      dsimp only [detPair] at hdet
      have hc_eq : (coef L₁).1 = (coef L₂).1 ∧ (coef L₁).2 = (coef L₂).2 := by
        rcases (hcoef L₁ h1S).1 with ha | hb
        · have hratio : (coef L₂).2 = ((coef L₂).1 / (coef L₁).1) * (coef L₁).2 := by
            field_simp; linarith
          rw [hratio] at h2w
          have hfac : ((coef L₂).1 / (coef L₁).1) * ((coef L₁).1 * T w 0 + (coef L₁).2 * T w 1) = 1 := by
            have : ((coef L₂).1 / (coef L₁).1) * ((coef L₁).1 * T w 0 + (coef L₁).2 * T w 1) =
                (coef L₂).1 * T w 0 + (coef L₂).1 / (coef L₁).1 * (coef L₁).2 * T w 1 := by
              field_simp
            linarith
          rw [h1w, mul_one] at hfac
          have ha_eq : (coef L₁).1 = (coef L₂).1 := ((div_eq_one_iff_eq ha).mp hfac).symm
          rw [← ha_eq, div_self ha, one_mul] at hratio
          exact ⟨ha_eq, hratio.symm⟩
        · have hratio : (coef L₂).1 = ((coef L₂).2 / (coef L₁).2) * (coef L₁).1 := by
            field_simp; linarith
          rw [hratio] at h2w
          have hfac : ((coef L₂).2 / (coef L₁).2) * ((coef L₁).1 * T w 0 + (coef L₁).2 * T w 1) = 1 := by
            have : ((coef L₂).2 / (coef L₁).2) * ((coef L₁).1 * T w 0 + (coef L₁).2 * T w 1) =
                (coef L₂).2 / (coef L₁).2 * (coef L₁).1 * T w 0 + (coef L₂).2 * T w 1 := by
              field_simp
            linarith
          rw [h1w, mul_one] at hfac
          have hb_eq : (coef L₁).2 = (coef L₂).2 := ((div_eq_one_iff_eq hb).mp hfac).symm
          rw [← hb_eq, div_self hb, one_mul] at hratio
          exact ⟨hratio.symm, hb_eq⟩
      rw [hc_eq.1, hc_eq.2]
    · have hp_mem : (L₁, L₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1S, h2S⟩, hdet⟩
      have hrad : mkLine 0 (interPt L₁ L₂) ∈ radLines :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(L₁, L₂), hp_mem, rfl⟩)
      have hTw_eq : T w = interPt L₁ L₂ := by
        have h1w := ((hcoef L₁ h1S).2 (T w)).mp hwL₁
        have h2w := ((hcoef L₂ h2S).2 (T w)).mp hwL₂
        apply plane_ext
        · simp only [interPt, pt_zero]
          rw [eq_div_iff hdet]
          dsimp only [detPair]
          linear_combination (coef L₂).2 * h1w - (coef L₁).2 * h2w
        · simp only [interPt, pt_one]
          rw [eq_div_iff hdet]
          dsimp only [detPair]
          linear_combination (coef L₁).1 * h2w - (coef L₂).1 * h1w
      have hmem_rad : T w ∈ mkLine 0 (interPt L₁ L₂) := by
        rw [hTw_eq]
        simp only [mkLine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
          Submodule.mem_span_singleton]
        exact ⟨1, one_smul _ _⟩
      exact hrad_disj_wedge _ hrad w hw0 hw1 hmem_rad
  have hno_cross : ∀ L₁ ∈ S, ∀ L₂ ∈ S, 0 ≤ α L₁ → 0 ≤ β L₁ → 0 ≤ α L₂ → 0 ≤ β L₂ →
      α L₂ * p₀ 0 + β L₂ * p₀ 1 ≤ α L₁ * p₀ 0 + β L₁ * p₀ 1 →
      ∀ q : Plane, 0 < q 0 → 0 < q 1 → α L₂ * q 0 + β L₂ * q 1 ≤ α L₁ * q 0 + β L₁ * q 1 := by
    intro L₁ h1S L₂ h2S hα₁ hβ₁ _ _ hle q hq0 hq1
    by_cases hEq : L₁ = L₂
    · rw [hEq]
    have hstrict_p0 : ψ L₂ p₀ < ψ L₁ p₀ := by
      refine lt_of_le_of_ne hle (fun heq => ?_)
      have hψ1_pos : 0 < ψ L₁ p₀ := by
        dsimp only [ψ]
        rcases hSpos_nonzero L₁ h1S hα₁ hβ₁ with hα | hβ
        · exact add_pos_of_pos_of_nonneg (mul_pos hα hp₀_pos0) (mul_nonneg hβ₁ hp₀_pos1.le)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hα₁ hp₀_pos0.le) (mul_pos hβ hp₀_pos1)
      let w : Plane := (1 / ψ L₁ p₀) • p₀
      have hw0 : 0 < w 0 := by simp [w]; exact mul_pos (by positivity) hp₀_pos0
      have hw1 : 0 < w 1 := by simp [w]; exact mul_pos (by positivity) hp₀_pos1
      have hwL₁ : T w ∈ L₁ := by
        rw [hψ_iff L₁ h1S]
        simp only [ψ, w, PiLp.smul_apply, smul_eq_mul]
        have : α L₁ * (1 / ψ L₁ p₀ * p₀ 0) + β L₁ * (1 / ψ L₁ p₀ * p₀ 1) =
            (1 / ψ L₁ p₀) * ψ L₁ p₀ := by dsimp [ψ]; ring
        rw [this, one_div_mul_cancel hψ1_pos.ne']
      have hwL₂ : T w ∈ L₂ := by
        rw [hψ_iff L₂ h2S]
        simp only [ψ, w, PiLp.smul_apply, smul_eq_mul]
        have : α L₂ * (1 / ψ L₁ p₀ * p₀ 0) + β L₂ * (1 / ψ L₁ p₀ * p₀ 1) =
            (1 / ψ L₁ p₀) * ψ L₂ p₀ := by dsimp [ψ]; ring
        rw [this, heq, one_div_mul_cancel hψ1_pos.ne']
      exact hno_inter_wedge L₁ h1S L₂ h2S hEq w hw0 hw1 hwL₁ hwL₂
    by_contra hlt
    push Not at hlt
    let g₁ := ψ L₁ p₀ - ψ L₂ p₀
    let g₂ := ψ L₂ q - ψ L₁ q
    have hg₁ : 0 < g₁ := sub_pos.mpr hstrict_p0
    have hg₂ : 0 < g₂ := sub_pos.mpr hlt
    let w : Plane := g₂ • p₀ + g₁ • q
    have hw0 : 0 < w 0 := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_pos (mul_pos hg₂ hp₀_pos0) (mul_pos hg₁ hq0)
    have hw1 : 0 < w 1 := by
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_pos (mul_pos hg₂ hp₀_pos1) (mul_pos hg₁ hq1)
    have hψ_eq : ψ L₁ w = ψ L₂ w := by
      simp only [ψ, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g₁, g₂]
      ring
    have hψ1_pos : 0 < ψ L₁ w := by
      dsimp only [ψ]
      rcases hSpos_nonzero L₁ h1S hα₁ hβ₁ with hα | hβ
      · exact add_pos_of_pos_of_nonneg (mul_pos hα hw0) (mul_nonneg hβ₁ hw1.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hα₁ hw0.le) (mul_pos hβ hw1)
    let w' : Plane := (1 / ψ L₁ w) • w
    have hw'0 : 0 < w' 0 := by simp [w']; exact mul_pos (by positivity) hw0
    have hw'1 : 0 < w' 1 := by simp [w']; exact mul_pos (by positivity) hw1
    have hw'L₁ : T w' ∈ L₁ := by
      rw [hψ_iff L₁ h1S]
      simp only [ψ, w', PiLp.smul_apply, smul_eq_mul]
      have : α L₁ * (1 / ψ L₁ w * w 0) + β L₁ * (1 / ψ L₁ w * w 1) =
          (1 / ψ L₁ w) * ψ L₁ w := by dsimp [ψ]; ring
      rw [this, one_div_mul_cancel hψ1_pos.ne']
    have hw'L₂ : T w' ∈ L₂ := by
      rw [hψ_iff L₂ h2S]
      simp only [ψ, w', PiLp.smul_apply, smul_eq_mul]
      have : α L₂ * (1 / ψ L₁ w * w 0) + β L₂ * (1 / ψ L₁ w * w 1) =
          (1 / ψ L₁ w) * ψ L₂ w := by dsimp [ψ]; ring
      rw [this, ← hψ_eq, one_div_mul_cancel hψ1_pos.ne']
    exact hno_inter_wedge L₁ h1S L₂ h2S hEq w' hw'0 hw'1 hw'L₁ hw'L₂
  obtain ⟨v0, hU_int⟩ :=
    exists_quad_of_wedge_cell U hU_bdd S α β p₀ ⟨hp₀_pos0, hp₀_pos1⟩
      hU_char hαβ_same_sign hp₀_ne1 hno_cross
  refine ⟨fun i => T (v0 i), ?_⟩
  change C = interior (convexHull ℝ (Set.range (fun i => T (v0 i))))
  calc C = T '' U := hC_eq_TU
    _ = T '' interior (convexHull ℝ (Set.range v0)) := by rw [hU_int]
    _ = T.toHomeomorph '' interior (convexHull ℝ (Set.range v0)) := rfl
    _ = interior (T.toHomeomorph '' convexHull ℝ (Set.range v0)) := T.toHomeomorph.image_interior _
    _ = interior ((T : Plane →ₗ[ℝ] Plane) '' convexHull ℝ (Set.range v0)) := rfl
    _ = interior (convexHull ℝ ((T : Plane →ₗ[ℝ] Plane) '' Set.range v0)) := by
          rw [← LinearMap.image_convexHull]
    _ = interior (convexHull ℝ (Set.range (fun i => T (v0 i)))) := by
          rw [← Set.range_comp]; rfl

end OMA.Proof_mo_155196_R1_H1

open Set OMA.S_mo_155196 OMA.Proof_mo_155196_R1_H1

theorem OMA.solution : OMA.R_mo_155196_R1.H1 := by
  intro lines hfin hline
  obtain ⟨A, hA⟩ := exists_point_notMem_lines hfin hline
  let τ : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.constVAdd ℝ Plane (-A)
  let hτ : Plane ≃ₜ Plane := Homeomorph.addLeft (-A)
  have hτ_eq : ∀ z : Plane, τ z = hτ z := fun z => by
    simp [τ, hτ, vadd_eq_add]
  let lines' : Set (AffineSubspace ℝ Plane) := (AffineSubspace.map τ.toAffineMap) '' lines
  have hfin' : lines'.Finite := hfin.image _
  have hline' : ∀ L' ∈ lines', IsLine L' := by
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨hne, hdim⟩ := hline L hL
    refine ⟨hne.image _, ?_⟩
    rw [AffineSubspace.map_direction]
    have hlin : τ.toAffineMap.linear = LinearMap.id := by
      ext z; simp [τ]
    rw [hlin, Submodule.map_id]
    exact hdim
  have hzero' : ∀ L' ∈ lines', (0 : Plane) ∉ L' := by
    rintro _ ⟨L, hL, rfl⟩ ⟨z, hzL, hz0⟩
    have hzA : z = A := by
      have : -A + z = 0 := by simpa [τ, vadd_eq_add] using hz0
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact this)
    exact hA L hL (hzA ▸ hzL)
  obtain ⟨ext', hext'_fin, hsub', hext'_line, hquad'⟩ :=
    exists_ext_of_zero_notMem lines' hfin' hline' hzero'
  let ext : Set (AffineSubspace ℝ Plane) := (AffineSubspace.map τ.symm.toAffineMap) '' ext'
  have hfin_ext : ext.Finite := hext'_fin.image _
  have hsub_ext : lines ⊆ ext := by
    intro L hL
    refine ⟨AffineSubspace.map τ.toAffineMap L, hsub' ⟨L, hL, rfl⟩, ?_⟩
    rw [AffineSubspace.map_map]
    ext z
    simp [AffineSubspace.mem_map]
  have hline_ext : ∀ L ∈ ext, IsLine L := by
    rintro _ ⟨L', hL', rfl⟩
    obtain ⟨hne, hdim⟩ := hext'_line L' hL'
    refine ⟨hne.image _, ?_⟩
    rw [AffineSubspace.map_direction]
    have hlin : τ.symm.toAffineMap.linear = LinearMap.id := by
      ext z; simp [τ]
    rw [hlin, Submodule.map_id]
    exact hdim
  refine ⟨ext, hfin_ext, hsub_ext, hline_ext, ?_⟩
  intro x hx hbdd
  have hcomp_img : hτ '' OMA.S_mo_155196.Complement ext = OMA.S_mo_155196.Complement ext' := by
    ext y
    simp only [Set.mem_image, OMA.S_mo_155196.Complement, Set.mem_compl_iff, Set.mem_iUnion, ext]
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨L', hL', hmem⟩
      apply hz
      refine ⟨AffineSubspace.map τ.symm.toAffineMap L', ⟨L', hL', rfl⟩, ?_⟩
      exact ⟨hτ z, hmem, by rw [← hτ_eq]; exact τ.symm_apply_apply z⟩
    · intro hy
      refine ⟨hτ.symm y, ?_, hτ.apply_symm_apply y⟩
      rintro ⟨_, ⟨L', hL', rfl⟩, ⟨w, hw, hw_eq⟩⟩
      apply hy
      have hwy : w = y := by
        have h1 : τ (τ.symm w) = τ (hτ.symm y) := congrArg τ hw_eq
        rw [τ.apply_symm_apply, hτ_eq, hτ.apply_symm_apply] at h1
        exact h1
      exact ⟨L', hL', hwy ▸ hw⟩
  have hx' : hτ x ∈ OMA.S_mo_155196.Complement ext' := hcomp_img ▸ ⟨x, hx, rfl⟩
  have hcc_img : hτ '' connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
      connectedComponentIn (OMA.S_mo_155196.Complement ext') (hτ x) := by
    rw [← hcomp_img]
    exact hτ.image_connectedComponentIn hx
  have hbdd' : Bornology.IsBounded (connectedComponentIn (OMA.S_mo_155196.Complement ext') (hτ x)) := by
    rw [← hcc_img]
    exact (Isometry.lipschitz (isometry_add_left (-A))).isBounded_image hbdd
  obtain ⟨v', hv'⟩ := hquad' (hτ x) hx' hbdd'
  refine ⟨fun i => hτ.symm (v' i), ?_⟩
  have h1 : connectedComponentIn (OMA.S_mo_155196.Complement ext) x =
      hτ.symm '' connectedComponentIn (OMA.S_mo_155196.Complement ext') (hτ x) := by
    rw [← hcc_img, Set.image_image]
    simp
  rw [h1, hv', hτ.symm.image_interior]
  congr 1
  have hsymm_aff : ∀ z : Plane, hτ.symm z = τ.symm z := fun z => by
    apply hτ.injective
    rw [hτ.apply_symm_apply, ← hτ_eq, τ.apply_symm_apply]
  have hsymm_eq : (hτ.symm : Plane → Plane) = (τ.symm.toAffineMap : Plane → Plane) :=
    funext hsymm_aff
  rw [hsymm_eq, AffineMap.image_convexHull, ← Set.range_comp]
  rfl
