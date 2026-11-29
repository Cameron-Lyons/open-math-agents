import OMAReductions.R_Erdos101_erdos_101_R14_H2_R1

namespace OMA.P_Erdos101_erdos_101_R14_H2_R1_H1

open EuclideanGeometry
open scoped Classical BigOperators Finset

private lemma mem_line_iff_exists_lineMap (p q r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ ∃ s : ℝ, AffineMap.lineMap p q s = r := by
  constructor
  · intro hr
    let L0 : AffineSubspace ℝ ℝ² :=
      { carrier := Set.range (AffineMap.lineMap p q)
        smul_vsub_vadd_mem' := by
          rintro c _ _ _ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨s3, rfl⟩
          refine ⟨c * (s1 - s2) + s3, ?_⟩
          ext i; simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring }
    have hle : line[ℝ, p, q] ≤ L0 := affineSpan_le.mpr (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩)
    exact hle hr
  · rintro ⟨s, rfl⟩
    exact AffineMap.lineMap_mem s (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)

private lemma line_eq_of_mem_of_ne {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_le.mpr (by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  obtain ⟨sp, hsp⟩ := (mem_line_iff_exists_lineMap a b p).mp hp
  obtain ⟨sq, hsq⟩ := (mem_line_iff_exists_lineMap a b q).mp hq
  have hsne : sq - sp ≠ 0 := fun h => hpq (by
    have h' : sp = sq := by linarith
    rw [← hsp, ← hsq, h'])
  have ha : a ∈ line[ℝ, p, q] := (mem_line_iff_exists_lineMap p q a).mpr ⟨-sp / (sq - sp), by
    rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hsne]; ring⟩
  have hb : b ∈ line[ℝ, p, q] := (mem_line_iff_exists_lineMap p q b).mpr ⟨(1 - sp) / (sq - sp), by
    rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hsne]; ring⟩
  exact le_antisymm hle (affineSpan_le.mpr (by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption))

private lemma mem_line_iff_det (a b p : ℝ²) (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔
      (p 0 - a 0) * (b 1 - a 1) = (p 1 - a 1) * (b 0 - a 0) := by
  rw [mem_line_iff_exists_lineMap]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra h
      have h0 : b 0 - a 0 = 0 := not_not.mp fun hc => h (Or.inl hc)
      have h1 : b 1 - a 1 = 0 := not_not.mp fun hc => h (Or.inr hc)
      apply hab; ext i; fin_cases i
      · change a 0 = b 0; linarith
      · change a 1 = b 1; linarith
    rcases hne with h0 | h1
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i; fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 0 + (p 0 - a 0) / (b 0 - a 0) * b 0 = p 0
        field_simp [h0]; ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 1 + (p 0 - a 0) / (b 0 - a 0) * b 1 = p 1
        field_simp [h0]; linarith
    · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i; fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 0 + (p 1 - a 1) / (b 1 - a 1) * b 0 = p 0
        field_simp [h1]; linarith
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 1 + (p 1 - a 1) / (b 1 - a 1) * b 1 = p 1
        field_simp [h1]; ring

private lemma card_filter_linear_eq_le_four {S : Finset ℝ²}
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) (A B C : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    (S.filter (fun p => A * p 0 + B * p 1 + C = 0)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => A * p 0 + B * p 1 + C = 0)).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  have hUS : (U : Set ℝ²) ⊆ (S : Set ℝ²) := by
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (hUsub (Finset.mem_coe.mp hp))).1
  have hUcol : Collinear ℝ (U : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    let v : ℝ² := !₂[-B, A]
    rcases hAB with hA | hB
    · refine ⟨!₂[-C / A, 0], v, fun p hp => ?_⟩
      have hp_eq : A * p 0 + B * p 1 + C = 0 :=
        (Finset.mem_filter.mp (hUsub (Finset.mem_coe.mp hp))).2
      refine ⟨p 1 / A, ?_⟩
      ext i; fin_cases i
      · simp [v, vadd_eq_add]; field_simp [hA]; linarith
      · simp [v, vadd_eq_add]; field_simp [hA]
    · refine ⟨!₂[0, -C / B], v, fun p hp => ?_⟩
      have hp_eq : A * p 0 + B * p 1 + C = 0 :=
        (Finset.mem_filter.mp (hUsub (Finset.mem_coe.mp hp))).2
      refine ⟨-(p 0 / B), ?_⟩
      ext i; fin_cases i
      · simp [v, vadd_eq_add]; field_simp [hB]
      · simp [v, vadd_eq_add]; field_simp [hB]; linarith
  exact hcap (U : Set ℝ²) hUS (Finset.finite_toSet U) (by rw [Set.ncard_coe_finset, hUcard]) hUcol

private noncomputable def xiCoord (u v p : ℝ²) : ℝ :=
  ((v 0 - u 0) * (p 0 - u 0) + (v 1 - u 1) * (p 1 - u 1)) /
    ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2)

private noncomputable def etaCoord (u v p : ℝ²) : ℝ :=
  (-(v 1 - u 1) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1)) /
    ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2)

private noncomputable def phiMap (u v p : ℝ²) : ℝ × ℝ :=
  (xiCoord u v p / etaCoord u v p, (xiCoord u v p - 1) / etaCoord u v p)

private lemma r2_pos_of_ne {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  have hd : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
    by_contra h
    have h0 : v 0 - u 0 = 0 := not_not.mp fun hc => h (Or.inl hc)
    have h1 : v 1 - u 1 = 0 := not_not.mp fun hc => h (Or.inr hc)
    apply huv; ext i; fin_cases i
    · change u 0 = v 0; linarith
    · change u 1 = v 1; linarith
  rcases hd with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1 - u 1)]
  · linarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 - u 0)]

private lemma xiCoord_u (u v : ℝ²) : xiCoord u v u = 0 := by simp [xiCoord]
private lemma etaCoord_u (u v : ℝ²) : etaCoord u v u = 0 := by simp [etaCoord]
private lemma etaCoord_v (u v : ℝ²) : etaCoord u v v = 0 := by
  dsimp only [etaCoord]; ring
private lemma xiCoord_v {u v : ℝ²} (huv : u ≠ v) : xiCoord u v v = 1 := by
  have hr : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := (r2_pos_of_ne huv).ne'
  dsimp only [xiCoord]
  rw [div_eq_one_iff_eq hr]; ring

private lemma coord_inj {u v p q : ℝ²} (huv : u ≠ v)
    (hξ : xiCoord u v p = xiCoord u v q) (hη : etaCoord u v p = etaCoord u v q) : p = q := by
  set dx := v 0 - u 0
  set dy := v 1 - u 1
  set r2 := dx ^ 2 + dy ^ 2
  have hr2 : r2 ≠ 0 := (r2_pos_of_ne huv).ne'
  have h1 : dx * (p 0 - q 0) + dy * (p 1 - q 1) = 0 := by
    have := congrArg (· * r2) hξ
    dsimp only [xiCoord] at this
    rw [div_mul_cancel₀ _ hr2, div_mul_cancel₀ _ hr2] at this
    linarith
  have h2 : -dy * (p 0 - q 0) + dx * (p 1 - q 1) = 0 := by
    have := congrArg (· * r2) hη
    dsimp only [etaCoord] at this
    rw [div_mul_cancel₀ _ hr2, div_mul_cancel₀ _ hr2] at this
    linarith
  have h0 : r2 * (p 0 - q 0) = 0 := by
    have : r2 * (p 0 - q 0) = dx * (dx * (p 0 - q 0) + dy * (p 1 - q 1)) -
        dy * (-dy * (p 0 - q 0) + dx * (p 1 - q 1)) := by dsimp [r2]; ring
    rw [this, h1, h2]; ring
  have h1' : r2 * (p 1 - q 1) = 0 := by
    have : r2 * (p 1 - q 1) = dy * (dx * (p 0 - q 0) + dy * (p 1 - q 1)) +
        dx * (-dy * (p 0 - q 0) + dx * (p 1 - q 1)) := by dsimp [r2]; ring
    rw [this, h1, h2]; ring
  have hp0 : p 0 = q 0 := by linarith [(mul_eq_zero.mp h0).resolve_left hr2]
  have hp1 : p 1 = q 1 := by linarith [(mul_eq_zero.mp h1').resolve_left hr2]
  ext i; fin_cases i <;> assumption

private lemma mem_line_iff_coord_det {u v a b p : ℝ²} (huv : u ≠ v) (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔
      (xiCoord u v p - xiCoord u v a) * (etaCoord u v b - etaCoord u v a) =
      (etaCoord u v p - etaCoord u v a) * (xiCoord u v b - xiCoord u v a) := by
  rw [mem_line_iff_det a b p hab]
  set dx := v 0 - u 0
  set dy := v 1 - u 1
  set r2 := dx ^ 2 + dy ^ 2
  have hr2 : r2 ≠ 0 := (r2_pos_of_ne huv).ne'
  have hid : (xiCoord u v p - xiCoord u v a) * (etaCoord u v b - etaCoord u v a) -
      (etaCoord u v p - etaCoord u v a) * (xiCoord u v b - xiCoord u v a) =
      ((p 0 - a 0) * (b 1 - a 1) - (p 1 - a 1) * (b 0 - a 0)) / r2 := by
    dsimp only [xiCoord, etaCoord]
    change ((dx * (p 0 - u 0) + dy * (p 1 - u 1)) / r2 - (dx * (a 0 - u 0) + dy * (a 1 - u 1)) / r2) *
        ((-dy * (b 0 - u 0) + dx * (b 1 - u 1)) / r2 - (-dy * (a 0 - u 0) + dx * (a 1 - u 1)) / r2) -
        ((-dy * (p 0 - u 0) + dx * (p 1 - u 1)) / r2 - (-dy * (a 0 - u 0) + dx * (a 1 - u 1)) / r2) *
        ((dx * (b 0 - u 0) + dy * (b 1 - u 1)) / r2 - (dx * (a 0 - u 0) + dy * (a 1 - u 1)) / r2) = _
    field_simp [hr2]
    dsimp only [r2]
    ring
  constructor
  · intro heq
    have h0 : ((p 0 - a 0) * (b 1 - a 1) - (p 1 - a 1) * (b 0 - a 0)) / r2 = 0 := by
      rw [sub_eq_zero.mpr heq, zero_div]
    linarith
  · intro heq
    have h0 : ((p 0 - a 0) * (b 1 - a 1) - (p 1 - a 1) * (b 0 - a 0)) / r2 = 0 := by linarith
    have := (div_eq_zero_iff.mp h0).resolve_right hr2
    linarith

private lemma card_filter_coord_linear_le_four {S : Finset ℝ²} {u v : ℝ²}
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) (huv : u ≠ v)
    (α β γ : ℝ) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (S.filter (fun p => α * xiCoord u v p + β * etaCoord u v p + γ = 0)).card ≤ 4 := by
  set dx := v 0 - u 0
  set dy := v 1 - u 1
  set r2 := dx ^ 2 + dy ^ 2
  have hr2 : r2 ≠ 0 := (r2_pos_of_ne huv).ne'
  let A : ℝ := α * dx - β * dy
  let B : ℝ := α * dy + β * dx
  let C : ℝ := -(α * dx - β * dy) * u 0 - (α * dy + β * dx) * u 1 + γ * r2
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    have hA0 : A = 0 := not_not.mp fun hc => h (Or.inl hc)
    have hB0 : B = 0 := not_not.mp fun hc => h (Or.inr hc)
    have hsq : A ^ 2 + B ^ 2 = (α ^ 2 + β ^ 2) * r2 := by dsimp [A, B, r2]; ring
    have h0 : (α ^ 2 + β ^ 2) * r2 = 0 := by rw [← hsq, hA0, hB0]; ring
    have hαβ0 : α ^ 2 + β ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hr2
    rcases hαβ with hα | hβ
    · linarith [sq_pos_of_ne_zero hα, sq_nonneg β]
    · linarith [sq_pos_of_ne_zero hβ, sq_nonneg α]
  have hfilt : S.filter (fun p => α * xiCoord u v p + β * etaCoord u v p + γ = 0) =
      S.filter (fun p => A * p 0 + B * p 1 + C = 0) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hid : (α * xiCoord u v p + β * etaCoord u v p + γ) * r2 = A * p 0 + B * p 1 + C := by
      dsimp only [xiCoord, etaCoord, A, B, C]
      change (α * ((dx * (p 0 - u 0) + dy * (p 1 - u 1)) / r2) +
          β * ((-dy * (p 0 - u 0) + dx * (p 1 - u 1)) / r2) + γ) * r2 = _
      field_simp [hr2]; ring
    constructor
    · intro h; rw [← hid, h, zero_mul]
    · intro h; rw [← hid] at h; exact (mul_eq_zero.mp h).resolve_right hr2
  rw [hfilt]
  exact card_filter_linear_eq_le_four hcap A B C hAB

private lemma phiMap_injOn {u v : ℝ²} (huv : u ≠ v) {S₀ : Finset ℝ²}
    (hS₀ : ∀ p ∈ S₀, etaCoord u v p ≠ 0) :
    Set.InjOn (phiMap u v) (S₀ : Set ℝ²) := by
  intro p hp q hq hΦeq
  have hpη : etaCoord u v p ≠ 0 := hS₀ p (Finset.mem_coe.mp hp)
  have hqη : etaCoord u v q ≠ 0 := hS₀ q (Finset.mem_coe.mp hq)
  have h1 : xiCoord u v p / etaCoord u v p = xiCoord u v q / etaCoord u v q := congrArg Prod.fst hΦeq
  have h2 : (xiCoord u v p - 1) / etaCoord u v p = (xiCoord u v q - 1) / etaCoord u v q := congrArg Prod.snd hΦeq
  have hinv : 1 / etaCoord u v p = 1 / etaCoord u v q := by
    have hp1 : xiCoord u v p / etaCoord u v p - (xiCoord u v p - 1) / etaCoord u v p = 1 / etaCoord u v p := by
      field_simp [hpη]; ring
    have hq1 : xiCoord u v q / etaCoord u v q - (xiCoord u v q - 1) / etaCoord u v q = 1 / etaCoord u v q := by
      field_simp [hqη]; ring
    linarith
  have hηeq : etaCoord u v p = etaCoord u v q := by
    have := (div_eq_div_iff hpη hqη).mp hinv; linarith
  have hξeq : xiCoord u v p = xiCoord u v q := by
    rw [hηeq] at h1; exact (div_left_inj' hqη).mp h1
  exact coord_inj huv hξeq hηeq

private lemma phiMap_collinear_iff {u v p1 p2 p : ℝ²}
    (hη1 : etaCoord u v p1 ≠ 0) (hη2 : etaCoord u v p2 ≠ 0) (hηp : etaCoord u v p ≠ 0)
    (hq12 : (phiMap u v p1).1 ≠ (phiMap u v p2).1) :
    let q1 := phiMap u v p1
    let q2 := phiMap u v p2
    let m := (q2.2 - q1.2) / (q2.1 - q1.1)
    let k := q1.2 - m * q1.1
    (phiMap u v p).2 = m * (phiMap u v p).1 + k ↔
      (xiCoord u v p - xiCoord u v p1) * (etaCoord u v p2 - etaCoord u v p1) =
      (etaCoord u v p - etaCoord u v p1) * (xiCoord u v p2 - xiCoord u v p1) := by
  intro q1 q2 m k
  have hqne : q2.1 - q1.1 ≠ 0 := sub_ne_zero.mpr hq12.symm
  have hden : etaCoord u v p * etaCoord u v p1 * etaCoord u v p2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hηp hη1) hη2
  have hid : ((phiMap u v p).2 - q1.2) * (q2.1 - q1.1) - ((phiMap u v p).1 - q1.1) * (q2.2 - q1.2) =
      -((xiCoord u v p - xiCoord u v p1) * (etaCoord u v p2 - etaCoord u v p1) -
        (etaCoord u v p - etaCoord u v p1) * (xiCoord u v p2 - xiCoord u v p1)) /
      (etaCoord u v p * etaCoord u v p1 * etaCoord u v p2) := by
    dsimp only [q1, q2, phiMap]
    field_simp [hηp, hη1, hη2]; ring
  constructor
  · intro hline
    have h0 : ((phiMap u v p).2 - q1.2) * (q2.1 - q1.1) - ((phiMap u v p).1 - q1.1) * (q2.2 - q1.2) = 0 := by
      dsimp only [m, k] at hline
      have h1 : (phiMap u v p).2 - q1.2 = (q2.2 - q1.2) / (q2.1 - q1.1) * ((phiMap u v p).1 - q1.1) := by linarith
      rw [h1]; field_simp [hqne]; ring
    rw [h0] at hid
    have := (div_eq_zero_iff.mp hid.symm).resolve_right hden
    linarith
  · intro hdet
    have h0 : ((phiMap u v p).2 - q1.2) * (q2.1 - q1.1) - ((phiMap u v p).1 - q1.1) * (q2.2 - q1.2) = 0 := by
      rw [hid, sub_eq_zero.mpr hdet, neg_zero, zero_div]
    dsimp only [m, k]
    have h1 : ((phiMap u v p).2 - q1.2) * (q2.1 - q1.1) = (q2.2 - q1.2) * ((phiMap u v p).1 - q1.1) := by linarith
    have h2 : (phiMap u v p).2 - q1.2 = ((q2.2 - q1.2) * ((phiMap u v p).1 - q1.1)) / (q2.1 - q1.1) :=
      (eq_div_iff hqne).mpr h1
    rw [mul_div_right_comm] at h2
    linarith

private theorem h1_81693 :
    ∀ S T : Finset ℝ², ∀ u v : ℝ²,
      NonCollinearFor 5 (S : Set ℝ²) →
      u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
      (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      ∃ P T' L : Finset (ℝ × ℝ),
        P.card ≤ S.card ∧
        S.card ≤ P.card + 4 ∧
        T' ⊆ P ∧
        T.card ≤ T'.card + 4 ∧
        (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
        (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
        (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
        (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
        (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
        (∀ p ∈ T',
          (P.filter (fun q => q.1 = p.1)).card = 3 ∧
          (P.filter (fun q => q.2 = p.2)).card = 3) := by
  intro S T u v hcap hu hv huv hTS hT
  let Sline : Finset ℝ² := S.filter (fun p => etaCoord u v p = 0)
  let S₀ : Finset ℝ² := S.filter (fun p => ¬ etaCoord u v p = 0)
  let T₀ : Finset ℝ² := T.filter (fun p => ¬ etaCoord u v p = 0)
  have hΦ_inj : Set.InjOn (phiMap u v) (S₀ : Set ℝ²) :=
    phiMap_injOn huv fun p hp => (Finset.mem_filter.mp hp).2
  have hSline_le4 : Sline.card ≤ 4 := by
    have heq : Sline = S.filter (fun p => 0 * xiCoord u v p + 1 * etaCoord u v p + 0 = 0) := by
      ext p; simp [Sline]
    rw [heq]; exact card_filter_coord_linear_le_four hcap huv 0 1 0 (Or.inr one_ne_zero)
  let P : Finset (ℝ × ℝ) := S₀.image (phiMap u v)
  let T' : Finset (ℝ × ℝ) := T₀.image (phiMap u v)
  have hP_card : P.card = S₀.card := Finset.card_image_of_injOn hΦ_inj
  have hT₀_sub : T₀ ⊆ S₀ := Finset.filter_subset_filter _ hTS
  have hT'_card : T'.card = T₀.card := Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr hT₀_sub))
  have hP_le_S : P.card ≤ S.card := by
    rw [hP_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hS_le_P4 : S.card ≤ P.card + 4 := by
    rw [hP_card]
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => etaCoord u v p = 0)
    change Sline.card + S₀.card = S.card at hsum
    omega
  have hT'_sub_P : T' ⊆ P := Finset.image_subset_image hT₀_sub
  have hT_le_T'4 : T.card ≤ T'.card + 4 := by
    rw [hT'_card]
    have hsum := Finset.card_filter_add_card_filter_not (s := T) (p := fun p => etaCoord u v p = 0)
    have hTl : (T.filter (fun p => etaCoord u v p = 0)).card ≤ Sline.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hTS)
    change (T.filter (fun p => etaCoord u v p = 0)).card + T₀.card = T.card at hsum
    omega
  -- Vertical cap ≤ 3
  have hvert_le3 : ∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3 := by
    intro a
    let A := S₀.filter (fun p => xiCoord u v p - a * etaCoord u v p = 0)
    have himg : P.filter (fun p => p.1 = a) = A.image (phiMap u v) := by
      ext q; simp only [P, A, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hqa⟩
        have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        have : xiCoord u v p / etaCoord u v p = a := hqa
        have := (div_eq_iff hpη).mp this; linarith
      · rintro ⟨p, ⟨hp, hpeq⟩, rfl⟩
        have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        change xiCoord u v p / etaCoord u v p = a
        rw [div_eq_iff hpη]; linarith
    rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have hu_not : u ∉ A := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 (etaCoord_u u v)
    have hins_sub : insert u A ⊆ S.filter (fun p => 1 * xiCoord u v p + (-a) * etaCoord u v p + 0 = 0) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpA
      · exact Finset.mem_filter.mpr ⟨hu, by rw [xiCoord_u, etaCoord_u]; ring⟩
      · have hp1 := Finset.mem_filter.mp hpA
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1.1).1, by linarith [hp1.2]⟩
    have hle4 := (Finset.card_le_card hins_sub).trans
      (card_filter_coord_linear_le_four hcap huv 1 (-a) 0 (Or.inl one_ne_zero))
    rw [Finset.card_insert_of_notMem hu_not] at hle4
    change A.card ≤ 3; omega
  -- Horizontal cap ≤ 3
  have hhoriz_le3 : ∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3 := by
    intro b
    let B := S₀.filter (fun p => xiCoord u v p - 1 - b * etaCoord u v p = 0)
    have himg : P.filter (fun p => p.2 = b) = B.image (phiMap u v) := by
      ext q; simp only [P, B, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hqb⟩
        have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        have : (xiCoord u v p - 1) / etaCoord u v p = b := hqb
        have := (div_eq_iff hpη).mp this; linarith
      · rintro ⟨p, ⟨hp, hpeq⟩, rfl⟩
        have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        change (xiCoord u v p - 1) / etaCoord u v p = b
        rw [div_eq_iff hpη]; linarith
    rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have hv_not : v ∉ B := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 (etaCoord_v u v)
    have hins_sub : insert v B ⊆ S.filter (fun p => 1 * xiCoord u v p + (-b) * etaCoord u v p + (-1) = 0) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpB
      · exact Finset.mem_filter.mpr ⟨hv, by rw [xiCoord_v huv, etaCoord_v]; ring⟩
      · have hp1 := Finset.mem_filter.mp hpB
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1.1).1, by linarith [hp1.2]⟩
    have hle4 := (Finset.card_le_card hins_sub).trans
      (card_filter_coord_linear_le_four hcap huv 1 (-b) (-1) (Or.inl one_ne_zero))
    rw [Finset.card_insert_of_notMem hv_not] at hle4
    change B.card ≤ 3; omega
  -- Affine-line cap ≤ 4
  have hline_le4 : ∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4 := by
    intro l
    by_cases hdiag : l.1 = 1 ∧ l.2 = 0
    · have hempty : P.filter (fun p => p.2 = l.1 * p.1 + l.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨hqP, hqeq⟩ := Finset.mem_filter.mp hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqP
        have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
        change (xiCoord u v p - 1) / etaCoord u v p = l.1 * (xiCoord u v p / etaCoord u v p) + l.2 at hqeq
        rw [hdiag.1, hdiag.2] at hqeq
        have h1 : xiCoord u v p / etaCoord u v p - (xiCoord u v p - 1) / etaCoord u v p =
            1 / etaCoord u v p := by field_simp [hpη]; ring
        have h0 : 1 / etaCoord u v p = 0 := by linarith
        exact one_ne_zero ((div_eq_zero_iff.mp h0).resolve_right hpη)
      rw [hempty]; simp
    · have hαβ : l.1 - 1 ≠ 0 ∨ l.2 ≠ 0 := by
        by_contra h
        have h1 : l.1 - 1 = 0 := not_not.mp fun hc => h (Or.inl hc)
        have h2 : l.2 = 0 := not_not.mp fun hc => h (Or.inr hc)
        exact hdiag ⟨by linarith, h2⟩
      let E := S₀.filter (fun p => (l.1 - 1) * xiCoord u v p + l.2 * etaCoord u v p + 1 = 0)
      have himg : P.filter (fun p => p.2 = l.1 * p.1 + l.2) = E.image (phiMap u v) := by
        ext q; simp only [P, E, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hqeq⟩
          have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
          refine ⟨p, ⟨hp, ?_⟩, rfl⟩
          change (xiCoord u v p - 1) / etaCoord u v p = l.1 * (xiCoord u v p / etaCoord u v p) + l.2 at hqeq
          have hmul := congrArg (· * etaCoord u v p) hqeq
          field_simp [hpη] at hmul; linarith
        · rintro ⟨p, ⟨hp, hpeq⟩, rfl⟩
          have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hp).2
          refine ⟨⟨p, hp, rfl⟩, ?_⟩
          change (xiCoord u v p - 1) / etaCoord u v p = l.1 * (xiCoord u v p / etaCoord u v p) + l.2
          field_simp [hpη]; linarith
      rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (card_filter_coord_linear_le_four hcap huv (l.1 - 1) l.2 1 hαβ)
  -- Helper: any M ∈ linesWithPointsFor 4 S has (S.filter (· ∈ M)).card = 4
  have hL4_card : ∀ M ∈ linesWithPointsFor 4 (S : Set ℝ²), (S.filter (fun p => p ∈ M)).card = 4 := by
    intro M hM
    have hcoe : ((S.filter (fun p => p ∈ M) : Finset ℝ²) : Set ℝ²) = (M : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, hcoe, hM.2]
  -- 3-row / 3-column core T'
  have hT'_grid : ∀ p ∈ T',
      (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3 := by
    intro q hq
    obtain ⟨x, hxT0, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hxT, hxη⟩ := Finset.mem_filter.mp hxT0
    obtain ⟨hxu, hxv, hLu, hLv, _⟩ := hT x hxT
    constructor
    · let Au := (S.filter (fun p => p ∈ line[ℝ, u, x])).erase u
      have hAu_sub : Au ⊆ S₀ := by
        intro p hp
        obtain ⟨hpu, hp'⟩ := Finset.mem_erase.mp hp
        obtain ⟨hpS, hpline⟩ := Finset.mem_filter.mp hp'
        refine Finset.mem_filter.mpr ⟨hpS, fun hpη => ?_⟩
        have hdet := (mem_line_iff_coord_det huv hxu.symm).mp hpline
        rw [xiCoord_u, etaCoord_u, hpη] at hdet
        have hξp : xiCoord u v p = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hxη
        exact hpu (coord_inj huv (hξp.trans (xiCoord_u u v).symm) (hpη.trans (etaCoord_u u v).symm))
      have himg : P.filter (fun r => r.1 = (phiMap u v x).1) = Au.image (phiMap u v) := by
        ext r; simp only [P, Au, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨p, hpS0, rfl⟩, hreq⟩
          obtain ⟨hpS, hpη⟩ := Finset.mem_filter.mp hpS0
          have hpu : p ≠ u := fun h => hpη (h ▸ etaCoord_u u v)
          have hdet : (xiCoord u v p - xiCoord u v u) * (etaCoord u v x - etaCoord u v u) =
              (etaCoord u v p - etaCoord u v u) * (xiCoord u v x - xiCoord u v u) := by
            rw [xiCoord_u, etaCoord_u]
            change xiCoord u v p / etaCoord u v p = xiCoord u v x / etaCoord u v x at hreq
            have := (div_eq_div_iff hpη hxη).mp hreq; linarith
          exact ⟨p, ⟨hpu, hpS, (mem_line_iff_coord_det huv hxu.symm).mpr hdet⟩, rfl⟩
        · rintro ⟨p, hpAu, rfl⟩
          have hpS0 : p ∈ S₀ := hAu_sub (by simpa [Au] using hpAu)
          have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hpS0).2
          have hdet := (mem_line_iff_coord_det huv hxu.symm).mp hpAu.2.2
          rw [xiCoord_u, etaCoord_u] at hdet
          refine ⟨⟨p, hpS0, rfl⟩, ?_⟩
          change xiCoord u v p / etaCoord u v p = xiCoord u v x / etaCoord u v x
          rw [div_eq_div_iff hpη hxη]; linarith
      rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr hAu_sub))]
      have hu_mem : u ∈ S.filter (fun p => p ∈ line[ℝ, u, x]) :=
        Finset.mem_filter.mpr ⟨hu, left_mem_affineSpan_pair ℝ u x⟩
      rw [Finset.card_erase_of_mem hu_mem, hL4_card _ hLu]
    · let Av := (S.filter (fun p => p ∈ line[ℝ, v, x])).erase v
      have hAv_sub : Av ⊆ S₀ := by
        intro p hp
        obtain ⟨hpv, hp'⟩ := Finset.mem_erase.mp hp
        obtain ⟨hpS, hpline⟩ := Finset.mem_filter.mp hp'
        refine Finset.mem_filter.mpr ⟨hpS, fun hpη => ?_⟩
        have hdet := (mem_line_iff_coord_det huv hxv.symm).mp hpline
        rw [xiCoord_v huv, etaCoord_v, hpη] at hdet
        have hξp : xiCoord u v p = 1 := by
          have : (xiCoord u v p - 1) * etaCoord u v x = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_right hxη]
        exact hpv (coord_inj huv (hξp.trans (xiCoord_v huv).symm) (hpη.trans (etaCoord_v u v).symm))
      have himg : P.filter (fun r => r.2 = (phiMap u v x).2) = Av.image (phiMap u v) := by
        ext r; simp only [P, Av, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨p, hpS0, rfl⟩, hreq⟩
          obtain ⟨hpS, hpη⟩ := Finset.mem_filter.mp hpS0
          have hpv : p ≠ v := fun h => hpη (h ▸ etaCoord_v u v)
          have hdet : (xiCoord u v p - xiCoord u v v) * (etaCoord u v x - etaCoord u v v) =
              (etaCoord u v p - etaCoord u v v) * (xiCoord u v x - xiCoord u v v) := by
            rw [xiCoord_v huv, etaCoord_v]
            change (xiCoord u v p - 1) / etaCoord u v p = (xiCoord u v x - 1) / etaCoord u v x at hreq
            have := (div_eq_div_iff hpη hxη).mp hreq; linarith
          exact ⟨p, ⟨hpv, hpS, (mem_line_iff_coord_det huv hxv.symm).mpr hdet⟩, rfl⟩
        · rintro ⟨p, hpAv, rfl⟩
          have hpS0 : p ∈ S₀ := hAv_sub (by simpa [Av] using hpAv)
          have hpη : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hpS0).2
          have hdet := (mem_line_iff_coord_det huv hxv.symm).mp hpAv.2.2
          rw [xiCoord_v huv, etaCoord_v] at hdet
          refine ⟨⟨p, hpS0, rfl⟩, ?_⟩
          change (xiCoord u v p - 1) / etaCoord u v p = (xiCoord u v x - 1) / etaCoord u v x
          rw [div_eq_div_iff hpη hxη]; linarith
      rw [himg, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr hAv_sub))]
      have hv_mem : v ∈ S.filter (fun p => p ∈ line[ℝ, v, x]) :=
        Finset.mem_filter.mpr ⟨hv, left_mem_affineSpan_pair ℝ v x⟩
      rw [Finset.card_erase_of_mem hv_mem, hL4_card _ hLv]
  -- Construct L from GoodLines = {M ∈ L4 | ∀ z ∈ Sline, z ∉ M}
  have hL4_fin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    refine ((S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet).subset ?_
    intro M hM
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hM.1
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
  let L4 : Finset (AffineSubspace ℝ ℝ²) := hL4_fin.toFinset
  have hL4_ncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L4.card :=
    Set.ncard_eq_toFinset_card _ hL4_fin
  let GoodL : Finset (AffineSubspace ℝ ℝ²) := L4.filter (fun M => ∀ z ∈ Sline, z ∉ M)
  let BadL : Finset (AffineSubspace ℝ ℝ²) := L4.filter (fun M => ¬ ∀ z ∈ Sline, z ∉ M)
  have hBadL_le : BadL.card ≤ 4 * S.card := by
    have hsub : BadL ⊆ Sline.biUnion (fun z => S.image (fun w => line[ℝ, z, w])) := by
      intro M hM
      obtain ⟨hML4, hnotall⟩ := Finset.mem_filter.mp hM
      have hexz : ∃ z ∈ Sline, z ∈ M := by
        by_contra hno
        exact hnotall fun z hz hzM => hno ⟨z, hz, hzM⟩
      obtain ⟨z, hz, hzM⟩ := hexz
      have hM4 := (Set.Finite.mem_toFinset hL4_fin).mp hML4
      have hcard4 := hL4_card M hM4
      have hex : ∃ w ∈ S.filter (fun p => p ∈ M), w ≠ z := by
        by_contra hall
        have hsub1 : S.filter (fun p => p ∈ M) ⊆ {z} := fun w hw =>
          Finset.mem_singleton.mpr (not_not.mp fun hne => hall ⟨w, hw, hne⟩)
        have := Finset.card_le_card hsub1
        simp [hcard4] at this
      obtain ⟨w, hw, hwz⟩ := hex
      obtain ⟨hwS, hwM⟩ := Finset.mem_filter.mp hw
      obtain ⟨p, _, q, _, _, hMeq⟩ := hM4.1
      have hMzw : line[ℝ, z, w] = M := by
        rw [← hMeq]
        exact line_eq_of_mem_of_ne hwz.symm (hMeq ▸ hzM) (hMeq ▸ hwM)
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨w, hwS, hMzw⟩⟩
    calc BadL.card
        ≤ (Sline.biUnion (fun z => S.image (fun w => line[ℝ, z, w]))).card := Finset.card_le_card hsub
      _ ≤ ∑ z ∈ Sline, (S.image (fun w => line[ℝ, z, w])).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Sline, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = Sline.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * S.card := Nat.mul_le_mul_right S.card hSline_le4
  have hL4_le_Good : L4.card ≤ GoodL.card + 4 * S.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := L4) (p := fun M => ∀ z ∈ Sline, z ∉ M)
    change GoodL.card + BadL.card = L4.card at hsplit
    omega
  have hGood_prop : ∀ M ∈ GoodL, ∃ l : ℝ × ℝ,
      P.filter (fun q => q.2 = l.1 * q.1 + l.2) = (S.filter (fun p => p ∈ M)).image (phiMap u v) ∧
      (S.filter (fun p => p ∈ M)) ⊆ S₀ := by
    intro M hM
    obtain ⟨hML4, hnoSline⟩ := Finset.mem_filter.mp hM
    have hM4 := (Set.Finite.mem_toFinset hL4_fin).mp hML4
    have hsubS0 : S.filter (fun p => p ∈ M) ⊆ S₀ := by
      intro p hp
      obtain ⟨hpS, hpM⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, fun hpη => hnoSline p (Finset.mem_filter.mpr ⟨hpS, hpη⟩) hpM⟩
    obtain ⟨p1, hp1, p2, hp2, hp12, hMeq⟩ := hM4.1
    have hp1M : p1 ∈ M := hMeq ▸ left_mem_affineSpan_pair ℝ p1 p2
    have hp2M : p2 ∈ M := hMeq ▸ right_mem_affineSpan_pair ℝ p1 p2
    have hp1S0 : p1 ∈ S₀ := hsubS0 (Finset.mem_filter.mpr ⟨hp1, hp1M⟩)
    have hp2S0 : p2 ∈ S₀ := hsubS0 (Finset.mem_filter.mpr ⟨hp2, hp2M⟩)
    have hη1 : etaCoord u v p1 ≠ 0 := (Finset.mem_filter.mp hp1S0).2
    have hη2 : etaCoord u v p2 ≠ 0 := (Finset.mem_filter.mp hp2S0).2
    have hq12 : (phiMap u v p1).1 ≠ (phiMap u v p2).1 := by
      intro heq
      change xiCoord u v p1 / etaCoord u v p1 = xiCoord u v p2 / etaCoord u v p2 at heq
      have hdet_u : (xiCoord u v u - xiCoord u v p1) * (etaCoord u v p2 - etaCoord u v p1) =
          (etaCoord u v u - etaCoord u v p1) * (xiCoord u v p2 - xiCoord u v p1) := by
        rw [xiCoord_u, etaCoord_u]
        have := (div_eq_div_iff hη1 hη2).mp heq; linarith
      have huM : u ∈ M := by
        rw [← hMeq]; exact (mem_line_iff_coord_det huv hp12).mpr hdet_u
      exact hnoSline u (Finset.mem_filter.mpr ⟨hu, etaCoord_u u v⟩) huM
    set q1 := phiMap u v p1
    set q2 := phiMap u v p2
    set m : ℝ := (q2.2 - q1.2) / (q2.1 - q1.1)
    set k : ℝ := q1.2 - m * q1.1
    refine ⟨(m, k), ?_, hsubS0⟩
    have hiff : ∀ p ∈ S₀, (phiMap u v p).2 = m * (phiMap u v p).1 + k ↔ p ∈ M := by
      intro p hpS0
      have hηp : etaCoord u v p ≠ 0 := (Finset.mem_filter.mp hpS0).2
      rw [← hMeq, mem_line_iff_coord_det huv hp12]
      exact phiMap_collinear_iff hη1 hη2 hηp hq12
    ext q; simp only [P, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hpS0, rfl⟩, hql⟩
      exact ⟨p, ⟨(Finset.mem_filter.mp hpS0).1, (hiff p hpS0).mp hql⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hpM⟩, rfl⟩
      have hpS0 : p ∈ S₀ := hsubS0 (Finset.mem_filter.mpr ⟨hpS, hpM⟩)
      exact ⟨⟨p, hpS0, rfl⟩, (hiff p hpS0).mpr hpM⟩
  let toLine : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun M =>
    if hM : M ∈ GoodL then (hGood_prop M hM).choose else (0, 0)
  let L : Finset (ℝ × ℝ) := GoodL.image toLine
  have htoLine_inj : Set.InjOn toLine (GoodL : Set (AffineSubspace ℝ ℝ²)) := by
    intro M1 hM1 M2 hM2 heq
    have hM1' : M1 ∈ GoodL := Finset.mem_coe.mp hM1
    have hM2' : M2 ∈ GoodL := Finset.mem_coe.mp hM2
    have hs1 := (hGood_prop M1 hM1').choose_spec
    have hs2 := (hGood_prop M2 hM2').choose_spec
    have hl : (hGood_prop M1 hM1').choose = (hGood_prop M2 hM2').choose := by
      simpa only [toLine, dif_pos hM1', dif_pos hM2'] using heq
    have himg_eq : (S.filter (fun p => p ∈ M1)).image (phiMap u v) =
        (S.filter (fun p => p ∈ M2)).image (phiMap u v) := by
      rw [← hs1.1, hl, hs2.1]
    have hset_eq : S.filter (fun p => p ∈ M1) = S.filter (fun p => p ∈ M2) := by
      ext p; constructor
      · intro hp
        have hmem : phiMap u v p ∈ (S.filter (fun q => q ∈ M2)).image (phiMap u v) :=
          himg_eq ▸ Finset.mem_image_of_mem _ hp
        obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
        have hpq : q = p := hΦ_inj (Finset.mem_coe.mpr (hs2.2 hq)) (Finset.mem_coe.mpr (hs1.2 hp)) hqeq
        exact hpq ▸ hq
      · intro hp
        have hmem : phiMap u v p ∈ (S.filter (fun q => q ∈ M1)).image (phiMap u v) :=
          himg_eq.symm ▸ Finset.mem_image_of_mem _ hp
        obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
        have hpq : q = p := hΦ_inj (Finset.mem_coe.mpr (hs1.2 hq)) (Finset.mem_coe.mpr (hs2.2 hp)) hqeq
        exact hpq ▸ hq
    have hM1_4 := (Set.Finite.mem_toFinset hL4_fin).mp (Finset.mem_filter.mp hM1').1
    have hM2_4 := (Set.Finite.mem_toFinset hL4_fin).mp (Finset.mem_filter.mp hM2').1
    obtain ⟨a, ha, b, hb, hab, hM1eq⟩ := hM1_4.1
    obtain ⟨c, _, d, _, _, hM2eq⟩ := hM2_4.1
    have ha1 : a ∈ M1 := hM1eq ▸ left_mem_affineSpan_pair ℝ a b
    have hb1 : b ∈ M1 := hM1eq ▸ right_mem_affineSpan_pair ℝ a b
    have ha2 : a ∈ M2 := (Finset.mem_filter.mp (hset_eq ▸ Finset.mem_filter.mpr ⟨ha, ha1⟩)).2
    have hb2 : b ∈ M2 := (Finset.mem_filter.mp (hset_eq ▸ Finset.mem_filter.mpr ⟨hb, hb1⟩)).2
    rw [← hM1eq, ← hM2eq]
    exact line_eq_of_mem_of_ne hab (hM2eq ▸ ha2) (hM2eq ▸ hb2)
  have hL_card_eq : L.card = GoodL.card := Finset.card_image_of_injOn htoLine_inj
  have hL_4pt : ∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4 := by
    intro l hl
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hl
    have hs := (hGood_prop M hM).choose_spec
    have hM4 := (Set.Finite.mem_toFinset hL4_fin).mp (Finset.mem_filter.mp hM).1
    simp only [toLine, dif_pos hM]
    rw [hs.1, Finset.card_image_of_injOn (hΦ_inj.mono (Finset.coe_subset.mpr hs.2)), hL4_card M hM4]
  exact ⟨P, T', L, hP_le_S, hS_le_P4, hT'_sub_P, hT_le_T'4,
    by rw [hL4_ncard, hL_card_eq]; exact hL4_le_Good,
    hvert_le3, hhoriz_le3, hline_le4, hL_4pt, hT'_grid⟩

end OMA.P_Erdos101_erdos_101_R14_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R1.H1 :=
  OMA.P_Erdos101_erdos_101_R14_H2_R1_H1.h1_81693
