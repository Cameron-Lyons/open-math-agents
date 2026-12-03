import OMAStatements.S_mo_310913

namespace OMA.S_mo_310913
open Finset
open scoped Classical
noncomputable section

private def val {d} (p : Row d) (t : ℝ) (x : Fin d → ℝ) :=
  p.offset + p.rate * t + ∑ i, p.coeff i * x i

private def feasible {d} (R : Finset (Row d)) (t : ℝ) :=
  ∃ x : Fin d → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ p ∈ R, 0 ≤ val p t x

private theorem split_val {d} (p : Row (d+1)) (t : ℝ) (x : Fin (d+1) → ℝ) :
    val p t x = p.coeff 0 * x 0 + val (tail p) t (fun i ↦ x i.succ) := by
  unfold val tail
  rw [Fin.sum_univ_succ]
  ring

private theorem combine_val {d} (p q : Row (d+1)) (t : ℝ) (x : Fin d → ℝ) :
    val (combine p q) t x =
      p.coeff 0 * val (tail q) t x - q.coeff 0 * val (tail p) t x := by
  simp only [val, combine, tail, sub_mul, mul_add, mul_sum, mul_assoc, sum_sub_distrib]
  ring

private theorem project_iff {d} (R : Finset (Row (d+1))) (t : ℝ) :
    feasible (project R) t ↔ feasible R t := by
  constructor
  · rintro ⟨x, hx, h⟩
    let v := fun p : Row (d+1) ↦ val (tail p) t x
    let roots := insert 0 ((R.filter fun p ↦ 0 < p.coeff 0).image fun p ↦ -v p / p.coeff 0)
    have hn : roots.Nonempty := by simp [roots]
    let z := roots.max' hn
    have hz : 0 ≤ z := le_max' _ _ (mem_insert_self ..)
    refine ⟨Fin.cons z x, Fin.forall_fin_succ.mpr ⟨hz, by simpa using hx⟩, ?_⟩
    intro q hq
    rw [split_val]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change 0 ≤ q.coeff 0 * z + v q
    rcases lt_trichotomy (q.coeff 0) 0 with hneg | hzero | hpos
    · have htail : 0 ≤ v q := h _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hq,hneg.le⟩)))
      have : z ≤ v q / (-q.coeff 0) := by
        apply max'_le
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact div_nonneg htail (neg_nonneg.mpr hneg.le)
        · obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
          obtain ⟨hp,hpos⟩ := mem_filter.mp hp
          have hc := h _ (mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp,hpos⟩,
            mem_image_of_mem _ (mem_filter.mpr ⟨hq,hneg⟩)⟩))
          rw [combine_val] at hc
          apply (div_le_div_iff₀ hpos (neg_pos.mpr hneg)).mpr
          dsimp [v] at *
          nlinarith
      have := (le_div_iff₀ (neg_pos.mpr hneg)).mp this
      nlinarith
    · have hv := h (tail q) (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hq,hzero.le⟩)))
      simpa [hzero,v] using hv
    · have : -v q / q.coeff 0 ≤ z := le_max' roots _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hq,hpos⟩)))
      have := (div_le_iff₀ hpos).mp this
      linarith [mul_comm (q.coeff 0) z]
  · rintro ⟨y,hy,hs⟩
    let x := fun i : Fin d ↦ y i.succ
    refine ⟨x, fun i ↦ hy i.succ, ?_⟩
    intro r hr
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      have hv := hs q hq
      rw [split_val] at hv
      dsimp [x]
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (hy 0)]
    · obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hr
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      obtain ⟨hp,hpos⟩ := mem_filter.mp hp
      obtain ⟨hq,hneg⟩ := mem_filter.mp hq
      have hpv := mul_nonneg (neg_nonneg.mpr hneg.le) (hs p hp)
      have hqv := mul_nonneg hpos.le (hs q hq)
      rw [split_val] at hpv hqv
      rw [combine_val]
      dsimp [x]
      nlinarith

private theorem eliminated_iff : ∀ {d} (R : Finset (Row d)) (t : ℝ),
    (∀ p ∈ eliminate d R, 0 ≤ p.offset + p.rate*t) ↔ feasible R t
  | 0, R, t => by simp [eliminate, feasible, val]
  | d+1, R, t => (eliminated_iff (project R) t).trans (project_iff R t)

private theorem rate_nonneg : ∀ {d} (R : Finset (Row d)), (∀ p ∈ R, 0 ≤ p.rate) →
    ∀ q ∈ eliminate d R, 0 ≤ q.rate
  | 0, _, h => h
  | d+1, R, h => by
    apply rate_nonneg (project R)
    intro r hr
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      exact h _ (mem_filter.mp hq).1
    · obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hr
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
      obtain ⟨hp,hpos⟩ := mem_filter.mp hp
      obtain ⟨hq,hneg⟩ := mem_filter.mp hq
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hneg.le (h p hp)).trans
        (mul_nonneg hpos.le (h q hq)))

private abbrev cell {n} : Fin (n*n) ≃ Cell n := finProdFinEquiv.symm

private theorem sum_row {n} (x : Cell n → ℝ) (i : Fin n) (s : ℝ) :
    (∑ k, (if (cell k).1 = i then s else 0) * x (cell k)) = s * ∑ j, x (i,j) := by
  calc _ = ∑ e : Cell n, (if e.1 = i then s else 0) * x e :=
              cell.sum_comp (fun e ↦ (if e.1 = i then s else 0) * x e)
       _ = _ := by rw [Fintype.sum_prod_type, sum_comm]; simp [ite_mul, mul_sum]

private theorem sum_col {n} (x : Cell n → ℝ) (i : Fin n) (s : ℝ) :
    (∑ k, (if (cell k).2 = i then s else 0) * x (cell k)) = s * ∑ j, x (j,i) := by
  calc _ = ∑ e : Cell n, (if e.2 = i then s else 0) * x e :=
              cell.sum_comp (fun e ↦ (if e.2 = i then s else 0) * x e)
       _ = _ := by simp [Fintype.sum_prod_type, ite_mul, mul_sum]

private theorem allUnion {I A : Type*} [Fintype I] [DecidableEq A]
    (f : I → Finset A) (P : A → Prop) :
    (∀ z ∈ univ.biUnion f, P z) ↔ ∀ i z, z ∈ f i → P z := by
  simp [mem_biUnion]
  grind

private theorem row_spec {n} (c x : Cell n → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    (∀ p ∈ rows n c v, 0 ≤ val p t (x ∘ cell)) ↔
      (∀ i, ∑ j, x (i,j) = 1 / n) ∧ (∀ j, ∑ i, x (i,j) = v j) ∧ (∑ e, c e * x e) ≤ t := by
  have hc : ∑ i, -c (cell i) * x (cell i) = -∑ e, c e * x e := by
    simpa using cell.sum_comp (fun e ↦ -c e * x e)
  simp only [rows, val, forall_mem_insert, allUnion, mem_singleton, forall_eq, Function.comp_apply]
  have he : (finProdFinEquiv.symm : Fin (n*n) ≃ Cell n) = cell := rfl
  simp only [neg_mul] at hc
  simp only [he, hc, sum_row, sum_col, zero_mul, one_mul, zero_add, add_zero,
    neg_neg, neg_div, neg_mul]
  constructor
  · rintro ⟨hc', h⟩
    exact ⟨fun i ↦ by linarith [(h i).1, (h i).2.1], fun i ↦ by linarith [(h i).2.2.1,(h i).2.2.2], by linarith⟩
  · rintro ⟨hr,hc',hcost⟩
    exact ⟨by linarith, fun i ↦ by simp [hr i, hc' i]⟩

private theorem feasible_spec {n} (c : Cell n → ℝ) (v : Fin n → ℝ) (t : ℝ) :
    feasible (rows n c v) t ↔ ∃ x : Cell n → ℝ, (∀ e, 0 ≤ x e) ∧
      (∀ i, ∑ j, x (i,j) = 1 / n) ∧ (∀ j, ∑ i, x (i,j) = v j) ∧ (∑ e, c e*x e) ≤ t := by
  constructor
  · rintro ⟨y,hy,hs⟩
    refine ⟨y ∘ cell.symm, fun e ↦ hy _, (row_spec ..).mp ?_⟩
    have he : (y ∘ cell.symm) ∘ cell = y := by
      ext i; exact congrArg y (cell.symm_apply_apply i)
    rwa [he]
  · rintro ⟨x,hx,hs⟩
    exact ⟨x ∘ cell, fun e ↦ hx _, (row_spec ..).mpr hs⟩

end
end OMA.S_mo_310913

open Finset OMA.S_mo_310913 in
theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  classical
  intro n hn c v hc hv hsum t
  let R := rows n c v
  let Q := eliminate (n*n) R
  have hrate : ∀ p ∈ Q, 0 ≤ p.rate := rate_nonneg R (by
    simp [R, rows]
    intro p i hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let prod := fun e : Cell n ↦ v e.2 / n
  have hprod : feasible R (∑ e, c e * prod e) := by
    apply (feasible_spec ..).mpr
    refine ⟨prod, fun e ↦ div_nonneg (hv e.2) (by positivity), ?_, ?_, le_rfl⟩
    · intro i
      simpa [prod, ← sum_div] using congrArg (fun k : ℝ ↦ k / n) hsum
    · intro j
      simp [prod]; field_simp
  have hbase := (eliminated_iff R _).mpr hprod
  rw [← feasible_spec, ← eliminated_iff]
  change (insert 0 (Q.image (fun p ↦ -p.offset / p.rate))).max' _ ≤ t ↔ _
  constructor
  · intro h p hp
    have hmem : -p.offset / p.rate ∈ insert 0 (Q.image fun q ↦ -q.offset / q.rate) :=
      mem_insert_of_mem (mem_image_of_mem _ hp)
    have hbound := (le_max' _ _ hmem).trans h
    rcases (hrate p hp).eq_or_lt with hzero | hpos
    · simpa [← hzero] using hbase p hp
    · have := (div_le_iff₀ hpos).mp hbound
      linarith [mul_comm t p.rate]
  · intro h
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨x,hx,_,_,ht⟩ := (feasible_spec ..).mp ((eliminated_iff R _).mp h)
      exact (sum_nonneg fun e _ ↦ mul_nonneg (hc e) (hx e)).trans ht
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      rcases (hrate p hp).eq_or_lt with hzero | hpos
      · simp [← hzero]
        obtain ⟨x,hx,_,_,ht⟩ := (feasible_spec ..).mp ((eliminated_iff R _).mp h)
        exact (sum_nonneg fun e _ ↦ mul_nonneg (hc e) (hx e)).trans ht
      · apply (div_le_iff₀ hpos).mpr
        linarith [h p hp, mul_comm t p.rate]
