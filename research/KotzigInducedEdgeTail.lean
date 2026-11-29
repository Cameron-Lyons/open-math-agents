import research.KotzigConditionalRepletion

/-! # Concentration of internal colour edges in a vertex reservoir
The endpoints of an edge are distinct. A vertex can affect at most four
oriented edges of one colour. Independence between the edges is unnecessary. -/
namespace KotzigInducedEdgeTail
open Finset Filter KotzigReservoir KotzigBoundedDifferences KotzigFinishingLaw KotzigRandomSwitcher KotzigCyclicPrescribed

private noncomputable def tally {m : ℕ} (E : Finset (Fin m × Fin m)) (w : Fin m → Bool) : ℝ :=
  ∑ e ∈ E, if w e.1 = true ∧ w e.2 = true then 1 else 0

private theorem mean_tally {m : ℕ} (p : ℝ) (E : Finset (Fin m × Fin m)) (loop : ∀ e ∈ E, e.1 ≠ e.2) :
    mean p (tally E) = p^2*E.card := by
  classical
  unfold mean tally
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ E, p^2 := by
      apply sum_congr rfl
      intro e he
      have eq := bit_cylinders (A:=Fin m) p {e.1,e.2}
      simp only [insert_subset_iff,singleton_subset_iff,bitSet,mem_filter,mem_univ,true_and,
        card_insert_of_notMem (by simpa using loop e he : e.1 ∉ ({e.2}:Finset _)),card_singleton] at eq
      simpa [mul_ite] using eq
    _ = _ := by simp [mul_comm]

private theorem bounded_tally {m : ℕ} (E : Finset (Fin m × Fin m))
    (load : ∀ i, (E.filter (fun e => e.1=i ∨ e.2=i)).card ≤ 4) : Bounded (tally E) 4 := by
  classical
  intro i w v agree
  unfold tally
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ e ∈ E, if e.1=i ∨ e.2=i then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro e _
      by_cases touches : e.1=i ∨ e.2=i
      · rw [if_pos touches]
        split <;> split <;> norm_num
      · push Not at touches
        simp [touches,agree _ touches.1,agree _ touches.2]
    _ ≤ _ := by simpa using (show ((E.filter (fun e => e.1=i ∨ e.2=i)).card:ℝ) ≤ 4 by exact_mod_cast load i)

/-- Finite concentration at any density with an explicit exponential parameter. -/
theorem internal_tail {n : ℕ} (hn : 0 < n) (d : Fin n) (p t x : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t4 : t*4 ≤ 1) :
    prob (bitMass p) (fun w => x ≤ |((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) -
      p^2*(edges (nd n hn) univ univ d).card|) ≤
      2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x) := by
  let E := edges (nd n hn) univ univ d
  have mean' := mean_tally p E (fun e he => (mem_filter.mp he).2.1)
  have tally' (w : Host n → Bool) : tally E w = ((edges (nd n hn) (bitSet w) (bitSet w) d).card:ℝ) := by
    unfold tally
    simp only [sum_boole]
    congr 2
    ext e
    simp only [E,edges,bitSet,mem_filter,mem_univ,mem_product,true_and,and_true]
    tauto
  have h := tail p 4 t x p0 p1 (by norm_num) t0 t4 _ (bounded_tally E (edge_load _ (nd_symm hn) (nd_two hn) univ univ d))
  simpa only [mean',tally',Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h

/-- Each source vertex contributes exactly two oriented edges in a given colour. -/
theorem from_count {n : ℕ} (hn : 0 < n) (X : Finset (Host n)) (d : Fin n) :
    (edges (nd n hn) X univ d).card = 2*X.card := by
  let E := edges (nd n hn) X univ d
  have h (u : Host n) (hu : u ∈ X) : E.filter (fun e => e.1=u) = (neighbours (nd n hn) u d).image (fun y => (u,y)) := by
    ext e
    obtain ⟨v,y⟩ := e
    simp [E,edges,neighbours,eq_comm]
    grind
  have fibre (u : Host n) (hu : u ∈ X) : (E.filter (fun e => e.1=u)).card = 2 := by
    rw [h u hu,card_image_of_injective _ (show Function.Injective (fun y : Host n => (u,y)) from fun _ _ h => congrArg Prod.snd h),nd_two]
  have count := card_eq_sum_card_fiberwise (s:=E) (t:=X) (f:=Prod.fst)
    (fun _ he => (mem_product.mp (mem_filter.mp he).1).1)
  exact count.trans (by rw [sum_congr rfl fibre]; simp [Nat.mul_comm])

theorem edges_count {n : ℕ} (hn : 0 < n) (d : Fin n) : (edges (nd n hn) univ univ d).card = 2*(2*n+1) := by
  simpa using from_count hn univ d

/-- An independent thinning on the source side of an arbitrary edge set also
has a quantitative upper tail. The source set can be fixed after exposing
the active union, before drawing the thinning mask. -/
theorem left_tail {n : ℕ} (hn : 0 < n) (X Z : Finset (Host n)) (d : Fin n) (p t x : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t4 : t*4 ≤ 1) :
    prob (bitMass p) (fun w => x ≤ |((edges (nd n hn) (X ∩ bitSet w) Z d).card:ℝ) -
      p*(edges (nd n hn) X Z d).card|) ≤ 2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x) := by
  let E := edges (nd n hn) X Z d
  let a (u : Host n) := (E.filter (fun e => e.1=u)).card
  have cap (i) : a i ≤ 4 := by
    apply le_trans (card_le_card ?_) (edge_load _ (nd_symm hn) (nd_two hn) X Z d i)
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,.inl (mem_filter.mp he).2⟩
  have sum (U : Finset (Host n)) : ∑ i ∈ U, a i = (edges (nd n hn) (X ∩ U) Z d).card := by
    dsimp only [a]; rw [sum_card_fiberwise_eq_card_filter]
    congr 1; ext e; simp only [E,edges,mem_filter,mem_product,mem_inter]; tauto
  simpa only [sum,inter_univ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    KotzigRepleteSampling.weighted_tail a cap p t x p0 p1 t0 t4

end KotzigInducedEdgeTail
