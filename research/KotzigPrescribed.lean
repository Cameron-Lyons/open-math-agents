import research.KotzigDistributive

/-! # Nearly covering prescribed colours in a replete random pair
Finite deterministic counting step for MPS Lemma 3.21. An upper discrepancy
estimate for all but a small exceptional set forces almost every prescribed
colour to have enough edges for simultaneous greedy selection.
-/
namespace KotzigPrescribed
open Finset KotzigRandomSwitcher KotzigDistributive
variable {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]

omit [Fintype V] in
private theorem total (colour : V → V → K) (U Z : Finset V) (dis : Disjoint U Z) :
    ∑ d : K, (edges colour U Z d).card = U.card*Z.card := by
  have eq (d : K) : edges colour U Z d = (U ×ˢ Z).filter (fun e => colour e.1 e.2 = d) := by
    ext e
    simp only [edges,mem_filter]
    constructor
    · exact fun ⟨h,_,c⟩ => ⟨h,c⟩
    · rintro ⟨h,c⟩
      obtain ⟨u,z⟩ := mem_product.mp h
      exact ⟨h,fun e' => disjoint_left.mp dis u (e' ▸ z),c⟩
  simp_rw [eq]
  simpa using sum_card_fiberwise_eq_card_filter (U ×ˢ Z) (univ : Finset K) (fun e => colour e.1 e.2)

omit [Fintype K] in
private theorem per_colour (colour : V → V → K) (two : ∀ x d, (neighbours colour x d).card = 2)
    (U Z : Finset V) (d : K) : (edges colour U Z d).card ≤ U.card*2 := by
  let incident (u : V) := (neighbours colour u d).image (fun v => (u,v))
  have sub : edges colour U Z d ⊆ U.biUnion incident := by
    rintro ⟨u,v⟩ he
    obtain ⟨uz,ne,c⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨u,(mem_product.mp uz).1,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne.symm,c⟩)⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun u _ => card_image_le.trans (two u d).le))

/-- Select every sufficiently abundant requested colour. The deficit inequality
converts the usual uniform upper bound into a bound on the number omitted. -/
theorem prescribed (colour : V → V → K) (sym : ∀ u v, colour u v = colour v u)
    (two : ∀ x d, (neighbours colour x d).card = 2) (U Z : Finset V) (dis : Disjoint U Z)
    (C E : Finset K) (upper : ℕ) (gap : 8*C.card ≤ upper)
    (regular : ∀ d ∉ E, (edges colour U Z d).card ≤ upper) :
    ∃ (G : Finset K) (S T : Finset V) (M : Finset (V × V)),
      G ⊆ C ∧ S ⊆ U ∧ T ⊆ Z ∧ Disjoint S T ∧ Covers colour M S T G ∧
      U.card*Z.card + (upper-8*C.card)*(C.card-G.card) ≤ Fintype.card K*upper + E.card*(U.card*2) := by
  classical
  let B := C.filter (fun d => (edges colour U Z d).card ≤ 8*C.card)
  let G := C \ B
  have gs : G.card ≤ C.card := card_le_card sdiff_subset
  have abundance (d) (hd : d ∈ G) : 8*C.card < (edges colour U Z d).card := by
    obtain ⟨cd,nb⟩ := mem_sdiff.mp hd
    exact Nat.lt_of_not_ge (fun h => nb (mem_filter.mpr ⟨cd,h⟩))
  obtain ⟨S,T,M,cov,_,src,tgt,sep,_⟩ := greedy colour sym two U Z ∅ G
    (fun d hd => lt_of_le_of_lt (by simp; omega) (abundance d hd))
  refine ⟨G,S,T,M,sdiff_subset,src,tgt,sep,cov,?_⟩
  have one (d : K) : (edges colour U Z d).card + (if d ∈ B then upper-8*C.card else 0) ≤
      upper + (if d ∈ E then U.card*2 else 0) := by
    by_cases b : d ∈ B
    · have bound := (mem_filter.mp b).2
      rw [if_pos b]; split <;> omega
    · rw [if_neg b,add_zero]
      by_cases e : d ∈ E
      · rw [if_pos e]; exact (per_colour colour two U Z d).trans (Nat.le_add_left _ _)
      · simpa [e] using regular d e
  have sum := sum_le_sum (s:=univ) (fun d _ => one d)
  have size : C.card-G.card = B.card := by
    have h := card_sdiff_add_card_eq_card (show B ⊆ C from filter_subset _ _)
    change G.card + B.card = C.card at h
    omega
  rw [size,Nat.mul_comm (upper-8*C.card)]
  simpa [sum_add_distrib,sum_ite,total colour U Z dis] using sum

end KotzigPrescribed
