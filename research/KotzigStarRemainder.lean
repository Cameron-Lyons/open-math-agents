import research.KotzigStarStep
import research.KotzigProtectedBoundary

/-! # Counting added star leaves that are not leaves of the whole forest
The intermediate forest need not be connected. The bound therefore retains
an additive core-size allowance, which can be absorbed by the density budget.
-/
namespace KotzigStarRemainder
open Finset SimpleGraph KotzigLeafPeeling KotzigStarStep

open Classical in
theorem nonleaf_bound {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (R S : Finset A) (d : ℕ) (step : AddsStars G d R S) :
    ((S \ R).filter (fun x => G.degree x ≠ 1)).card ≤
      Fintype.card A-S.card+R.card := by
  classical
  obtain ⟨Q,qs,rfl,parent,leaf,_⟩ := step
  rw [Finset.sdiff_sdiff_eq_self qs]
  have independent (x y : Q) : ¬G.Adj x.val y.val := by
    intro edge
    have eq := (leaf x).2.2.2 y.val (qs y.property) edge
    exact (mem_sdiff.mp (parent x).property).2 (eq ▸ y.property)
  have empty : G.induce (Q : Set A)=⊥ := by
    ext x y
    exact iff_false_intro (independent x y)
  have partition := KotzigProtectedBoundary.induced_edge_partition G Q
  have noEdges : (G.induce (Q : Set A)).edgeFinset.card=0 := by
    simp [empty]
  rw [noEdges,Nat.add_zero] at partition
  have edges := KotzigProtectedBoundary.card_connectedComponent_add_card_edgeFinset G forest
  have positive (x : A) (hx : x ∈ Q) : 0 < G.degree x := by
    rw [← G.card_neighborFinset_eq_degree,card_pos]
    exact ⟨(parent ⟨x,hx⟩).val,by simpa using (leaf ⟨x,hx⟩).2.2.1⟩
  have lower : Q.card+(Q.filter (fun x => G.degree x ≠ 1)).card ≤ ∑ x ∈ Q, G.degree x := by
    calc
      _ = ∑ x ∈ Q, (1+(if G.degree x ≠ 1 then 1 else 0)) := by
        simp [sum_add_distrib,card_filter]
      _ ≤ _ := sum_le_sum (fun x hx => by
        have := positive x hx
        split_ifs <;> omega)
  have count := card_sdiff_add_card_eq_card qs
  have size := card_le_univ S
  omega

/-- The same large-leaf-star pruning predicate as in the catalogue Case A. -/
noncomputable def retained {A : Type*} [Fintype A] (G : SimpleGraph A) (k : ℕ) : Finset A := by
  classical
  exact univ.filter (fun w => ¬(G.degree w=1 ∧ ∃ v, G.Adj v w ∧
    k ≤ (univ.filter (fun u => G.Adj v u ∧ G.degree u=1)).card))

/-- A version of the star-stage remainder estimate that also covers
disconnected intermediate forests. The extra core-size term is explicit. -/
theorem retained_bound {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (R S : Finset A) (d k : ℕ) (step : AddsStars G d R S) :
    (retained G k).card ≤ 2*(Fintype.card A-S.card)+(k+2)*R.card := by
  classical
  have badBound := nonleaf_bound G forest R S d step
  obtain ⟨Q,qs,rfl,parent,leaf,_⟩ := step
  rw [Finset.sdiff_sdiff_eq_self qs] at badBound
  let L (v : A) := univ.filter (fun u => G.Adj v u ∧ G.degree u=1)
  let small (v : A) := if k ≤ (L v).card then ∅ else L v
  let B := Q.filter (fun x => G.degree x ≠ 1)
  have cap (v : A) : (small v).card ≤ k := by
    dsimp only [small]
    split_ifs with h
    · simp
    · omega
  have total : ((S \ Q).biUnion small).card ≤ (S \ Q).card*k := by
    apply (card_biUnion_le ..).trans
    exact (sum_le_sum (fun v _ => cap v)).trans_eq (by simp)
  have cover : retained G k ⊆ (univ \ Q) ∪ B ∪ (S \ Q).biUnion small := by
    intro x hx
    by_cases xq : x ∈ Q
    · by_cases deg : G.degree x=1
      · let v := parent ⟨x,xq⟩
        have adj : G.Adj v.val x := (leaf ⟨x,xq⟩).2.2.1.symm
        have low : ¬k ≤ (L v.val).card := by
          intro high
          exact (mem_filter.mp hx).2 ⟨deg,v.val,adj,high⟩
        apply mem_union_right
        exact mem_biUnion.mpr ⟨v.val,v.property,by simp [small,low,L,adj,deg]⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨xq,deg⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,xq⟩))
  have bound := (card_le_card cover).trans (card_union_le ..)
  have first := card_union_le (univ \ Q) B
  have outside : (univ \ Q).card = Fintype.card A-Q.card := by
    rw [card_sdiff,inter_univ,card_univ]
  have count := card_sdiff_add_card_eq_card qs
  have size := card_le_univ S
  have qsize := card_le_univ Q
  dsimp only [B] at first bound
  rw [outside] at first
  rw [Nat.add_mul,Nat.mul_comm k] 
  omega

/-- The retained-core size forces enough space after the star stage.
All size and hierarchy assumptions are finite and explicit. -/
theorem density {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (R S : Finset A) (d k : ℕ) (step : AddsStars G d R S)
    (n ε p : ℝ) (n0 : 0 < n) (ε0 : 0 ≤ ε)
    (order : (Fintype.card A:ℝ) ≤ (1-ε)*n)
    (small : (d:ℝ)*R.card ≤ n) (hierarchy : (k:ℝ)+2 ≤ ε*d)
    (core : p*n ≤ (retained G k).card) : p+ε ≤ 2*(1-(S.card:ℝ)/n) := by
  have bound : ((retained G k).card:ℝ) ≤
      2*((Fintype.card A:ℝ)-S.card)+((k:ℝ)+2)*R.card := by
    have h := Nat.cast_le (α:=ℝ).mpr (retained_bound G forest R S d k step)
    push_cast [Nat.cast_sub (card_le_univ S)] at h
    exact h
  have room : ((k:ℝ)+2)*R.card ≤ ε*n := by
    have a := mul_le_mul_of_nonneg_right hierarchy (Nat.cast_nonneg (α:=ℝ) R.card)
    have b := mul_le_mul_of_nonneg_left small ε0
    nlinarith
  have product : (p+ε)*n ≤ 2*(n-S.card) := by nlinarith
  rw [show 2*(1-(S.card:ℝ)/n)=(2*(n-S.card))/n by field_simp]
  exact (le_div_iff₀ n0).mpr product

end KotzigStarRemainder
