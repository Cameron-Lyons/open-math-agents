import research.KotzigNibbleStep

/-! # Finite iteration of the rainbow matching nibble

The index counts rounds remaining. With m rounds, start at index m, make
the transitions m → m-1 → ... → 0, then leave the small final source class
unmatched. Every condition on the schedule involves only scalar parameters.
-/
namespace KotzigNibbleIteration
open Finset KotzigHypergraphRound KotzigNibbleStep
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

structure State where
  cap : ℕ
  low : ℕ
  sources : ℝ

structure Rates where
  s : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  t : ℝ

/-- Scalar requirements for one transition. -/
structure Admissible (vertices k : ℕ) (old new : State) (r : Rates) : Prop where
  s0 : 0 ≤ r.s
  s1 : r.s ≤ 1
  z0 : 0 < r.z
  a0 : 0 < r.a
  b0 : 0 < r.b
  t0 : 0 < r.t
  ordered : old.low ≤ old.cap
  budget : old.sources*(((old.cap:ℝ)-old.low)*(1-r.s)+3*(old.cap:ℝ)^2*(1-r.s)^2)/r.a +
    vertices*((1-r.s)*(3*k)*(old.cap*(2*old.cap:ℝ))/r.z^2)/r.b +
    (1-r.s)*3*(old.sources*old.cap)/r.t^2 < 1
  upper : (old.cap:ℝ)*r.s^(2*old.cap)+(r.z+(1-r.s)*(3*k)*old.cap) ≤ new.cap
  lower : (new.low:ℝ)+(r.z+(1-r.s)*(3*k)*old.cap)+r.b*k ≤ old.low*r.s^(2*old.cap)
  size : old.sources*r.s^old.cap+r.t ≤ new.sources

omit [DecidableEq I] in
private theorem vertices_mono {P Q : Finset I} (ends : I → Finset V) (pq : P ⊆ Q) :
    P.biUnion ends ⊆ Q.biUnion ends := by
  intro v hv
  obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i,pq hi,vi⟩

/-- A matching misses at most the final source cap plus the sum of the
per-round waste allowances. Each step uses the same input codegree limit. -/
theorem iterate [Fintype V] [Fintype I] (ends : I → Finset V) (k : ℕ)
    (st : ℕ → State) (rate : ℕ → Rates) (m : ℕ)
    (valid : ∀ j < m, Admissible (Fintype.card V) k (st (j+1)) (st j) (rate j))
    (E : Finset I) (X : Finset V) (three : ∀ i ∈ E, (ends i).card = 3)
    (cap : ∀ v, (incident E ends v).card ≤ (st m).cap)
    (thin : ∀ x v, x ≠ v → (incident E ends x ∩ incident E ends v).card ≤ k)
    (minDeg : ∀ x ∈ X, (st m).low ≤ (incident E ends x).card)
    (size : (X.card:ℝ) ≤ (st m).sources) :
    ∃ M ⊆ E, (M : Set I).PairwiseDisjoint ends ∧
      ((X \ M.biUnion ends).card:ℝ) ≤ (st 0).sources + ∑ j ∈ range m, ((rate j).a+(rate j).b) := by
  classical
  induction m generalizing E X with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,by simpa using size⟩
  | succ m ih =>
    let r := rate m
    let old := st (m+1)
    let new := st m
    have h : Admissible (Fintype.card V) k old new r := valid m (by omega)
    have fit : X.card*(((old.cap:ℝ)-old.low)*(1-r.s)+3*(old.cap:ℝ)^2*(1-r.s)^2)/r.a +
        Fintype.card V*((1-r.s)*(3*k)*(old.cap*(2*old.cap:ℝ))/r.z^2)/r.b +
        (1-r.s)*3*(X.card*old.cap)/r.t^2 < 1 := by
      apply lt_of_le_of_lt _ h.budget
      have sign : 0 ≤ (old.cap:ℝ)-old.low := sub_nonneg.mpr (Nat.cast_le.mpr h.ordered)
      have sp := sub_nonneg.mpr h.s1
      change (X.card:ℝ) ≤ old.sources at size
      gcongr
      exact h.a0.le
    obtain ⟨z⟩ := step E ends X old.cap k old.low new.cap new.low three cap thin minDeg
      r.s r.z r.a r.b r.t h.s0 h.s1 h.z0 h.a0 h.b0 h.t0 fit h.upper h.lower
    have small : (z.nextSources.card:ℝ) ≤ new.sources := z.size.trans ((add_le_add_left
      (mul_le_mul_of_nonneg_right size (pow_nonneg h.s0 _)) _).trans h.size)
    obtain ⟨N,nSub,nMatch,nLoss⟩ := ih (fun j hj => valid j (by omega)) z.nextEdges z.nextSources
      (fun i hi => three i (z.nextSub hi)) z.upper (fun u v ne =>
        (card_le_card (inter_subset_inter (filter_subset_filter _ z.nextSub) (filter_subset_filter _ z.nextSub))).trans (thin u v ne))
      z.lower small
    have cross := z.separate.mono_right (vertices_mono ends nSub)
    have sep {i j} (a : i ∈ z.matching) (b : j ∈ N) : Disjoint (ends i) (ends j) :=
      cross.mono (fun _ h => mem_biUnion.mpr ⟨i,a,h⟩) (fun _ h => mem_biUnion.mpr ⟨j,b,h⟩)
    refine ⟨z.matching ∪ N,union_subset z.fromEdges (nSub.trans z.nextSub),?_,?_⟩
    · intro i hi j hj ne
      rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
      · exact z.pairwise a b ne
      · exact sep a b
      · exact (sep b a).symm
      · exact nMatch a b ne
    · have incl : X \ (z.matching ∪ N).biUnion ends ⊆
          (X \ (z.matching.biUnion ends ∪ z.nextSources)) ∪ (z.nextSources \ N.biUnion ends) := by
        intro x hx
        simp only [union_biUnion,mem_sdiff,mem_union] at hx ⊢
        tauto
      have add := (card_le_card incl).trans (card_union_le _ _)
      have total : ((X \ (z.matching ∪ N).biUnion ends).card:ℝ) ≤
          (X \ (z.matching.biUnion ends ∪ z.nextSources)).card+(z.nextSources \ N.biUnion ends).card := by exact_mod_cast add
      rw [sum_range_succ]
      have w := z.uncovered
      dsimp [r] at w
      linarith

end KotzigNibbleIteration
