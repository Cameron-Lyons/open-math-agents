import research.KotzigPeelingGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Removing large stars at the end of leaf peeling
The remaining tree has few leaves. Designated vertices never have to be
deleted. Each removed star has an explicit centre and at least d leaves. -/
namespace KotzigStarPruning
open Finset SimpleGraph KotzigLeafPeeling KotzigPeelingGraph
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

noncomputable def arms (S keep : Finset A) (v : A) := by
  classical exact S.filter (fun x => x ∉ keep ∧ At G S x v)
noncomputable def hubs (S keep : Finset A) (d : ℕ) := by
  classical exact (centers G S keep).filter (fun v => d ≤ (arms G S keep v).card)
noncomputable def cut (S keep : Finset A) (d : ℕ) :=
  (hubs G S keep d).biUnion (arms G S keep)
noncomputable def leaves (S : Finset A) := by
  classical exact S.filter (fun x => ∃ v, At G S x v)

private theorem stay {B : Type*} {H : SimpleGraph B} (P : B → Prop) (closed : ∀ a b, P a → H.Adj a b → P b)
    {a b} (w : H.Walk a b) (first : P a) : P b := by
  induction w with
  | nil => exact first
  | cons e _ ih => exact ih (closed _ _ first e)

omit [Fintype A] in
private theorem parent_not_leaf {S : Finset A} (con : (G.induce (S : Set A)).Connected) (size : 2 < S.card)
    {x y} (h : At G S x y) : ¬∃ z, At G S y z := by
  rintro ⟨z,hz⟩
  have ez := hz.2.2.2 x h.1 h.2.2.1.symm
  subst z
  have close (a b : S) (ha : a.val=x ∨ a.val=y) (e : (G.induce (S : Set A)).Adj a b) : b.val=x ∨ b.val=y := by
    change G.Adj a.val b.val at e
    rcases ha with eq|eq <;> rw [eq] at e
    · exact .inr (h.2.2.2 _ b.property e)
    · exact .inl (hz.2.2.2 _ b.property e)
  have sub : S ⊆ {x,y} := by
    intro a ha
    obtain ⟨w⟩ := con.preconnected ⟨x,h.1⟩ ⟨a,ha⟩
    have endpt := stay (fun b : S => b.val=x ∨ b.val=y) close w (.inl rfl)
    simpa using endpt
  have small := (card_le_card sub).trans (card_le_two ..)
  omega

omit [Fintype A] in
private theorem arm {S keep : Finset A} {x v : A} (h : x ∈ arms G S keep v) : x ∉ keep ∧ At G S x v := by classical exact (mem_filter.mp h).2

private theorem hub {S keep : Finset A} {d : ℕ} {v} (h : v ∈ hubs G S keep d) :
    v ∈ centers G S keep ∧ d ≤ (arms G S keep v).card := by classical exact mem_filter.mp h

theorem remove (S keep : Finset A) (d : ℕ) :
    let B := hubs G S keep d
    let Q := cut G S keep d
    Q ⊆ S ∧ Disjoint keep Q ∧ B ⊆ S \ Q ∧
    (∀ v ∈ B, d ≤ (arms G S keep v).card) ∧
    (B : Set A).PairwiseDisjoint (arms G S keep) ∧
    ∃ parent : Q → (S \ Q : Finset A), (∀ x, (parent x).val ∈ B) ∧ ∀ x, At G S x.val (parent x).val := by
  classical
  let B := hubs G S keep d
  let Q := cut G S keep d
  have witness (x : Q) : ∃ v ∈ B, x.val ∈ arms G S keep v := mem_biUnion.mp x.property
  have keepH (v) (hv : v ∈ B) : v ∈ S \ Q := by
    obtain ⟨sv,no,_⟩ := mem_filter.mp (hub G hv).1
    refine mem_sdiff.mpr ⟨sv,?_⟩
    intro out; obtain ⟨w,_,hw⟩ := mem_biUnion.mp out
    exact no ⟨w,(arm G hw).2⟩
  choose parent hv hw using witness
  refine ⟨?_,?_,fun _ h => keepH _ h,fun _ h => (hub G h).2,?_,fun x => ⟨parent x,keepH _ (hv x)⟩,
    hv,fun x => (arm G (hw x)).2⟩
  · intro x h; obtain ⟨_,_,mem⟩ := mem_biUnion.mp h; exact (arm G mem).2.1
  · apply Finset.disjoint_left.mpr; rintro x keepX h; obtain ⟨_,_,mem⟩ := mem_biUnion.mp h; exact (arm G mem).1 keepX
  · intro u _ v _ ne; apply Finset.disjoint_left.mpr; intro x xu xv
    exact ne ((arm G xv).2.2.2.2 _ (arm G xu).2.2.1 (arm G xu).2.2.2.1)

/-- Explicit bound on leaves of the residual tree. The exempt set can be
chosen before any of the peels and may contain leaves or centres. -/
theorem few_outside (S keep : Finset A) (d : ℕ) (con : (G.induce (S : Set A)).Connected) (size : 2 < S.card) :
    let H := S \ cut G S keep d
    (G.induce (H : Set A)).Connected ∧ (leaves G H \ keep).card ≤ (d+1)*(centers G S keep).card := by
  classical
  let Q := cut G S keep d
  let H := S \ Q
  let B := hubs G S keep d
  let T := centers G S keep
  obtain ⟨qs,_,bv,_,_,parent,pb,pa⟩ := remove G S keep d
  have conH := connected_any qs parent pa con
  let small := T \ B
  have sub : leaves G H \ keep ⊆ B ∪ small.biUnion (arms G S keep) := by
    intro x hx
    obtain ⟨leaf,exempt⟩ := mem_sdiff.mp hx
    obtain ⟨_,y,h⟩ := by classical exact mem_filter.mp leaf
    by_cases center : x ∈ B
    · exact mem_union_left _ center
    have xs := (mem_sdiff.mp h.1).1
    have ys := (mem_sdiff.mp h.2.1).1
    have original : At G S x y := by
      refine ⟨xs,ys,h.2.2.1,?_⟩
      intro z zs edge
      by_cases zq : z ∈ Q
      · let a : Q := ⟨z,zq⟩
        have eq : x=(parent a).val := (pa a).2.2.2 _ xs edge.symm
        exact (center (eq ▸ pb a)).elim
      · exact h.2.2.2 _ (mem_sdiff.mpr ⟨zs,zq⟩) edge
    have valid : x ∈ arms G S keep y := mem_filter.mpr ⟨xs,exempt,original⟩
    have par : y ∈ T := mem_filter.mpr ⟨ys,parent_not_leaf G con size original,x,exempt,original⟩
    have yfree : y ∉ B := fun high => (mem_sdiff.mp h.1).2 (mem_biUnion.mpr ⟨y,high,valid⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨par,yfree⟩,valid⟩)
  have tiny (v) (vs : v ∈ small) : (arms G S keep v).card ≤ d := by
    obtain ⟨vt,no⟩ := mem_sdiff.mp vs
    by_contra! big; exact no (mem_filter.mpr ⟨vt,big.le⟩)
  have sum : (small.biUnion (arms G S keep)).card ≤ T.card*d := by
    apply (card_biUnion_le ..).trans
    apply (sum_le_sum (fun v h => tiny v h)).trans
    simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right d (card_le_card sdiff_subset)
  have bh : B.card ≤ T.card := card_le_card (filter_subset ..)
  have est := (card_le_card sub).trans (card_union_le ..)
  refine ⟨conH,?_⟩
  change (leaves G H \ keep).card ≤ (d+1)*T.card
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d]; omega

/-- Total leaves, including the protected ones. -/
theorem few (S keep : Finset A) (d : ℕ) (con : (G.induce (S : Set A)).Connected) (size : 2 < S.card) :
    let H := S \ cut G S keep d
    (G.induce (H : Set A)).Connected ∧ (leaves G H).card ≤ keep.card+(d+1)*(centers G S keep).card := by
  classical
  obtain ⟨connected,bound⟩ := few_outside G S keep d con size
  refine ⟨connected,?_⟩
  have total := card_sdiff_add_card_inter (leaves G (S \ cut G S keep d)) keep
  have inside := card_le_card (inter_subset_right (s₁ := leaves G (S \ cut G S keep d)) (s₂ := keep))
  omega

end KotzigStarPruning

