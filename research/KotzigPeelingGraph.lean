import research.KotzigLeafPeeling

/-! # Graph structure of a leaf-peeling step -/
namespace KotzigPeelingGraph
open Finset SimpleGraph KotzigLeafPeeling KotzigCoreLeaves
variable {A : Type*} [DecidableEq A] {G : SimpleGraph A} {S Q : Finset A}

/-- Reversing a batch of leaves is a star attachment at the prescribed parents. -/
theorem attach_any (sub : Q ⊆ S) (parent : Q → (S \ Q : Finset A)) (leaf : ∀ x : Q, At G S x.val (parent x).val) :
    ∃ e : ((S \ Q : Finset A) ⊕ Q) ≃ S,
      (∀ x, (e (.inl x)).val=x.val) ∧ (∀ x, (e (.inr x)).val=x.val) ∧
      ∀ a b, G.Adj (e a).val (e b).val ↔ Attached (fun x y : (S \ Q : Finset A) => G.Adj x.val y.val) parent a b := by
  classical
  let join : (S \ Q : Finset A) ⊕ Q → S := Sum.elim (fun x => ⟨x.val,(mem_sdiff.mp x.property).1⟩)
    (fun x => ⟨x.val,sub x.property⟩)
  let split (x : S) : (S \ Q : Finset A) ⊕ Q := if found : x.val ∈ Q then .inr ⟨x.val,found⟩
    else .inl ⟨x.val,mem_sdiff.mpr ⟨x.property,found⟩⟩
  let e : ((S \ Q : Finset A) ⊕ Q) ≃ S := ⟨join,split,by
    intro z; cases z with
    | inl a => simp [split,join,(mem_sdiff.mp a.property).2]
    | inr a => simp [split,join,a.property],by
    intro z; dsimp [split]; split <;> rfl⟩
  refine ⟨e,fun _ => rfl,fun _ => rfl,fun a b => ⟨?_,?_⟩⟩
  · cases a with
    | inl a =>
      cases b with
      | inl b => exact fun h => Attached.core h
      | inr b =>
        intro edge
        have eq : a=parent b := Subtype.ext ((leaf b).2.2.2 _ (mem_sdiff.mp a.property).1 edge.symm)
        exact eq ▸ Attached.leaf b
    | inr a =>
      cases b with
      | inl b =>
        intro edge
        have eq : b=parent a := Subtype.ext ((leaf a).2.2.2 _ (mem_sdiff.mp b.property).1 edge)
        exact eq ▸ Attached.reverse a
      | inr b =>
        intro edge
        have eq := (leaf a).2.2.2 _ (sub b.property) edge
        exact ((mem_sdiff.mp (parent a).property).2 (eq ▸ b.property)).elim
  · intro edge
    cases edge with
    | core r => exact r
    | leaf j => exact (leaf j).2.2.1.symm
    | reverse j => exact (leaf j).2.2.1

/-- Reversing a recorded step is exactly a leaf matching on the induced
graph, with the natural identifications of old and new vertices. -/
theorem attached (h : Batch G S Q) :
    ∃ (parent : Q ↪ (S \ Q : Finset A)) (e : ((S \ Q : Finset A) ⊕ Q) ≃ S),
      (∀ x, (e (.inl x)).val=x.val) ∧ (∀ x, (e (.inr x)).val=x.val) ∧
      ∀ a b, G.Adj (e a).val (e b).val ↔ Attached (fun x y : (S \ Q : Finset A) => G.Adj x.val y.val) parent a b := by
  obtain ⟨sub,f,inside,leaf⟩ := h
  let parent : Q ↪ (S \ Q : Finset A) := ⟨fun x => ⟨f x,inside x⟩,fun _ _ eq => f.injective (congrArg Subtype.val eq)⟩
  exact ⟨parent,attach_any sub parent leaf⟩

private theorem map_reach {U V : Type*} {K : SimpleGraph U} {H : SimpleGraph V} (f : U → V)
    (adj : ∀ a b, K.Adj a b → f a=f b ∨ H.Adj (f a) (f b)) {a b} (w : K.Walk a b) : H.Reachable (f a) (f b) := by
  induction w with
  | nil => exact .rfl
  | cons link _ ih =>
    rcases adj _ _ link with eq|edge
    · exact eq ▸ ih
    · exact edge.reachable.trans ih

/-- A batch can be removed without disconnecting the residual induced
graph. The same conclusion applies when the batch is empty. -/
theorem connected_any (sub : Q ⊆ S) (parent : Q → (S \ Q : Finset A)) (leaf : ∀ x : Q, At G S x.val (parent x).val) (original : (G.induce (S : Set A)).Connected) :
    (G.induce ((S \ Q : Finset A) : Set A)).Connected := by
  classical
  obtain ⟨e,left,right,adj⟩ := attach_any sub parent leaf
  let project : ((S \ Q : Finset A) ⊕ Q) → (S \ Q : Finset A) := Sum.elim id parent
  let f (a : S) := project (e.symm a)
  have fixed (a : (S \ Q : Finset A)) : f (e (.inl a))=a := by simp [f,project]
  have lift (a b : S) (edge : (G.induce (S : Set A)).Adj a b) :
      f a=f b ∨ (G.induce ((S \ Q : Finset A) : Set A)).Adj (f a) (f b) := by
    obtain ⟨x,rfl⟩ := e.surjective a; obtain ⟨y,rfl⟩ := e.surjective b
    have link := (adj x y).mp edge
    cases link with
    | core r => exact .inr (by simpa [f,project] using r)
    | leaf _ => exact .inl (by simp [f,project])
    | reverse _ => exact .inl (by simp [f,project])
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_,original.nonempty.map f⟩
  obtain ⟨w⟩ := original.preconnected (e (.inl a)) (e (.inl b))
  simpa only [fixed] using map_reach f lift w

theorem connected (h : Batch G S Q) (old : (G.induce (S : Set A)).Connected) :
    (G.induce ((S \ Q : Finset A) : Set A)).Connected := by
  obtain ⟨sub,f,inside,leaf⟩ := h
  exact connected_any sub (fun x => ⟨f x,inside x⟩) leaf old

theorem residual_connected {keep R : Finset A} {k : ℕ} (chain : Restores G keep k R S)
    (old : (G.induce (S : Set A)).Connected) : (G.induce (R : Set A)).Connected := by
  induction chain with
  | nil => exact old
  | step _ batch _ ih => exact ih (connected batch old)

end KotzigPeelingGraph

