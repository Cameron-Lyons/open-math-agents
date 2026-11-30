import research.KotzigPeelingGraph
import research.KotzigPerfectMatching
import research.KotzigTreeSplitting

/-! # Extending embeddings on the actual induced vertex sets
The tree decomposition records subsets of the original vertex type.
These lemmas transport the existing sum-type extension results back to
those subsets, preserving old vertex images and resource bounds. -/
namespace KotzigInducedEmbedding
open Finset SimpleGraph KotzigLeafPeeling KotzigCoreLeaves KotzigPerfectMatching
open KotzigCyclicPrescribed KotzigExactRequest KotzigFinishingLaw KotzigRandomSwitcher

theorem transport {I J V C : Type*} (e : I ≃ J) (f : I ↪ V)
    (colour : V → V → C) (R : I → I → Prop) (S : J → J → Prop)
    (adj : ∀ a b, S (e a) (e b) ↔ R a b) (old : Rainbow colour f R) :
    Rainbow colour (e.symm.toEmbedding.trans f) S := by
  intro u v x y uv xy same
  have first : R (e.symm u) (e.symm v) := (adj _ _).mp (by simpa using uv)
  have second : R (e.symm x) (e.symm y) := (adj _ _).mp (by simpa using xy)
  rcases old first second same with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨e.symm.injective a,e.symm.injective b⟩
  · exact .inr ⟨e.symm.injective a,e.symm.injective b⟩

theorem matching {A : Type*} [DecidableEq A] (G : SimpleGraph A) (S Q : Finset A)
    (batch : Batch G S Q) {n : ℕ} (hn : 0 < n)
    (f : (S \ Q : Finset A) ↪ Host n)
    (V₀ V : Finset (Host n)) (C₀ D : Finset (Fin n))
    (old : Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
    (pos : ∀ a, f a ∈ V₀) (palette : ∀ a b, G.Adj a.val b.val → nd n hn (f a) (f b) ∈ C₀)
    (freshV : Disjoint V₀ V) (freshC : Disjoint C₀ D) (ready : Perfect hn V D Q.card) :
    ∃ g : S ↪ Host n,
      (∀ a : (S \ Q : Finset A), g ⟨a.val,(mem_sdiff.mp a.property).1⟩=f a) ∧
      Rainbow (nd n hn) g (fun a b => G.Adj a.val b.val) ∧
      (∀ a, g a ∈ V₀ ∪ V) ∧
      ∀ a b, G.Adj a.val b.val → nd n hn (g a) (g b) ∈ C₀ ∪ D := by
  classical
  obtain ⟨parent,e,left,right,adj⟩ := KotzigPeelingGraph.attached batch
  let anchor := parent.trans f
  have clean : Disjoint (univ.image f) V := by
    apply Finset.disjoint_left.mpr
    intro x hx xv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact Finset.disjoint_left.mp freshV (pos a) xv
  have anchor_clean : Disjoint (univ.image anchor) V := by
    apply clean.mono_left
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ (parent a))
  obtain ⟨M,C,cd,covers⟩ := ready (univ.image anchor) anchor_clean
    (by simp [anchor,card_image_of_injective _ anchor.injective])
  obtain ⟨h,base,rain,loc,col⟩ := extend_with_resources (nd n hn) (nd_symm hn) f parent
    (fun a b => G.Adj a.val b.val) old V C clean
    (fun a b edge hc => Finset.disjoint_left.mp freshC (palette a b edge) (cd hc)) covers
  let g := e.symm.toEmbedding.trans h
  have mapped (z) : g (e z)=h z := by simp [g]
  have transferred : Rainbow (nd n hn) g (fun a b : S => G.Adj a.val b.val) :=
    transport e h (nd n hn) (Attached (fun a b => G.Adj a.val b.val) parent)
      (fun a b : S => G.Adj a.val b.val) adj rain
  refine ⟨g,?_,transferred,?_,?_⟩
  · intro a
    have same : e (.inl a)=⟨a.val,(mem_sdiff.mp a.property).1⟩ := Subtype.ext (left a)
    rw [← same,mapped,base]
  · intro a
    obtain ⟨z,rfl⟩ := e.surjective a
    rw [mapped]
    cases z with
    | inl a => rw [base]; exact mem_union_left _ (pos a)
    | inr x => exact mem_union_right _ (loc x)
  · intro a b edge
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [mapped,mapped]
    cases (adj x y).mp edge with
    | core link => rw [base,base]; exact mem_union_left _ (palette _ _ link)
    | leaf z => exact mem_union_right _ (cd (col z))
    | reverse z => rw [nd_symm hn]; exact mem_union_right _ (cd (col z))

theorem paths {A : Type*} [DecidableEq A] (G : SimpleGraph A) (R S : Finset A)
    {b n : ℕ} (step : KotzigTreeSplitting.AddsPaths G b R S) (hn : 0 < n)
    (f : R ↪ Host n) (V₀ : Finset (Host n)) (C₀ : Finset (Fin n))
    (old : Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
    (pos : ∀ a, f a ∈ V₀) (palette : ∀ a b, G.Adj a.val b.val → nd n hn (f a) (f b) ∈ C₀)
    (w : KotzigExactRequest.Field n) (k : ℕ)
    (ready : KotzigShortConnections.Robust hn (KotzigReservoir.bitSet w) k) (budget : 7*b ≤ k)
    (freshV : Disjoint V₀ (KotzigExactRequest.verts w))
    (freshC : Disjoint C₀ (KotzigCoupling.rainbowPool w)) :
    ∃ g : S ↪ Host n,
      (∀ a : R, ∀ ha : a.val ∈ S, g ⟨a.val,ha⟩=f a) ∧
      Rainbow (nd n hn) g (fun a b => G.Adj a.val b.val) ∧
      (∀ a, g a ∈ V₀ ∪ KotzigExactRequest.verts w) ∧
      ∀ a b, G.Adj a.val b.val → nd n hn (g a) (g b) ∈ C₀ ∪ KotzigCoupling.rainbowPool w := by
  classical
  obtain ⟨u,v,e,fixed,disjoint,adj⟩ := step
  have ne (i) : u i ≠ v i := by
    intro same
    have eq := @disjoint (i,false) (i,true) (by simpa using same)
    have impossible := congrArg Prod.snd eq
    contradiction
  obtain ⟨h,base,loc,rain,col⟩ := KotzigPathExtension.extend hn f _ old u v ne w k ready budget
    (fun a => Finset.disjoint_left.mp freshV (pos a))
    (fun a b edge => Finset.disjoint_left.mp freshC (palette a b edge))
  let g := e.symm.toEmbedding.trans h
  have mapped (z) : g (e z)=h z := by simp [g]
  have transferred : Rainbow (nd n hn) g (fun a b : S => G.Adj a.val b.val) :=
    transport e h (nd n hn) (KotzigPathExtension.Joined (fun a b => G.Adj a.val b.val) u v)
      (fun a b : S => G.Adj a.val b.val) adj rain
  refine ⟨g,?_,transferred,?_,?_⟩
  · intro a ha
    have same : e (.inl a)=⟨a.val,ha⟩ := Subtype.ext (fixed a)
    rw [← same,mapped,base]
  · intro a
    obtain ⟨z,rfl⟩ := e.surjective a
    rw [mapped]
    cases z with
    | inl a => rw [base]; exact mem_union_left _ (pos a)
    | inr x => exact mem_union_right _ (loc x)
  · intro a b edge
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [mapped,mapped]
    rcases (adj x y).mp edge with ⟨a,b,link,rfl,rfl⟩|⟨i,s,eq|eq⟩
    · rw [base,base]; exact mem_union_left _ (palette _ _ link)
    · have first := congrArg Prod.fst eq
      have second := congrArg Prod.snd eq
      change x=_ at first; change y=_ at second
      rw [first,second]
      exact mem_union_right _ (col i s)
    · have first := congrArg Prod.fst eq
      have second := congrArg Prod.snd eq
      change y=_ at first; change x=_ at second
      rw [first,second,nd_symm hn]
      exact mem_union_right _ (col i s)

end KotzigInducedEmbedding
