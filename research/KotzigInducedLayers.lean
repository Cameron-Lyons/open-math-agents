import research.KotzigMatchingSchedule

/-! # Embedding a whole chain of induced leaf matchings
Every step keeps the old embedding fixed and uses only its own disjoint
vertex and colour reservoirs. The stages need not be connected. -/
namespace KotzigInducedLayers
open Finset SimpleGraph KotzigLeafPeeling KotzigCoreLeaves KotzigPerfectMatching
open KotzigCyclicPrescribed KotzigRandomSwitcher

theorem grow {A : Type*} [DecidableEq A] (G : SimpleGraph A) (T : ℕ → Finset A)
    (l : ℕ) (steps : ∀ i < l, T i ⊆ T (i+1) ∧ Batch G (T (i+1)) (T (i+1) \ T i))
    {n : ℕ} (hn : 0 < n) (f : T 0 ↪ Host n)
    (V₀ : Finset (Host n)) (C₀ : Finset (Fin n))
    (old : Rainbow (nd n hn) f (fun a b => G.Adj a.val b.val))
    (pos : ∀ a, f a ∈ V₀) (palette : ∀ a b, G.Adj a.val b.val → nd n hn (f a) (f b) ∈ C₀)
    (V : Fin l → Finset (Host n)) (C : Fin l → Finset (Fin n))
    (freshV : ∀ i, Disjoint V₀ (V i)) (freshC : ∀ i, Disjoint C₀ (C i))
    (vv : Pairwise (fun i j => Disjoint (V i) (V j)))
    (cc : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ready : ∀ i : Fin l, Perfect hn (V i) (C i) (T (i.val+1) \ T i.val).card) :
    ∀ k ≤ l, ∃ g : T k ↪ Host n,
      (∀ a : T 0, ∀ ha : a.val ∈ T k, g ⟨a.val,ha⟩=f a) ∧
      Rainbow (nd n hn) g (fun a b => G.Adj a.val b.val) ∧
      (∀ a, g a ∈ V₀ ∨ ∃ i : Fin l, i.val < k ∧ g a ∈ V i) ∧
      ∀ a b, G.Adj a.val b.val →
        nd n hn (g a) (g b) ∈ C₀ ∨ ∃ i : Fin l, i.val < k ∧ nd n hn (g a) (g b) ∈ C i := by
  classical
  have contained (j : ℕ) (jl : j ≤ l) : T 0 ⊆ T j := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => exact (ih (by omega)).trans (steps j (by omega)).1
  intro k
  induction k with
  | zero => exact fun _ => ⟨f,fun _ _ => rfl,old,fun a => .inl (pos a),fun a b e => .inl (palette a b e)⟩
  | succ k ih =>
    intro kl
    obtain ⟨g,fixed,rain,loc,col⟩ := ih (by omega)
    let i : Fin l := ⟨k,by omega⟩
    let before : Finset (Fin l) := univ.filter (fun j => j.val < k)
    let oldV := V₀ ∪ before.biUnion V
    let oldC := C₀ ∪ before.biUnion C
    have places (a) : g a ∈ oldV := by
      rcases loc a with h|⟨j,jk,h⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jk⟩,h⟩)
    have colours (a b) (edge : G.Adj a.val b.val) : nd n hn (g a) (g b) ∈ oldC := by
      rcases col a b edge with h|⟨j,jk,h⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,jk⟩,h⟩)
    have vclean : Disjoint oldV (V i) := by
      apply Finset.disjoint_left.mpr
      intro x hx xi
      rcases mem_union.mp hx with h|h
      · exact Finset.disjoint_left.mp (freshV i) h xi
      · obtain ⟨j,jk,xj⟩ := mem_biUnion.mp h
        have ne : j ≠ i := fun eq => (ne_of_lt (mem_filter.mp jk).2) (congrArg Fin.val eq)
        exact Finset.disjoint_left.mp (vv ne) xj xi
    have cclean : Disjoint oldC (C i) := by
      apply Finset.disjoint_left.mpr
      intro x hx xi
      rcases mem_union.mp hx with h|h
      · exact Finset.disjoint_left.mp (freshC i) h xi
      · obtain ⟨j,jk,xj⟩ := mem_biUnion.mp h
        have ne : j ≠ i := fun eq => (ne_of_lt (mem_filter.mp jk).2) (congrArg Fin.val eq)
        exact Finset.disjoint_left.mp (cc ne) xj xi
    have equality : T (k+1) \ (T (k+1) \ T k) = T k := Finset.sdiff_sdiff_eq_self (steps k (by omega)).1
    have extend := KotzigInducedEmbedding.matching G (T (k+1)) (T (k+1) \ T k)
      (steps k (by omega)).2 hn
    rw [equality] at extend
    obtain ⟨g',base,rain',loc',col'⟩ := extend g oldV (V i) oldC (C i) rain places colours vclean cclean (ready i)
    refine ⟨g',?_,rain',?_,?_⟩
    · intro a ha
      have here := contained k (by omega) a.property
      exact (base ⟨a.val,here⟩ ha).trans (fixed a here)
    · intro a
      rcases mem_union.mp (loc' a) with h|h
      · rcases mem_union.mp h with h|h
        · exact .inl h
        · obtain ⟨j,jk,h⟩ := mem_biUnion.mp h
          exact .inr ⟨j,by have := (mem_filter.mp jk).2; omega,h⟩
      · exact .inr ⟨i,Nat.lt_succ_self k,h⟩
    · intro a b edge
      rcases mem_union.mp (col' a b edge) with h|h
      · rcases mem_union.mp h with h|h
        · exact .inl h
        · obtain ⟨j,jk,h⟩ := mem_biUnion.mp h
          exact .inr ⟨j,by have := (mem_filter.mp jk).2; omega,h⟩
      · exact .inr ⟨i,Nat.lt_succ_self k,h⟩

end KotzigInducedLayers
