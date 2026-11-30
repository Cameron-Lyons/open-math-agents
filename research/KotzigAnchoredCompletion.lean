import research.KotzigAnchoredStarsFinite
import research.KotzigInducedLayerLawFinite

/-! # Completing the matching-path-matching stages with replete anchors -/
namespace KotzigAnchoredCompletion
open Finset SimpleGraph KotzigLeafPeeling KotzigCyclicPrescribed KotzigExactRequest
open KotzigCoupling KotzigReservoir KotzigStarCore KotzigAnchoredStarsFinite KotzigMatchingLayers

theorem chain {A : Type*} [DecidableEq A] (G : SimpleGraph A) (U R S : Finset A)
    (T : ℕ → Finset A) (l : ℕ) (first : T 0=R) (last : T l=S)
    (steps : ∀ i < l, T i ⊆ T (i+1) ∧ Batch G (T (i+1)) (T (i+1) \ T i))
    (cap : Fin l → ℕ) (count : ∀ i, cap i=(T (i.val+1) \ T i.val).card)
    {n : ℕ} (hn : 0 < n) (f : R ↪ Host n)
    (V₀ V W : Finset (Host n)) (C₀ C : Finset (Fin n)) (s : ℝ)
    (old : Anchored hn G R U f V₀ C₀ W s)
    (freshV : Disjoint V₀ V) (freshC : Disjoint C₀ C) (ready : Ready hn V C cap) :
    ∃ g : S ↪ Host n, (∀ a : R, ∀ ha : a.val ∈ S, g ⟨a.val,ha⟩=f a) ∧
      Anchored hn G S U g (V₀ ∪ V) (C₀ ∪ C) W s := by
  classical
  subst R; subst S
  obtain ⟨Vs,Cs,vs,cs,vv,cc,good⟩ := ready
  obtain ⟨g,fix,rain,loc,col⟩ := KotzigInducedLayers.grow G T l steps hn f V₀ C₀
    old.1.1 old.1.2.1 old.1.2.2 Vs Cs (fun i => freshV.mono_right (vs i))
    (fun i => freshC.mono_right (cs i)) vv cc (fun i => by simpa [count i] using good i) l le_rfl
  have rs (k) (kl : k ≤ l) : T 0 ⊆ T k := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (ih (by omega)).trans (steps k (by omega)).1
  refine ⟨g,fix,⟨rain,?_,?_⟩,replete_fixed hn U (T 0) (T l) (rs l le_rfl) f g fix W s old.2⟩
  · intro a
    rcases loc a with h|⟨i,_,h⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (vs i h)
  · intro a b edge
    rcases col a b edge with h|⟨i,_,h⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (cs i h)

theorem paths {A : Type*} [DecidableEq A] (G : SimpleGraph A) (U R S : Finset A)
    {b n : ℕ} (step : KotzigTreeSplitting.AddsPaths G b R S) (hn : 0 < n)
    (f : R ↪ Host n) (V₀ W : Finset (Host n)) (C₀ : Finset (Fin n)) (s : ℝ)
    (old : Anchored hn G R U f V₀ C₀ W s) (P : Field n) (k : ℕ)
    (ready : KotzigShortConnections.Robust hn (bitSet P) k) (budget : 7*b ≤ k)
    (freshV : Disjoint V₀ (verts P)) (freshC : Disjoint C₀ (rainbowPool P)) :
    ∃ g : S ↪ Host n, (∀ a : R, ∀ ha : a.val ∈ S, g ⟨a.val,ha⟩=f a) ∧
      Anchored hn G S U g (V₀ ∪ verts P) (C₀ ∪ rainbowPool P) W s := by
  classical
  obtain ⟨g,fix,rain,loc,col⟩ := KotzigInducedEmbedding.paths G R S step hn f V₀ C₀
    old.1.1 old.1.2.1 old.1.2.2 P k ready budget freshV freshC
  have rs : R ⊆ S := by
    obtain ⟨u,v,e,left,_⟩ := step
    intro a ha
    have eq : (e (.inl ⟨a,ha⟩)).val=a := left ⟨a,ha⟩
    rw [← eq]
    exact (e (.inl ⟨a,ha⟩)).property
  exact ⟨g,fix,⟨rain,loc,col⟩,replete_fixed hn U R S rs f g fix W s old.2⟩

theorem finish {A : Type*} [DecidableEq A] (G : SimpleGraph A) (U R₂ R₃ R₄ S : Finset A)
    (T₃ T₅ : ℕ → Finset A) (l : ℕ)
    (first₃ : T₃ 0=R₂) (last₃ : T₃ l=R₃) (first₅ : T₅ 0=R₄) (last₅ : T₅ l=S)
    (steps₃ : ∀ i < l, T₃ i ⊆ T₃ (i+1) ∧ Batch G (T₃ (i+1)) (T₃ (i+1) \ T₃ i))
    (steps₅ : ∀ i < l, T₅ i ⊆ T₅ (i+1) ∧ Batch G (T₅ (i+1)) (T₅ (i+1) \ T₅ i))
    (cap₃ cap₅ : Fin l → ℕ)
    (count₃ : ∀ i, cap₃ i=(T₃ (i.val+1) \ T₃ i.val).card)
    (count₅ : ∀ i, cap₅ i=(T₅ (i.val+1) \ T₅ i.val).card)
    {b n : ℕ} (step : KotzigTreeSplitting.AddsPaths G b R₃ R₄) (hn : 0 < n)
    (f : R₂ ↪ Host n) (V₂ V₃ V₅ W : Finset (Host n)) (C₂ C₃ C₅ : Finset (Fin n)) (s : ℝ)
    (old : Anchored hn G R₂ U f V₂ C₂ W s) (P : Field n) (k : ℕ)
    (ready₃ : Ready hn V₃ C₃ cap₃) (ready₅ : Ready hn V₅ C₅ cap₅)
    (ready₄ : KotzigShortConnections.Robust hn (bitSet P) k) (budget : 7*b ≤ k)
    (v₃ : Disjoint V₂ V₃) (c₃ : Disjoint C₂ C₃)
    (v₄ : Disjoint (V₂ ∪ V₃) (verts P)) (c₄ : Disjoint (C₂ ∪ C₃) (rainbowPool P))
    (v₅ : Disjoint ((V₂ ∪ V₃) ∪ verts P) V₅)
    (c₅ : Disjoint ((C₂ ∪ C₃) ∪ rainbowPool P) C₅) :
    ∃ g : S ↪ Host n, Anchored hn G S U g
      (((V₂ ∪ V₃) ∪ verts P) ∪ V₅) (((C₂ ∪ C₃) ∪ rainbowPool P) ∪ C₅) W s := by
  obtain ⟨f₃,_,good₃⟩ := chain G U R₂ R₃ T₃ l first₃ last₃ steps₃ cap₃ count₃ hn f
    V₂ V₃ W C₂ C₃ s old v₃ c₃ ready₃
  obtain ⟨f₄,_,good₄⟩ := paths G U R₃ R₄ step hn f₃ (V₂ ∪ V₃) W (C₂ ∪ C₃) s
    good₃ P k ready₄ budget v₄ c₄
  obtain ⟨g,_,good⟩ := chain G U R₄ S T₅ l first₅ last₅ steps₅ cap₅ count₅ hn f₄
    ((V₂ ∪ V₃) ∪ verts P) V₅ W ((C₂ ∪ C₃) ∪ rainbowPool P) C₅ s good₄ v₅ c₅ ready₅
  exact ⟨g,good⟩

end KotzigAnchoredCompletion
