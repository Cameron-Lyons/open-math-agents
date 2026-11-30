import research.KotzigPathPadding

/-! The deterministic implication from the reservoir events in MPS Lemma 5.9.
The integer tolerances can vary by layer. The statement applies simultaneously
to all allowed endpoint lists and all palettes satisfying the finite bounds. -/
namespace KotzigCaseBLongPaths
open Finset KotzigRandomSwitcher KotzigFinishingLaw KotzigPathPadding KotzigLongPathChain

theorem from_events {n M t m : ℕ} (hn : 0<n)
    (V V₀ W : Finset (Fin (2*n+1))) (U : Fin t → Finset (Fin (2*n+1)))
    (D₀ : Finset (Fin n)) (D : Fin t × Bool → Finset (Fin n))
    (vsep : Disjoint V V₀) (insW : W ⊆ V) (insU : ∀ i, U i ⊆ V)
    (outW : ∀ i, Disjoint W (U i)) (outD : ∀ i, Disjoint (D i) D₀)
    (sepU : Pairwise (fun i j => Disjoint (U i) (U j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (q1 : ∀ d, 8*((t+1)*M) ≤ (edges (nd n hn) W W d).card)
    (q2 : Q2 hn m V₀ D₀) (l r e : Fin t → ℕ)
    (q5 : ∀ i, (U i).card ≤ M+e i)
    (q6l : ∀ i, middle hn (U i) (D (i,false)) M (l i))
    (q6r : ∀ i, middle hn (U i) (D (i,true)) M (r i))
    (loss : m+∑ i,(l i+r i+e i) ≤ M)
    (C : Finset (Fin n)) (in₀ : D₀ ⊆ C) (inD : ∀ i, D i ⊆ C)
    (q4 : (t+1)*M + (D₀ ∪ univ.biUnion D).card ≤ C.card)
    (T : (Fin m × Bool) ↪ Fin (2*n+1)) (term : ∀ i, T i ∉ V ∪ V₀) :
    ∃ used ⊆ C, used.card = m*(3*t+7) ∧
      Paths hn m (3*t+7) (fun i => T (i,false)) (fun i => T (i,true)) (V ∪ V₀) used := by
  classical
  have budget : (t+1)*M ≤ ((C \ D₀) \ univ.biUnion D).card := by
    have heq : (C \ D₀) \ univ.biUnion D = C \ (D₀ ∪ univ.biUnion D) := by ext; simp; tauto
    rw [heq]
    have h := card_le_card_sdiff_add_card (s:=C) (t:=D₀ ∪ univ.biUnion D)
    omega
  obtain ⟨core⟩ := KotzigGreedyCore.core hn W V U (C \ D₀) D insW insU
    (fun i d hd => mem_sdiff.mpr ⟨inD i hd,disjoint_left.mp (outD i) hd⟩)
    outW sepU sepD (fun d _ => q1 d) budget l r e q6l q6r q5 loss
  obtain ⟨used,sub,paths⟩ := pad hn (by omega) V V₀ (C \ D₀) D₀ core q2 vsep
    (by exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)) T (fun i h => term i (mem_union_left _ h))
  refine ⟨used,sub.trans (union_subset (fun _ h => (mem_sdiff.mp h).1) in₀),?_,paths⟩
  obtain ⟨P,_,_,rainbow,pal⟩ := paths
  rw [← pal,card_image_of_injective _ rainbow]
  simp

#print axioms from_events
end KotzigCaseBLongPaths
