import research.KotzigInitialStarLawFinite
import research.KotzigComplementPools

/-! # Disjointness and protected leftovers for the five embedding stages -/
namespace KotzigNearPoolAllocation
open Finset

theorem allocate {A : Type*} [DecidableEq A] (old W : Finset A)
    (P : Fin 6 → Finset A) (D : Fin 3 → Finset A)
    (ps : ∀ i, P i ⊆ old) (pp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (ws : W ⊆ P 0) (od : ∀ j, Disjoint old (D j))
    (dd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    let O := old \ ((univ.erase 0).biUnion P ∪ W)
    Disjoint O (D 0 ∪ P 1) ∧
    Disjoint (O ∪ (D 0 ∪ P 1)) (P 2) ∧
    Disjoint ((O ∪ (D 0 ∪ P 1)) ∪ P 2) (D 1 ∪ P 3) ∧
    Disjoint (((O ∪ (D 0 ∪ P 1)) ∪ P 2) ∪ (D 1 ∪ P 3)) W ∧
    Disjoint (((O ∪ (D 0 ∪ P 1)) ∪ P 2) ∪ (D 1 ∪ P 3)) (D 2) := by
  classical
  let O := old \ ((univ.erase 0).biUnion P ∪ W)
  have op (i : Fin 6) (ne : i ≠ 0) : Disjoint O (P i) := by
    apply disjoint_left.mpr
    intro a ha hp
    exact (mem_sdiff.mp ha).2 (mem_union_left _
      (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩,hp⟩))
  have ow : Disjoint O W := by
    apply disjoint_left.mpr
    exact fun a ha hw => (mem_sdiff.mp ha).2 (mem_union_right _ hw)
  have oD (j) : Disjoint O (D j) := (od j).mono_left sdiff_subset
  have pD (i j) : Disjoint (P i) (D j) := (od j).mono_left (ps i)
  have pw (i : Fin 6) (ne : i ≠ 0) : Disjoint (P i) W := (pp ne).mono_right ws
  have dw (i) : Disjoint (D i) W := (od i).symm.mono_right (ws.trans (ps 0))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact disjoint_union_right.mpr ⟨oD 0,op 1 (by decide)⟩
  · exact disjoint_union_left.mpr ⟨op 2 (by decide),
      disjoint_union_left.mpr ⟨(pD 2 0).symm,pp (by decide : (1:Fin 6) ≠ 2)⟩⟩
  · simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨⟨oD 1,⟨dd (by decide : (0:Fin 3) ≠ 1),pD 1 1⟩⟩,pD 2 1⟩,
      ⟨⟨op 3 (by decide),⟨(pD 3 0).symm,pp (by decide : (1:Fin 6) ≠ 3)⟩⟩,
        pp (by decide : (2:Fin 6) ≠ 3)⟩⟩
  · simp only [disjoint_union_left]
    exact ⟨⟨⟨ow,⟨dw 0,pw 1 (by decide)⟩⟩,pw 2 (by decide)⟩,⟨dw 1,pw 3 (by decide)⟩⟩
  · simp only [disjoint_union_left]
    exact ⟨⟨⟨oD 2,⟨dd (by decide : (0:Fin 3) ≠ 2),pD 1 2⟩⟩,pD 2 2⟩,
      ⟨dd (by decide : (1:Fin 3) ≠ 2),pD 3 2⟩⟩

end KotzigNearPoolAllocation
