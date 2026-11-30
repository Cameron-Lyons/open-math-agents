import research.KotzigTwoEdgePath

/-! # Restoring the omitted colour with a two-edge entrance -/
namespace KotzigPathEntranceCompletion
open Finset KotzigPathAppend

theorem complete {V K : Type*} [DecidableEq V] [DecidableEq K] {l : ℕ}
    (colour : V → V → K) (u w a v : V) (R : Fin (l+1) → V)
    (ri : Function.Injective R) (r₀ : R 0=a) (r₁ : R (Fin.last l)=v)
    (uw : u ≠ w) (wa : w ≠ a) (ua : u ≠ a)
    (avoid : ∀ i, R i ≠ u ∧ R i ≠ w)
    (c d : K) (U A : Finset K) (da : d ∈ A) (du : d ∉ U) (fresh : c ∉ U ∪ A)
    (left : colour u w=d) (right : colour w a=c)
    (rr : Function.Injective (fun i : Fin l => colour (R i.castSucc) (R i.succ)))
    (rc : univ.image (fun i : Fin l => colour (R i.castSucc) (R i.succ))=U ∪ A.erase d) :
    ∃ P : Fin (2+l+1) → V, Function.Injective P ∧ P 0=u ∧ P (Fin.last (2+l))=v ∧
      (∀ i, P i=u ∨ P i=w ∨ ∃ j, P i=R j) ∧
      Function.Injective (fun i : Fin (2+l) => colour (P i.castSucc) (P i.succ)) ∧
      univ.image (fun i : Fin (2+l) => colour (P i.castSucc) (P i.succ))=insert c (U ∪ A) := by
  let E := KotzigTwoEdgePath.path u w a
  have ei : Function.Injective E := KotzigTwoEdgePath.injective u w a uw wa ua
  have joint : E (Fin.last 2)=R 0 := r₀.symm
  have dc : d ≠ c := by
    intro eq
    exact fresh (mem_union_right _ (eq ▸ da))
  have er : Function.Injective (fun i : Fin 2 => colour (E i.castSucc) (E i.succ)) :=
    KotzigTwoEdgePath.rainbow colour u w a (by rwa [left,right])
  have ec : univ.image (fun i : Fin 2 => colour (E i.castSucc) (E i.succ))={d,c} := by
    rw [KotzigTwoEdgePath.palette,left,right]
  have sep (i : Fin 2) (j : Fin (l+1)) : E i.castSucc ≠ R j := by
    fin_cases i
    · exact (avoid j).1.symm
    · exact (avoid j).2.symm
  have different (i : Fin 2) (j : Fin l) :
      colour (E i.castSucc) (E i.succ) ≠ colour (R j.castSucc) (R j.succ) := by
    intro eq
    have he : colour (R j.castSucc) (R j.succ) ∈ ({d,c} : Finset K) :=
      eq ▸ ec ▸ mem_image_of_mem _ (mem_univ i)
    have hr : colour (R j.castSucc) (R j.succ) ∈ U ∪ A.erase d :=
      rc ▸ mem_image_of_mem _ (mem_univ j)
    rcases mem_insert.mp he with h|h
    · rw [h] at hr
      exact (mem_union.mp hr).elim du (fun mem => (mem_erase.mp mem).1 rfl)
    · have h' := mem_singleton.mp h
      rw [h'] at hr
      exact fresh ((mem_union.mp hr).elim (mem_union_left _) (fun mem => mem_union_right _ (mem_erase.mp mem).2))
  refine ⟨append E R,KotzigPathAppend.injective E R ei ri sep,
    (endpoints E R joint).1,(endpoints E R joint).2.trans r₁,?_,
    KotzigPathAppend.rainbow colour E R joint er rr different,?_⟩
  · intro i
    rcases mem_union.mp (support E R joint i) with h|h
    · obtain ⟨j,_,eq⟩ := mem_image.mp h
      rcases KotzigTwoEdgePath.cover u w a j with h|h|h
      · exact Or.inl (eq.symm.trans h)
      · exact Or.inr (Or.inl (eq.symm.trans h))
      · exact Or.inr (Or.inr ⟨0,eq.symm.trans (h.trans r₀.symm)⟩)
    · obtain ⟨j,_,eq⟩ := mem_image.mp h
      exact Or.inr (Or.inr ⟨j,eq.symm⟩)
  · rw [colour_image colour E R joint,ec,rc]
    ext b
    simp only [mem_union,mem_insert,mem_singleton,mem_erase]
    constructor
    · rintro ((h|h)|(h|⟨_,h⟩))
      · exact Or.inr (Or.inr (h.symm ▸ da))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h|(h|h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · by_cases eq : b=d
        · exact Or.inl (Or.inl eq)
        · exact Or.inr (Or.inr ⟨eq,h⟩)

end KotzigPathEntranceCompletion
