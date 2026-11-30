import research.KotzigPathSwitchPacking
import research.KotzigPathChain

/-! # Selecting a switcher chain that omits one companion colour -/
namespace KotzigPathSwitchSelection
open Finset KotzigRandomSwitcher KotzigPathSwitchPacking

def select {n t : ℕ} (G : Fin t → Pair n) (j : Fin (t+1)) (i : Fin t) :
    Fin 8 → Fin (2*n+1) := if i.castSucc < j then (G i).first else (G i).second

theorem first_cover {n : ℕ} {hn : 0 < n} {u v : Fin (2*n+1)} {a b : Fin n}
    {g : Pair n} (w : g.Works hn u v a b) (i : Fin 8) :
    g.first i=u ∨ g.first i=v ∨ g.first i ∈ g.vertices := by
  induction i using Fin.cases with
  | zero => exact Or.inl w.first_start
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl w.first_finish)
    | cast i => exact Or.inr (Or.inr (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))

theorem second_cover {n : ℕ} {hn : 0 < n} {u v : Fin (2*n+1)} {a b : Fin n}
    {g : Pair n} (w : g.Works hn u v a b) (i : Fin 8) :
    g.second i=u ∨ g.second i=v ∨ g.second i ∈ g.vertices := by
  induction i using Fin.cases with
  | zero => exact Or.inl w.second_start
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl w.second_finish)
    | cast i => exact Or.inr (Or.inr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))

theorem selected {n t : ℕ} (hn : 0 < n) (a : Fin (t+1) → Fin (2*n+1))
    (d : Fin (t+1) → Fin n) (G : Fin t → Pair n)
    (works : ∀ i, (G i).Works hn (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ))
    (j : Fin (t+1)) (i : Fin t) :
    Function.Injective (select G j i) ∧ select G j i 0=a i.castSucc ∧
      select G j i 7=a i.succ ∧
      (∀ s, select G j i s=a i.castSucc ∨ select G j i s=a i.succ ∨ select G j i s ∈ (G i).vertices) ∧
      Function.Injective (fun s : Fin 7 => nd n hn (select G j i s.castSucc) (select G j i s.succ)) ∧
      univ.image (fun s : Fin 7 => nd n hn (select G j i s.castSucc) (select G j i s.succ))=
        insert (d (j.succAbove i)) (G i).palette := by
  by_cases h : i.castSucc < j
  · simp only [select,h,if_true,Fin.succAbove_of_castSucc_lt _ _ h]
    exact ⟨(works i).first_injective,(works i).first_start,(works i).first_finish,
      first_cover (works i),(works i).first_rainbow,(works i).first_colours⟩
  · simp only [select,h,if_false,Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact ⟨(works i).second_injective,(works i).second_start,(works i).second_finish,
      second_cover (works i),(works i).second_rainbow,(works i).second_colours⟩

theorem image_omit {A : Type*} [DecidableEq A] {t : ℕ} (d : Fin (t+1) ↪ A) (j : Fin (t+1)) :
    univ.image (fun i : Fin t => d (j.succAbove i))=(univ.image d).erase (d j) := by
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨fun eq => Fin.succAbove_ne j i (d.injective eq),mem_image_of_mem d (mem_univ _)⟩
  · intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp (mem_erase.mp h).2
    have ij : i ≠ j := fun e => (mem_erase.mp h).1 (eq.symm.trans (congrArg d e))
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq ij
    exact mem_image.mpr ⟨s,mem_univ _,(congrArg d hs).trans eq⟩

theorem palette_union {A : Type*} [DecidableEq A] {t : ℕ} (d : Fin (t+1) ↪ A)
    (C : Fin t → Finset A) (j : Fin (t+1)) :
    univ.biUnion (fun i => insert (d (j.succAbove i)) (C i)) =
      (univ.biUnion C) ∪ (univ.image d).erase (d j) := by
  rw [← image_omit d j]
  ext a
  simp only [mem_biUnion,mem_union,mem_insert,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,h|h⟩
    · exact Or.inr ⟨i,h.symm⟩
    · exact Or.inl ⟨i,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨i,Or.inr h⟩
    · exact ⟨i,Or.inl h.symm⟩

theorem chain {n t : ℕ} (hn : 0 < n) (a : Fin (t+1) ↪ Fin (2*n+1))
    (d : Fin (t+1) ↪ Fin n) (G : Fin t → Pair n)
    (works : ∀ i, (G i).Works hn (a i.castSucc) (a i.succ) (d i.castSucc) (d i.succ))
    (freshV : ∀ i, Disjoint (G i).vertices (univ.image a))
    (freshC : ∀ i, Disjoint (G i).palette (univ.image d))
    (apart : Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
      Disjoint (G i).palette (G j).palette)) (j : Fin (t+1)) :
    ∃ R : Fin (7*t+1) → Fin (2*n+1), Function.Injective R ∧ R 0=a 0 ∧
      R (Fin.last (7*t))=a (Fin.last t) ∧
      (∀ s, R s ∈ univ.image a ∪ univ.biUnion (fun i => (G i).vertices)) ∧
      Function.Injective (fun s : Fin (7*t) => nd n hn (R s.castSucc) (R s.succ)) ∧
      univ.image (fun s : Fin (7*t) => nd n hn (R s.castSucc) (R s.succ)) =
        (univ.biUnion (fun i => (G i).palette)) ∪ (univ.image d).erase (d j) := by
  have h := selected hn a d G works j
  have sep : Pairwise (fun i l =>
      Disjoint (univ.image (fun s : Fin 7 => nd n hn (select G j i s.castSucc) (select G j i s.succ)))
        (univ.image (fun s : Fin 7 => nd n hn (select G j l s.castSucc) (select G j l s.succ)))) := by
    intro i l ne
    rw [(h i).2.2.2.2.2,(h l).2.2.2.2.2]
    apply disjoint_left.mpr
    intro b hi hl
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hl with hl|hl
    · exact ne (Fin.succAbove_right_injective (d.injective (hi.symm.trans hl)))
    · exact disjoint_left.mp (freshC l) hl (hi.symm ▸ mem_image_of_mem d (mem_univ _))
    · exact disjoint_left.mp (freshC i) hi (hl.symm ▸ mem_image_of_mem d (mem_univ _))
    · exact disjoint_left.mp (apart ne).2 hi hl
  obtain ⟨R,ri,r₀,r₁,rs,rr,rc⟩ := KotzigPathChain.chain (nd n hn) 7 t a (select G j)
    (fun i => (G i).vertices) (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1) freshV
    (fun _ _ ne => (apart ne).1) (fun i => (h i).2.2.2.2.1) sep
  refine ⟨R,ri,r₀,r₁,rs,rr,?_⟩
  rw [rc]
  calc
    _ = univ.biUnion (fun i => insert (d (j.succAbove i)) (G i).palette) := by
      apply biUnion_congr rfl
      intro i _
      exact (h i).2.2.2.2.2
    _ = _ := palette_union d (fun i => (G i).palette) j

theorem common_palette_card {n t : ℕ} (G : Fin t → Pair n)
    (size : ∀ i, (G i).palette.card=6)
    (apart : Pairwise (fun i j => Disjoint (G i).palette (G j).palette)) :
    (univ.biUnion (fun i => (G i).palette)).card=6*t := by
  rw [card_biUnion (fun _ _ _ _ ne => apart ne)]
  simp [size,Nat.mul_comm]

end KotzigPathSwitchSelection
