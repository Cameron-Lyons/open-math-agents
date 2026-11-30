import research.KotzigPathDistribution

/-! Assemble the paths selected by the robust colour template. -/
namespace KotzigPathSystem
open Finset KotzigPathDistribution KotzigRandomSwitcher

private theorem position (j : Fin 696) : j = 0 ∨ j = 695 ∨ ∃ i : Fin 694, i.castSucc.succ = j := by
  by_cases h0 : j.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : j.val = 695
  · exact Or.inr (Or.inl (Fin.ext h1))
  have hj := j.isLt
  refine Or.inr (Or.inr ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩)
  simp only [Fin.val_succ,Fin.val_castSucc]
  omega

/-- Path colours and vertices are each globally injective across all paths.
The set of used colours is the union of the shared palettes and the selected colours. -/
theorem assemble {n t : ℕ} (hn : 0 < n)
    (E : (Fin t × Bool) ↪ Fin (2*n+1))
    (U : Fin t → Finset (Fin (2*n+1))) (C : Fin t → Finset (Fin n)) (sel : Fin t ↪ Fin n)
    (away : ∀ i, Disjoint (U i) (univ.image E))
    (fresh : ∀ i, Disjoint (C i) (univ.image sel))
    (apart : Pairwise (fun i j => Disjoint (U i) (U j) ∧ Disjoint (C i) (C j)))
    (paths : ∀ i, Realizes hn (E (i,false)) (E (i,true)) (U i) (C i) (sel i)) :
    ∃ P : Fin t → Fin 696 → Fin (2*n+1),
      Function.Injective (fun ij : Fin t × Fin 696 => P ij.1 ij.2) ∧
      (∀ i, P i 0 = E (i,false) ∧ P i 695 = E (i,true) ∧ ∀ j : Fin 694, P i j.castSucc.succ ∈ U i) ∧
      Function.Injective (fun ij : Fin t × Fin 695 => nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ)) ∧
      (univ.image (fun ij : Fin t × Fin 695 => nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ))) =
        univ.biUnion C ∪ univ.image sel := by
  classical
  choose P pi left right middle rainbow colours using paths
  let d (i : Fin t) (j : Fin 695) := nd n hn (P i j.castSucc) (P i j.succ)
  have shape i j : (∃ b, P i j = E (i,b)) ∨ P i j ∈ U i := by
    rcases position j with rfl|rfl|⟨a,rfl⟩
    · exact Or.inl ⟨false,left i⟩
    · exact Or.inl ⟨true,right i⟩
    · exact Or.inr (middle i a)
  have colmem i j : d i j = sel i ∨ d i j ∈ C i := by
    apply mem_insert.mp
    rw [← colours i]
    exact mem_image_of_mem _ (mem_univ j)
  refine ⟨P,?_,fun i => ⟨left i,right i,middle i⟩,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    change P i j = P i' j' at eq
    by_cases same : i = i'
    · subst i'; exact Prod.ext rfl (pi i eq)
    exfalso
    rcases shape i j with ⟨b,hb⟩|hU <;> rcases shape i' j' with ⟨b',hb'⟩|hU'
    · exact same (congrArg Prod.fst (E.injective (hb.symm.trans (eq.trans hb'))))
    · exact disjoint_left.mp (away i') hU' ((eq.symm.trans hb) ▸ mem_image_of_mem E (mem_univ (i,b)))
    · exact disjoint_left.mp (away i) hU ((eq.trans hb') ▸ mem_image_of_mem E (mem_univ (i',b')))
    · exact disjoint_left.mp (apart same).1 hU (eq.symm ▸ hU')
  · rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    change d i j = d i' j' at eq
    by_cases same : i = i'
    · subst i'; exact Prod.ext rfl (rainbow i eq)
    exfalso
    rcases colmem i j with hs|hc <;> rcases colmem i' j' with hs'|hc'
    · exact same (sel.injective (hs.symm.trans (eq.trans hs')))
    · exact disjoint_left.mp (fresh i') hc' ((eq.symm.trans hs) ▸ mem_image_of_mem sel (mem_univ i))
    · exact disjoint_left.mp (fresh i) hc ((eq.trans hs') ▸ mem_image_of_mem sel (mem_univ i'))
    · exact disjoint_left.mp (apart same).2 hc (eq.symm ▸ hc')
  · ext z
    constructor
    · rintro hz
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
      rcases colmem i j with hs|hc
      · apply mem_union_right
        change d i j ∈ univ.image sel
        rw [hs]
        exact mem_image_of_mem sel (mem_univ i)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hc⟩)
    · intro hz
      have one i (h : z ∈ insert (sel i) (C i)) :
          z ∈ univ.image (fun ij : Fin t × Fin 695 => d ij.1 ij.2) := by
        rw [← colours i] at h
        obtain ⟨j,_,hj⟩ := mem_image.mp h
        exact mem_image.mpr ⟨(i,j),mem_univ _,hj⟩
      rcases mem_union.mp hz with h|h
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact one i (mem_insert_of_mem hi)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact one i (mem_insert_self _ _)

/-- The deterministic conclusion of MPS Lemma 5.6. One fixed reservoir palette
works for *every* flexible k-subset. The paths are vertex-disjoint, collectively
rainbow, and use every colour of the specified final palette. -/
theorem path_absorption {n t h k : ℕ} (hn : 0 < n) (h100 : 100 ≤ n) (ht : 0 < t)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : KotzigPathAbsorberSurvival.AllRobust hn sample h)
    (E : (Fin (3*t) × Bool) ↪ Fin (2*n+1)) (F : Finset (Fin n))
    (outside : Disjoint sample.toLeft F) (ks : k ≤ F.card) (fs : F.card ≤ t)
    (pool : 3*t-k ≤ sample.toLeft.card)
    (room : 3*t-k + F.card + 2*(3*t) + 2194*(3*t) ≤ h) :
    ∃ base ⊆ sample.toLeft, base.card + k = 695*(3*t) ∧
      ∀ S ⊆ F, S.card = k → ∃ P : Fin (3*t) → Fin 696 → Fin (2*n+1),
        Function.Injective (fun ij : Fin (3*t) × Fin 696 => P ij.1 ij.2) ∧
        (∀ i, P i 0 = E (i,false) ∧ P i 695 = E (i,true) ∧
          ∀ j : Fin 694, P i j.castSucc.succ ∈ sample.toRight) ∧
        Function.Injective (fun ij : Fin (3*t) × Fin 695 => nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ)) ∧
        (univ.image (fun ij : Fin (3*t) × Fin 695 => nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ))) =
          base ∪ S := by
  classical
  obtain ⟨D,dSample,dc⟩ := exists_subset_card_eq pool
  have dis := outside.mono_left dSample
  let ends := univ.image E
  have en : ends.card = 2*(3*t) := by
    simp [ends,card_image_of_injective _ E.injective,Nat.mul_comm]
  have uv (i : Fin (3*t)) : E (i,false) ≠ E (i,true) := by
    intro eq
    have := congrArg Prod.snd (E.injective eq)
    contradiction
  obtain ⟨U,C,data,separate,sz,route⟩ := distribute hn h100 ht sample good
    (fun i => E (i,false)) (fun i => E (i,true)) uv D F dis (by omega) ks fs ends (by
      intro i
      have ⟨_,hi⟩ := i
      rw [card_union_of_disjoint dis,en]
      omega)
  refine ⟨D ∪ univ.biUnion C,?_,sz,?_⟩
  · intro z hz
    rcases mem_union.mp hz with hd|hc
    · exact dSample hd
    obtain ⟨i,_,zi⟩ := mem_biUnion.mp hc
    exact mem_toLeft.mpr ((data i).2.2.1 (inl_mem_disjSum.mpr zi))
  · intro S sf sc
    obtain ⟨sel,image,chosen⟩ := route S sf sc
    have clean i : Disjoint (C i) (univ.image sel) := by
      rw [image]
      exact (data i).2.2.2.1.mono_right (union_subset_union subset_rfl sf)
    obtain ⟨P,pi,ok,ci,col⟩ := assemble hn E U C sel (fun i => (data i).2.2.2.2) clean separate chosen
    refine ⟨P,pi,fun i => ⟨(ok i).1,(ok i).2.1,fun j => ?_⟩,ci,?_⟩
    · exact mem_toRight.mpr ((data i).2.2.1 (inr_mem_disjSum.mpr ((ok i).2.2 j)))
    · rw [col,image]
      ac_rfl

#print axioms assemble
#print axioms path_absorption
end KotzigPathSystem
