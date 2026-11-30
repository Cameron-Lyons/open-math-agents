import research.KotzigPathAppend

/-! # Concatenating a rainbow chain of paths with disjoint interiors -/
namespace KotzigPathChain
open Finset KotzigPathAppend

theorem union_last {A : Type*} [DecidableEq A] {t : ℕ} (S : Fin (t+1) → Finset A) :
    (univ.biUnion (fun i : Fin t => S i.castSucc)) ∪ S (Fin.last t)=univ.biUnion S := by
  ext a
  simp only [mem_union,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro (⟨i,h⟩|h)
    · exact ⟨i.castSucc,h⟩
    · exact ⟨Fin.last t,h⟩
  · rintro ⟨i,h⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr h
    | cast i => exact Or.inl ⟨i,h⟩

theorem chain {V K : Type*} [DecidableEq V] [DecidableEq K] (c : V → V → K)
    (k t : ℕ) (a : Fin (t+1) ↪ V) (P : Fin t → Fin (k+1) → V)
    (W : Fin t → Finset V)
    (inj : ∀ i, Function.Injective (P i))
    (start : ∀ i, P i 0=a i.castSucc) (finish : ∀ i, P i (Fin.last k)=a i.succ)
    (cover : ∀ i j, P i j=a i.castSucc ∨ P i j=a i.succ ∨ P i j ∈ W i)
    (fresh : ∀ i, Disjoint (W i) (univ.image a))
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (rainbow : ∀ i, Function.Injective (fun j : Fin k => c (P i j.castSucc) (P i j.succ)))
    (palettes : Pairwise (fun i j =>
      Disjoint (univ.image (fun s : Fin k => c (P i s.castSucc) (P i s.succ)))
        (univ.image (fun s : Fin k => c (P j s.castSucc) (P j s.succ))))) :
    ∃ R : Fin (k*t+1) → V, Function.Injective R ∧ R 0=a 0 ∧
      R (Fin.last (k*t))=a (Fin.last t) ∧
      (∀ j, R j ∈ univ.image a ∪ univ.biUnion W) ∧
      Function.Injective (fun j : Fin (k*t) => c (R j.castSucc) (R j.succ)) ∧
      univ.image (fun j : Fin (k*t) => c (R j.castSucc) (R j.succ)) =
        univ.biUnion (fun i => univ.image (fun j : Fin k => c (P i j.castSucc) (P i j.succ))) := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero] at ⊢
    refine ⟨fun _ => a 0,?_,rfl,?_,?_,?_,?_⟩
    · intro i j _; apply Fin.ext; omega
    · rfl
    · intro j
      exact mem_union_left _ (mem_image_of_mem a (mem_univ 0))
    · intro i; exact i.elim0
    · simp
  | succ t ih =>
    let a' : Fin (t+1) ↪ V := ⟨fun i => a i.castSucc,a.injective.comp (Fin.castSucc_injective _)⟩
    have subset : univ.image a' ⊆ univ.image a := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem a (mem_univ i.castSucc)
    obtain ⟨R,ri,r₀,r₁,rs,rr,rc⟩ := ih a' (fun i => P i.castSucc) (fun i => W i.castSucc)
      (fun i => inj i.castSucc) (fun i => start i.castSucc)
      (fun i => by simpa only [a',Function.Embedding.coeFn_mk,Fin.castSucc_succ] using finish i.castSucc)
      (fun i j => by simpa only [a',Function.Embedding.coeFn_mk,Fin.castSucc_succ] using cover i.castSucc j)
      (fun i => (fresh i.castSucc).mono_right subset)
      (fun i j ne => apart (fun eq => ne (Fin.castSucc_injective _ eq)))
      (fun i => rainbow i.castSucc)
      (fun i j ne => palettes (fun eq => ne (Fin.castSucc_injective _ eq)))
    let last := Fin.last t
    have joint : R (Fin.last (k*t))=P last 0 := r₁.trans (start last).symm
    have intersection (i : Fin (k*t+1)) (j : Fin (k+1)) (eq : R i=P last j) : i=Fin.last (k*t) := by
      rcases cover last j with h|h|h
      · exact ri (eq.trans (h.trans r₁.symm))
      · have mem := rs i
        rcases mem_union.mp mem with mem|mem
        · obtain ⟨l,_,hl⟩ := mem_image.mp mem
          have idx := a.injective (hl.trans (eq.trans h))
          have val := congrArg Fin.val idx
          simp only [a',Function.Embedding.coeFn_mk,Fin.val_castSucc,Fin.val_succ,Fin.val_last,last] at val
          omega
        · obtain ⟨l,_,hl⟩ := mem_biUnion.mp mem
          exact (disjoint_left.mp (fresh l.castSucc) hl
            (eq.symm ▸ h.symm ▸ mem_image_of_mem a (mem_univ last.succ))).elim
      · rcases mem_union.mp (rs i) with mem|mem
        · exact (disjoint_left.mp (fresh last) h (eq ▸ subset mem)).elim
        · obtain ⟨l,_,hl⟩ := mem_biUnion.mp mem
          exact (disjoint_left.mp (apart (Fin.castSucc_ne_last l)) hl (eq.symm ▸ h)).elim
    have colours_apart (i : Fin (k*t)) (j : Fin k) :
        c (R i.castSucc) (R i.succ) ≠ c (P last j.castSucc) (P last j.succ) := by
      intro eq
      have mem : c (R i.castSucc) (R i.succ) ∈ univ.biUnion
          (fun l : Fin t => univ.image (fun j : Fin k => c (P l.castSucc j.castSucc) (P l.castSucc j.succ))) :=
        rc ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp mem
      exact disjoint_left.mp (palettes (Fin.castSucc_ne_last l)) hl
        (eq.symm ▸ mem_image_of_mem _ (mem_univ j))
    rw [Nat.mul_succ]
    refine ⟨append R (P last),injective_of_intersection R (P last) ri (inj last) intersection,
      (endpoints R (P last) joint).1.trans r₀,?_,?_,?_,?_⟩
    · exact (endpoints R (P last) joint).2.trans (finish last)
    · intro j
      rcases mem_union.mp (support R (P last) joint j) with h|h
      · obtain ⟨i,_,eq⟩ := mem_image.mp h
        rw [← eq]
        rcases mem_union.mp (rs i) with h|h
        · exact mem_union_left _ (subset h)
        · obtain ⟨l,_,hl⟩ := mem_biUnion.mp h
          exact mem_union_right _ (mem_biUnion.mpr ⟨l.castSucc,mem_univ _,hl⟩)
      · obtain ⟨i,_,eq⟩ := mem_image.mp h
        rw [← eq]
        rcases cover last i with h|h|h
        · exact mem_union_left _ (h.symm ▸ mem_image_of_mem a (mem_univ last.castSucc))
        · exact mem_union_left _ (h.symm ▸ mem_image_of_mem a (mem_univ last.succ))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨last,mem_univ _,h⟩)
    · exact KotzigPathAppend.rainbow c R (P last) joint rr (rainbow last) colours_apart
    · rw [colour_image c R (P last) joint,rc]
      exact union_last (fun i => univ.image (fun j : Fin k => c (P i j.castSucc) (P i j.succ)))

end KotzigPathChain
