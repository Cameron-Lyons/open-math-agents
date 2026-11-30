import research.KotzigPathSystem
import research.KotzigPathChain

/-! Concatenate rectangular families of 695-edge path absorbers. Consecutive
segments in each row deliberately share a junction. Different rows are disjoint. -/
namespace KotzigLongPathChain
open Finset KotzigRandomSwitcher KotzigPathDistribution

def Paths {n : ℕ} (hn : 0 < n) (m L : ℕ) (x y : Fin m → Fin (2*n+1))
    (pool : Finset (Fin (2*n+1))) (palette : Finset (Fin n)) : Prop :=
  ∃ P : Fin m → Fin (L+1) → Fin (2*n+1),
    Function.Injective (fun ij : Fin m × Fin (L+1) => P ij.1 ij.2) ∧
    (∀ i, P i 0 = x i ∧ P i (Fin.last L) = y i ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last L → P i j ∈ pool) ∧
    Function.Injective (fun ij : Fin m × Fin L => nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ)) ∧
    univ.image (fun ij : Fin m × Fin L => nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ)) = palette

private theorem position (j : Fin 696) :
    j = 0 ∨ j = Fin.last 695 ∨ ∃ i : Fin 694, i.castSucc.succ = j := by
  by_cases a : j.val = 0
  · exact Or.inl (Fin.ext a)
  by_cases b : j.val = 695
  · exact Or.inr (Or.inl (Fin.ext b))
  have hj := j.isLt
  refine Or.inr (Or.inr ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩)
  simp only [Fin.val_succ,Fin.val_castSucc]
  omega

private theorem row_disjoint {m r : ℕ} {A : Type*} [DecidableEq A]
    (f : Fin m × Fin r → Finset A) (sep : Pairwise (fun i j => Disjoint (f i) (f j)))
    {i j : Fin m} (ne : i ≠ j) :
    Disjoint (univ.biUnion (fun a => f (i,a))) (univ.biUnion (fun a => f (j,a))) := by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hj
  exact disjoint_left.mp (sep (fun eq => ne (congrArg Prod.fst eq))) ha hb

theorem join {n m r : ℕ} (hn : 0 < n)
    (E : (Fin m × Fin (r+1)) ↪ Fin (2*n+1)) (pool : Finset (Fin (2*n+1)))
    (middle : ∀ i j, j ≠ 0 → j ≠ Fin.last r → E (i,j) ∈ pool)
    (U : Fin m × Fin r → Finset (Fin (2*n+1))) (C : Fin m × Fin r → Finset (Fin n))
    (pick : (Fin m × Fin r) ↪ Fin n)
    (inside : ∀ a, U a ⊆ pool) (away : ∀ a, Disjoint (U a) (univ.image E))
    (fresh : ∀ a, Disjoint (C a) (univ.image pick))
    (apart : Pairwise (fun a b => Disjoint (U a) (U b) ∧ Disjoint (C a) (C b)))
    (paths : ∀ a : Fin m × Fin r,
      Realizes hn (E (a.1,a.2.castSucc)) (E (a.1,a.2.succ)) (U a) (C a) (pick a)) :
    Paths hn m (695*r) (fun i => E (i,0)) (fun i => E (i,Fin.last r))
      pool (univ.biUnion C ∪ univ.image pick) := by
  classical
  choose P pi start finish mid colInj cols using paths
  let A a := insert (pick a) (C a)
  have memPick a : pick a ∈ univ.image pick := mem_image_of_mem _ (mem_univ a)
  have sep : Pairwise (fun a b => Disjoint (A a) (A b)) := by
    intro a b ab
    apply disjoint_left.mpr
    intro z za zb
    rcases mem_insert.mp za with ha|ha <;> rcases mem_insert.mp zb with hb|hb
    · exact ab (pick.injective (ha.symm.trans hb))
    · exact disjoint_left.mp (fresh b) hb (ha ▸ memPick a)
    · exact disjoint_left.mp (fresh a) ha (hb ▸ memPick b)
    · exact disjoint_left.mp (apart ab).2 ha hb
  let anchors (i : Fin m) := (Function.Embedding.sectR i (Fin (r+1))).trans E
  have anchorSub i : univ.image (anchors i) ⊆ univ.image E := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem E (mem_univ (i,j))
  let vertices i := univ.image (anchors i) ∪ univ.biUnion (fun j => U (i,j))
  let colours i := univ.biUnion (fun j => A (i,j))
  have one (i : Fin m) : ∃ R : Fin (695*r+1) → Fin (2*n+1), Function.Injective R ∧
      R 0=E (i,0) ∧ R (Fin.last (695*r))=E (i,Fin.last r) ∧
      (∀ j, R j ∈ vertices i) ∧ Function.Injective (fun j : Fin (695*r) => nd n hn (R j.castSucc) (R j.succ)) ∧
      univ.image (fun j : Fin (695*r) => nd n hn (R j.castSucc) (R j.succ)) = colours i := by
    have h := KotzigPathChain.chain (nd n hn) 695 r (anchors i)
      (fun j => P (i,j)) (fun j => U (i,j)) (fun j => pi (i,j))
      (fun j => start (i,j)) (fun j => finish (i,j)) (by
        intro j a
        rcases position a with rfl|rfl|⟨b,rfl⟩
        · exact Or.inl (start _)
        · exact Or.inr (Or.inl (finish _))
        · exact Or.inr (Or.inr (mid _ _)))
      (fun j => (away _).mono_right (anchorSub i))
      (fun j k ne => (apart (fun eq => ne (congrArg Prod.snd eq))).1)
      (fun j => colInj _) (by
        intro j k ne
        rw [cols,cols]
        exact sep (fun eq => ne (congrArg Prod.snd eq)))
    simpa only [cols,anchors,Function.Embedding.trans_apply,Function.Embedding.sectR_apply,vertices,colours,A] using h
  choose R inj left right cover rainbow used using one
  have noAnchor (i j : Fin m) :
      Disjoint (univ.biUnion (fun a => U (i,a))) (univ.image (anchors j)) := by
    apply disjoint_left.mpr
    intro z hz ha
    obtain ⟨a,_,mem⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (away (i,a)) mem (anchorSub j ha)
  have sepV : Pairwise (fun i j => Disjoint (vertices i) (vertices j)) := by
    intro i j ne
    apply disjoint_union_left.mpr
    constructor <;> apply disjoint_union_right.mpr
    · refine ⟨disjoint_left.mpr ?_,(noAnchor j i).symm⟩
      intro z zi zj
      obtain ⟨a,_,ha⟩ := mem_image.mp zi
      obtain ⟨b,_,hb⟩ := mem_image.mp zj
      exact ne (congrArg Prod.fst (E.injective (ha.trans hb.symm)))
    · exact ⟨noAnchor i j,row_disjoint U (fun _ _ h => (apart h).1) ne⟩
  let d (i : Fin m) (j : Fin (695*r)) := nd n hn (R i j.castSucc) (R i j.succ)
  have dmem i j : d i j ∈ colours i := used i ▸ mem_image_of_mem _ (mem_univ j)
  refine ⟨R,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨a,b⟩ eq
    change R i j = R a b at eq
    by_cases e : i=a
    · subst a; exact Prod.ext rfl (inj i eq)
    · exact (disjoint_left.mp (sepV e) (cover i j) (eq.symm ▸ cover a b)).elim
  · intro i
    refine ⟨left i,right i,?_⟩
    intro j j0 j1
    rcases mem_union.mp (cover i j) with ha|hu
    · obtain ⟨a,_,ha⟩ := mem_image.mp ha
      change E (i,a) = R i j at ha
      rw [← ha]
      apply middle
      · intro eq; subst a; exact j0 (inj i (ha.symm.trans (left i).symm))
      · intro eq; subst a; exact j1 (inj i (ha.symm.trans (right i).symm))
    · obtain ⟨a,_,ua⟩ := mem_biUnion.mp hu
      exact inside _ ua
  · rintro ⟨i,j⟩ ⟨a,b⟩ eq
    change d i j = d a b at eq
    by_cases e : i=a
    · subst a; exact Prod.ext rfl (rainbow i eq)
    · exact (disjoint_left.mp (row_disjoint A sep e) (dmem i j) (eq.symm ▸ dmem a b)).elim
  · ext z
    constructor
    · intro hz
      obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp (dmem i j)
      rcases mem_insert.mp ha with eq|hc
      · apply mem_union_right
        change d i j ∈ univ.image pick
        rw [eq]
        exact memPick _
      · exact mem_union_left _ (mem_biUnion.mpr ⟨(i,a),mem_univ _,hc⟩)
    · intro hz
      have incl (i : Fin m) (a : Fin r) (ha : z ∈ A (i,a)) :
          z ∈ univ.image (fun ij : Fin m × Fin (695*r) => d ij.1 ij.2) := by
        have row : z ∈ colours i := mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
        rw [← used i] at row
        obtain ⟨j,_,hj⟩ := mem_image.mp row
        exact mem_image.mpr ⟨(i,j),mem_univ _,hj⟩
      rcases mem_union.mp hz with c|p
      · obtain ⟨⟨i,a⟩,_,hi⟩ := mem_biUnion.mp c
        exact incl i a (mem_insert_of_mem hi)
      · obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp p
        exact incl i a (mem_insert_self _ _)

#print axioms join
end KotzigLongPathChain
