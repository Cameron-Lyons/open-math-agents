import research.KotzigLongPathChain
import Mathlib.Logic.Equiv.Fin.Basic

/-! Interleave t prescribed edges with t+1 length-three connectors. The
resulting paths have length 4t+3. Each connector contributes all four vertices. -/
namespace KotzigInterleavedPaths
open Finset KotzigLongPathChain KotzigRandomSwitcher

private def index (t : ℕ) : Fin (t+1) × Fin 4 ≃ Fin (4*t+3+1) :=
  finProdFinEquiv.trans (finCongr (by omega))
private theorem val_index (t : ℕ) (a : Fin (t+1)) (j : Fin 4) :
    ((index t (a,j)).val) = j.val+4*a.val := rfl
private def short {t : ℕ} (a : Fin (t+1)) (j : Fin 3) : Fin (4*t+3) :=
  ⟨j.val+4*a.val,by have := a.isLt; have := j.isLt; omega⟩
private def bridge {t : ℕ} (a : Fin t) : Fin (4*t+3) :=
  ⟨3+4*a.val,by have := a.isLt; omega⟩
private theorem cases_edge {t : ℕ} (s : Fin (4*t+3)) :
    (∃ a j, s = short a j) ∨ ∃ a, s = bridge a := by
  have h := s.isLt
  by_cases last : s.val % 4 = 3
  · exact Or.inr ⟨⟨s.val/4,by omega⟩,Fin.ext (by dsimp [bridge]; omega)⟩
  · exact Or.inl ⟨⟨s.val/4,by omega⟩,⟨s.val%4,by omega⟩,Fin.ext (by dsimp [short]; omega)⟩

theorem stitch {n m t : ℕ} (hn : 0 < n)
    (Q : Fin m × Fin (t+1) → Fin 4 → Fin (2*n+1))
    (jointInj : Function.Injective (fun z : (Fin m × Fin (t+1)) × Fin 4 => Q z.1 z.2))
    (D : (Fin m × Fin t) ↪ Fin n)
    (bridgeColour : ∀ i j, nd n hn (Q (i,j.castSucc) 3) (Q (i,j.succ) 0) = D (i,j))
    (shortColour : Function.Injective (fun z : (Fin m × Fin (t+1)) × Fin 3 =>
      nd n hn (Q z.1 z.2.castSucc) (Q z.1 z.2.succ)))
    (fresh : ∀ a (j : Fin 3), nd n hn (Q a j.castSucc) (Q a j.succ) ∉ univ.image D)
    (pool : Finset (Fin (2*n+1)))
    (inside : ∀ i a j, (a,j) ≠ (0,0) → (a,j) ≠ (Fin.last t,3) → Q (i,a) j ∈ pool) :
    Paths hn m (4*t+3) (fun i => Q (i,0) 0) (fun i => Q (i,Fin.last t) 3) pool
      (univ.image D ∪ univ.image (fun z : (Fin m × Fin (t+1)) × Fin 3 =>
        nd n hn (Q z.1 z.2.castSucc) (Q z.1 z.2.succ))) := by
  classical
  let P (i : Fin m) (s : Fin (4*t+3+1)) :=
    Q (i,((index t).symm s).1) ((index t).symm s).2
  have atCoord i a j : P i (index t (a,j)) = Q (i,a) j := by simp [P]
  have zero : index t (0,0) = 0 := Fin.ext (by rw [val_index]; simp)
  have last : index t (Fin.last t,3) = Fin.last (4*t+3) := Fin.ext (by rw [val_index]; simp; omega)
  let colour (i : Fin m) (s : Fin (4*t+3)) := nd n hn (P i s.castSucc) (P i s.succ)
  let label (z : (Fin m × Fin (t+1)) × Fin 3) := nd n hn (Q z.1 z.2.castSucc) (Q z.1 z.2.succ)
  have shortLabel i a j : colour i (short a j) = label ((i,a),j) := by
    have l : (short a j).castSucc = index t (a,j.castSucc) := Fin.ext (by rw [val_index]; rfl)
    have r : (short a j).succ = index t (a,j.succ) := Fin.ext (by rw [val_index]; dsimp [short]; omega)
    simp only [colour,l,r,atCoord,label]
  have longLabel i a : colour i (bridge a) = D (i,a) := by
    have l : (bridge a).castSucc = index t (a.castSucc,3) := Fin.ext (by rw [val_index]; rfl)
    have r : (bridge a).succ = index t (a.succ,0) := Fin.ext (by rw [val_index]; dsimp [bridge]; omega)
    simp only [colour,l,r,atCoord,bridgeColour]
  refine ⟨P,?_,?_,?_,?_⟩
  · rintro ⟨i,s⟩ ⟨j,b⟩ eq
    have hh : ((i,((index t).symm s).1),((index t).symm s).2) =
        ((j,((index t).symm b).1),((index t).symm b).2) := jointInj eq
    have ij : i = j := congrArg (fun z => z.1.1) hh
    have aa : ((index t).symm s).1 = ((index t).symm b).1 := congrArg (fun z => z.1.2) hh
    have jj : ((index t).symm s).2 = ((index t).symm b).2 := congrArg (fun z => z.2) hh
    exact Prod.ext ij ((index t).symm.injective (Prod.ext aa jj))
  · intro i
    refine ⟨zero ▸ atCoord i 0 0,last ▸ atCoord i (Fin.last t) 3,?_⟩
    intro s s0 s1
    apply inside
    · intro eq
      exact s0 (((index t).apply_symm_apply s).symm.trans ((congrArg (index t) eq).trans zero))
    · intro eq
      exact s1 (((index t).apply_symm_apply s).symm.trans ((congrArg (index t) eq).trans last))
  · rintro ⟨i,s⟩ ⟨j,b⟩ eq
    change colour i s = colour j b at eq
    rcases cases_edge s with ⟨a,l,rfl⟩|⟨a,rfl⟩ <;> rcases cases_edge b with ⟨c,v,rfl⟩|⟨c,rfl⟩
    · rw [shortLabel,shortLabel] at eq
      have hh := shortColour (show label ((i,a),l) = label ((j,c),v) from eq)
      obtain ⟨pp,rfl⟩ := Prod.mk.inj hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pp
      rfl
    · rw [shortLabel,longLabel] at eq
      exfalso; apply fresh (i,a) l; change label ((i,a),l) ∈ _; rw [eq]; exact mem_image_of_mem D (mem_univ _)
    · rw [longLabel,shortLabel] at eq
      exfalso; apply fresh (j,c) v; change label ((j,c),v) ∈ _; rw [←eq]; exact mem_image_of_mem D (mem_univ _)
    · rw [longLabel,longLabel] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (D.injective eq)
      rfl
  · ext z
    constructor
    · intro hz
      obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hz
      change colour i s ∈ univ.image D ∪ univ.image label
      rcases cases_edge s with ⟨a,j,rfl⟩|⟨a,rfl⟩
      · rw [shortLabel]; exact mem_union_right _ (mem_image_of_mem label (mem_univ _))
      · rw [longLabel]; exact mem_union_left _ (mem_image_of_mem D (mem_univ _))
    · intro hz
      rcases mem_union.mp hz with hd|hc
      · obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hd
        exact mem_image.mpr ⟨(i,bridge a),mem_univ _,longLabel i a⟩
      · obtain ⟨⟨⟨i,a⟩,j⟩,_,rfl⟩ := mem_image.mp hc
        exact mem_image.mpr ⟨(i,short a j),mem_univ _,shortLabel i a j⟩

#print axioms stitch
end KotzigInterleavedPaths
