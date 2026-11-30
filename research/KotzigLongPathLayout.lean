import research.KotzigPathAbsorberSurvival
import Mathlib.Data.Fintype.EquivFin

/-! Select all intermediate junctions for a family of long rainbow paths.
Robustness against adaptive deletion already forces both sampled pools to be large. -/
namespace KotzigLongPathLayout
open Finset KotzigPathAbsorberSurvival

theorem pool_sizes {n h : ℕ} (hn : 0 < n) (hn' : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h) :
    h < sample.toLeft.card ∧ h < sample.toRight.card := by
  classical
  let c : Fin 100 ↪ Fin n := Fin.castLEEmb hn'
  let u : Fin (2*n+1) := ⟨0,by omega⟩
  let v : Fin (2*n+1) := ⟨1,by omega⟩
  have uv : u ≠ v := by intro eq; have := congrArg Fin.val eq; simp [u,v] at this
  constructor
  · by_contra! small
    let bad := sample.toLeft.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin (2*n+1))
    obtain ⟨U,C,sup,sub,clean⟩ := good u v uv c bad (by simpa [bad] using small)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < C.card by rw [sup.colours]; decide)
    have stored := sub (inl_mem_disjSum.mpr ha)
    exact disjoint_left.mp clean (inl_mem_disjSum.mpr ha)
      (mem_map.mpr ⟨a,mem_toLeft.mpr stored,rfl⟩)
  · by_contra! small
    let bad := sample.toRight.map (Function.Embedding.inr : Fin (2*n+1) ↪ Fin n ⊕ Fin (2*n+1))
    obtain ⟨U,C,sup,sub,clean⟩ := good u v uv c bad (by simpa [bad] using small)
    obtain ⟨P,_,_,_,mid,_,_⟩ := sup.path 0
    have ha := mid 0
    have stored := sub (inr_mem_disjSum.mpr ha)
    exact disjoint_left.mp clean (inr_mem_disjSum.mpr ha)
      (mem_map.mpr ⟨_,mem_toRight.mpr stored,rfl⟩)

private def slot (r : ℕ) : Fin (r+2) ≃ Bool ⊕ Fin r where
  toFun := Fin.cases (.inl false) (Fin.lastCases (.inl true) (fun j => .inr j))
  invFun := Sum.elim (fun b => if b then Fin.last (r+1) else 0) (fun j => j.castSucc.succ)
  left_inv j := by
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      induction j using Fin.lastCases with
      | last => simp [← Fin.succ_last]
      | cast i => simp
  right_inv x := by
    rcases x with b | j
    · cases b <;> simp [← Fin.succ_last]
    · simp

/-- For each row, extend two prescribed terminals by r sampled internal
junctions. All new and prescribed junctions are distinct across all rows. -/
theorem layout {V : Type*} [DecidableEq V] {m r : ℕ} (ends : (Fin m × Bool) ↪ V)
    (pool : Finset V) (room : m*r+2*m ≤ pool.card) :
    ∃ E : (Fin m × Fin (r+2)) ↪ V,
      (∀ i, E (i,0) = ends (i,false) ∧ E (i,Fin.last (r+1)) = ends (i,true)) ∧
      ∀ i j, j ≠ 0 → j ≠ Fin.last (r+1) → E (i,j) ∈ pool := by
  classical
  let old := univ.image ends
  have oldSize : old.card = 2*m := by simp [old,card_image_of_injective _ ends.injective,Nat.mul_comm]
  have cap := card_le_card_sdiff_add_card (s:=pool) (t:=old)
  obtain ⟨junction⟩ : Nonempty ((Fin m × Fin r) ↪ ↥(pool \ old)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let use (z : Fin m × (Bool ⊕ Fin r)) : V :=
    match z.2 with
    | .inl b => ends (z.1,b)
    | .inr j => (junction (z.1,j)).val
  have fresh (i : Fin m) (j : Fin r) := (mem_sdiff.mp (junction (i,j)).property).2
  have useInj : Function.Injective use := by
    rintro ⟨i,b|j⟩ ⟨i',b'|j'⟩ eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ends.injective eq)
      rfl
    · change ends (i,b) = (junction (i',j')).val at eq
      exact (fresh i' j' (eq ▸ mem_image_of_mem ends (mem_univ (i,b)))).elim
    · change (junction (i,j)).val = ends (i',b') at eq
      exact (fresh i j (eq.symm ▸ mem_image_of_mem ends (mem_univ (i',b')))).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (junction.injective (Subtype.ext eq))
      rfl
  let E := ((Equiv.prodCongr (Equiv.refl (Fin m)) (slot r)).toEmbedding).trans ⟨use,useInj⟩
  refine ⟨E,fun i => ⟨rfl,?_⟩,?_⟩
  · change use (i,slot r (Fin.last (r+1))) = _
    simp [slot,use,← Fin.succ_last]
  · intro i j hj hj'
    induction j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      induction j using Fin.lastCases with
      | last => exact (hj' rfl).elim
      | cast a =>
        change use (i,slot r a.castSucc.succ) ∈ pool
        simpa [use,slot] using (mem_sdiff.mp (junction (i,a)).property).1

#print axioms pool_sizes
#print axioms layout
end KotzigLongPathLayout
