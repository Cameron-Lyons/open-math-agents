import research.KotzigPathComponents

/-! # Consecutive disjoint blocks in a family of vertex-disjoint paths -/
namespace KotzigWalkBlocks
open Finset SimpleGraph
variable {A J : Type*} [Fintype J] {G : SimpleGraph A}

structure Blocks (G : SimpleGraph A) (m b : ℕ) where
  v : (Fin b × Fin m) ↪ A
  chain : ∀ i (s t : Fin m), s.val+1=t.val → G.Adj (v (i,s)) (v (i,t))

/-- Each path contributes floor(length/m) blocks of m vertices. Fewer
than m positions per path are lost. Empty paths and components are allowed. -/
theorem blocks (L : J → List A) (nd : ∀ j, (L j).Nodup) (chain : ∀ j, (L j).IsChain G.Adj)
    (separate : ∀ i j a, a ∈ L i → a ∈ L j → i=j) (m : ℕ) (m0 : 0 < m) :
    ∃ b, ∃ F : Blocks G m b, (∀ k, ∃ j, F.v k ∈ L j) ∧
      (∑ j, (L j).length) ≤ b*m + Fintype.card J*m := by
  classical
  let q j := (L j).length/m
  let Idx := Σ j, Fin (q j)
  let atPos (a : Idx) (t : Fin m) := a.2.val*m+t.val
  have cap (a : Idx) (t : Fin m) : atPos a t < (L a.1).length := calc
    _ < (a.2.val+1)*m := by dsimp [atPos]; rw [Nat.succ_mul]; omega
    _ ≤ q a.1*m := Nat.mul_le_mul_right _ a.2.isLt
    _ ≤ _ := Nat.div_mul_le_self ..
  let get (z : Idx × Fin m) := (L z.1.1)[atPos z.1 z.2]'(cap ..)
  have here (a : Idx) (t : Fin m) : get (a,t) ∈ L a.1 := List.getElem_mem ..
  have inj : Function.Injective get := by
    rintro ⟨⟨j,i⟩,t⟩ ⟨⟨j',i'⟩,t'⟩ eq
    obtain rfl : j=j' := separate _ _ _ (here ⟨j,i⟩ t) (eq ▸ here ⟨j',i'⟩ t')
    have same : atPos ⟨j,i⟩ t=atPos ⟨j,i'⟩ t' := by
      exact congrArg Fin.val ((nd j).get_inj_iff.mp (show (L j).get ⟨_,cap ⟨j,i⟩ t⟩ = (L j).get ⟨_,cap ⟨j,i'⟩ t'⟩ from eq))
    change i.val*m+t.val=i'.val*m+t'.val at same
    have idx : i=i' := by
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val i'.val with h|h|h
      · have a := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at a; omega
      · exact h
      · have a := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at a; omega
    subst i'; obtain rfl : t=t' := Fin.ext (Nat.add_left_cancel same)
    rfl
  let toIdx := (Fintype.equivFin Idx).symm
  let embed : Fin (Fintype.card Idx) × Fin m ↪ A := ⟨fun z => get (toIdx z.1,z.2),by
    rintro ⟨i,t⟩ ⟨j,s⟩ e
    have same := inj e
    exact Prod.ext (toIdx.injective (congrArg Prod.fst same)) (congrArg (fun x : Idx × Fin m => x.2) same)⟩
  refine ⟨Fintype.card Idx,⟨embed,?_⟩,fun ⟨i,t⟩ => ⟨_,here (toIdx i) t⟩,?_⟩
  · intro i s t eq
    let a := toIdx i
    have step : atPos a s+1=atPos a t := by dsimp [atPos]; omega
    have good : atPos a s+1 < (L a.1).length := step ▸ cap a t
    have adj := (List.isChain_iff_getElem.mp (chain a.1)) (atPos a s) good
    change G.Adj (L a.1)[atPos a s] (L a.1)[atPos a t]
    simpa only [step] using adj
  · have one (j) : (L j).length ≤ q j*m+m := by
      have upper := Nat.lt_mul_div_succ (L j).length m0
      dsimp [q]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m] at upper; omega
    have total := sum_le_sum (s:=univ) (fun j _ => one j)
    simpa [Idx,Fintype.card_sigma,sum_add_distrib,sum_mul] using total

end KotzigWalkBlocks


