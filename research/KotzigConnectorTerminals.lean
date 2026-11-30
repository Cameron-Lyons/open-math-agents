import research.KotzigLongPathLayout

/-! Index the terminals of the three-edge connectors around a matching. -/
namespace KotzigConnectorTerminals
open Finset

private def route {m t : ℕ} :
    ((Fin m × Fin (t+1)) × Bool) ≃ (Fin m × Bool) ⊕ ((Fin m × Fin t) × Bool) where
  toFun z := if z.2 then Fin.lastCases (.inl (z.1.1,true)) (fun j => .inr ((z.1.1,j),false)) z.1.2
    else Fin.cases (.inl (z.1.1,false)) (fun j => .inr ((z.1.1,j),true)) z.1.2
  invFun := Sum.elim (fun z => if z.2 then ((z.1,Fin.last t),true) else ((z.1,0),false))
    (fun z => if z.2 then ((z.1.1,z.1.2.succ),false) else ((z.1.1,z.1.2.castSucc),true))
  left_inv z := by
    obtain ⟨⟨i,j⟩,b⟩ := z
    cases b
    · induction j using Fin.cases <;> simp
    · induction j using Fin.lastCases <;> simp
  right_inv z := by
    rcases z with ⟨i,b⟩|⟨⟨i,j⟩,b⟩ <;> cases b <;> simp

theorem layout {m t : ℕ} {V : Type*} [DecidableEq V]
    (ends : (Fin m × Bool) ↪ V) (e : ((Fin m × Fin t) × Bool) ↪ V) (pool : Finset V)
    (avail : ∀ a, e a ∈ pool \ univ.image ends) :
    ∃ T : ((Fin m × Fin (t+1)) × Bool) ↪ V,
      (∀ i, T ((i,0),false) = ends (i,false) ∧ T ((i,Fin.last t),true) = ends (i,true)) ∧
      (∀ i (j : Fin t), T ((i,j.castSucc),true) = e ((i,j),false) ∧
        T ((i,j.succ),false) = e ((i,j),true)) ∧
      (∀ i a, a ≠ 0 → T ((i,a),false) ∈ pool) ∧
      (∀ i a, a ≠ Fin.last t → T ((i,a),true) ∈ pool) := by
  classical
  let pick := Sum.elim (fun z => ends z) (fun z => e z)
  have inj : Function.Injective pick := by
    rintro (i|a) (j|b) eq
    · exact congrArg Sum.inl (ends.injective eq)
    · change ends i=e b at eq
      exact ((mem_sdiff.mp (avail b)).2 (eq ▸ mem_image_of_mem ends (mem_univ i))).elim
    · change e a=ends j at eq
      exact ((mem_sdiff.mp (avail a)).2 (eq.symm ▸ mem_image_of_mem ends (mem_univ j))).elim
    · exact congrArg Sum.inr (e.injective eq)
  let T := route.toEmbedding.trans (⟨pick,inj⟩ : _ ↪ V)
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i; simp [T,pick,route]
  · intro i j; simp [T,pick,route]
  · intro i a ne
    induction a using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ a => simpa [T,pick,route] using (mem_sdiff.mp (avail ((i,a),true))).1
  · intro i a ne
    induction a using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast a => simpa [T,pick,route] using (mem_sdiff.mp (avail ((i,a),false))).1

#print axioms layout
end KotzigConnectorTerminals
