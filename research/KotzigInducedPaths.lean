import research.KotzigInducedStages

/-! # Transporting the short-path stage back to the ambient graph -/
namespace KotzigInducedStages
open Finset SimpleGraph KotzigPathExtension KotzigTreeSplitting

theorem joined_congr {I J : Type*} (e : I ≃ J) (R : I → I → Prop) (S : J → J → Prop)
    (adj : ∀ i j, S (e i) (e j) ↔ R i j) {b : ℕ} (u v : Fin b → I)
    (a c : I ⊕ (Fin b × Bool)) :
    let m := Equiv.sumCongr e (Equiv.refl (Fin b × Bool))
    Joined S (e ∘ u) (e ∘ v) (m a) (m c) ↔ Joined R u v a c := by
  let m := Equiv.sumCongr e (Equiv.refl (Fin b × Bool))
  have ep (i s) : (m (endpoints u v i s).1,m (endpoints u v i s).2)=
      endpoints (e ∘ u) (e ∘ v) i s := by cases s <;> rfl
  constructor
  · intro h
    rcases h with ⟨i,j,edge,ai,cj⟩|⟨i,s,h|h⟩
    · refine Or.inl ⟨e.symm i,e.symm j,(adj _ _).mp (by simpa using edge),?_,?_⟩
      · apply m.injective; simpa [m] using ai
      · apply m.injective; simpa [m] using cj
    · have eq := h.trans (ep i s).symm
      exact Or.inr ⟨i,s,Or.inl (Prod.ext (m.injective (congrArg Prod.fst eq))
        (m.injective (congrArg Prod.snd eq)))⟩
    · have eq := h.trans (ep i s).symm
      exact Or.inr ⟨i,s,Or.inr (Prod.ext (m.injective (congrArg Prod.fst eq))
        (m.injective (congrArg Prod.snd eq)))⟩
  · intro h
    rcases h with ⟨i,j,edge,rfl,rfl⟩|⟨i,s,h|h⟩
    · exact Or.inl ⟨e i,e j,(adj _ _).mpr edge,rfl,rfl⟩
    · exact Or.inr ⟨i,s,Or.inl ((congrArg (fun z => (m z.1,m z.2)) h).trans (ep i s))⟩
    · exact Or.inr ⟨i,s,Or.inr ((congrArg (fun z => (m z.1,m z.2)) h).trans (ep i s))⟩

theorem paths {A : Type*} [DecidableEq A] (G : SimpleGraph A) {K : Finset A}
    (R S : Finset K) {b : ℕ} (h : AddsPaths (G.induce (K : Set A)) b R S) :
    AddsPaths G b (lift R) (lift S) := by
  classical
  obtain ⟨u,v,e,left,inj,adj⟩ := h
  let m := Equiv.sumCongr (equiv R) (Equiv.refl (Fin b × Bool))
  let e' := m.symm.trans (e.trans (equiv S))
  refine ⟨equiv R ∘ u,equiv R ∘ v,e',?_,?_,?_⟩
  · intro a
    change (e (.inl ((equiv R).symm a))).val.val=a.val
    rw [left,equiv_symm_val]
  · intro x y eq
    apply inj
    apply (equiv R).injective
    simpa only [Function.comp_apply,apply_ite] using eq
  · intro a c
    change (G.induce (K : Set A)).Adj (e (m.symm a)).val (e (m.symm c)).val ↔ _
    apply (adj (m.symm a) (m.symm c)).trans
    have h := joined_congr (equiv R)
      (fun x y : R => (G.induce (K : Set A)).Adj x.val y.val)
      (fun x y : lift R => G.Adj x.val y.val) (fun _ _ => Iff.rfl) u v (m.symm a) (m.symm c)
    convert h.symm using 1 <;> simp [m]

end KotzigInducedStages
