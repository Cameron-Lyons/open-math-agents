import research.KotzigShortConnections
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-! Build disjoint three-edge connectors in a sampled pool while reserving
all colours assigned to the edges that will connect successive paths. -/
namespace KotzigReservedConnectors
open Finset KotzigShortPathPack KotzigRandomSwitcher KotzigShortConnections

private def vertices {n : ℕ} (p : Path₃ n) (j : Fin 4) := [p.u,p.x,p.y,p.v].get j

/-- The full vertex and colour maps are injective across the family.
Only interiors must be sampled; the prescribed terminals can be anywhere. -/
theorem family {n h : ℕ} {I : Type*} [Fintype I] (hn : 0 < n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : Robust hn sample h)
    (E : (I × Bool) ↪ Fin (2*n+1)) (D : Finset (Fin n)) (budget : D.card+7*Fintype.card I ≤ h) :
    ∃ Q : I → Fin 4 → Fin (2*n+1),
      Function.Injective (fun z : I × Fin 4 => Q z.1 z.2) ∧
      (∀ i, Q i 0 = E (i,false) ∧ Q i 3 = E (i,true) ∧ Q i 1 ∈ sample.toRight ∧ Q i 2 ∈ sample.toRight) ∧
      Function.Injective (fun z : I × Fin 3 => nd n hn (Q z.1 z.2.castSucc) (Q z.1 z.2.succ)) ∧
      ∀ i (j : Fin 3), nd n hn (Q i j.castSucc) (Q i j.succ) ∈ sample.toLeft \ D := by
  classical
  let veto := D.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin (2*n+1))
  let available := sample \ veto
  have robust : Robust hn available (h-D.card) := by
    intro u v uv B sz
    have unionBound := card_union_le B veto
    obtain ⟨P,l,r,val,sub,dis⟩ := good u v uv (B ∪ veto) (by
      have vc : veto.card = D.card := card_map _
      omega)
    exact ⟨P,l,r,val,fun z hz => mem_sdiff.mpr ⟨sub hz,fun bad =>
      disjoint_left.mp dis hz (mem_union_right _ bad)⟩,dis.mono_right subset_union_left⟩
  let e := Fintype.equivFin I
  let u (a : Fin (Fintype.card I)) := E (e.symm a,false)
  let v (a : Fin (Fintype.card I)) := E (e.symm a,true)
  have ne a : u a ≠ v a := by intro eq; have h := congrArg Prod.snd (E.injective eq); contradiction
  obtain ⟨P,ok,sep⟩ := connect hn available (h-D.card) (Fintype.card I) robust (by omega) u v ne
  let p (i : I) := P (e i)
  let Q (i : I) := vertices (p i)
  have point i : Function.Injective (Q i) := List.nodup_iff_injective_get.mp (ok (e i)).2.2.1.distinct
  have L i : Q i 0 = E (i,false) := by change (P (e i)).u = _; simpa [u] using (ok (e i)).1
  have R i : Q i 3 = E (i,true) := by change (P (e i)).v = _; simpa [v] using (ok (e i)).2.1
  have intern (i) : Q i 1 ∈ KotzigShortPathPack.inner (p i) ∧ Q i 2 ∈ KotzigShortPathPack.inner (p i) := by simp [Q,vertices,KotzigShortPathPack.inner]
  have either i (j : Fin 4) : (∃ b, Q i j = E (i,b)) ∨ Q i j ∈ KotzigShortPathPack.inner (p i) := by
    fin_cases j
    · exact Or.inl ⟨false,L i⟩
    · exact Or.inr (intern i).1
    · exact Or.inr (intern i).2
    · exact Or.inl ⟨true,R i⟩
  have term i (b : Bool) : E (i,b) ∈ univ.image u ∪ univ.image v := by
    cases b
    · apply mem_union_left; exact mem_image.mpr ⟨e i,mem_univ _,by simp [u]⟩
    · apply mem_union_right; exact mem_image.mpr ⟨e i,mem_univ _,by simp [v]⟩
  have sampled i {z} (hz : z ∈ KotzigShortPathPack.inner (p i)) : z ∈ sample.toRight :=
    mem_toRight.mpr (mem_sdiff.mp ((ok (e i)).2.2.2.1 (inr_mem_disjSum.mpr hz))).1
  let d i (j : Fin 3) := nd n hn (Q i j.castSucc) (Q i j.succ)
  have dpal i j : d i j ∈ palette hn (p i) := by fin_cases j <;> simp [d,Q,vertices,palette]
  have dinj i : Function.Injective (d i) := by
    let p' := p i
    let ds := [nd n hn p'.u p'.x,nd n hn p'.x p'.y,nd n hn p'.y p'.v]
    have eq : d i = fun j => ds.get j := by funext j; fin_cases j <;> rfl
    rw [eq]
    exact List.nodup_iff_injective_get.mp (ok (e i)).2.2.1.rainbow
  refine ⟨Q,?_,fun i => ⟨L i,R i,sampled _ (intern i).1,sampled _ (intern i).2⟩,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨a,b⟩ eq
    change Q i j = Q a b at eq
    by_cases same : i=a
    · subst a; exact Prod.ext rfl (point i eq)
    exfalso
    rcases either i j with ⟨s,hs⟩|hs <;> rcases either a b with ⟨r,hr⟩|hr
    · exact same (congrArg Prod.fst (E.injective (hs.symm.trans (eq.trans hr))))
    · exact disjoint_left.mp (ok (e a)).2.2.2.2 hr ((eq.symm.trans hs) ▸ term i s)
    · exact disjoint_left.mp (ok (e i)).2.2.2.2 hs ((eq.trans hr) ▸ term a r)
    · exact disjoint_left.mp (sep (fun q => same (e.injective q)))
        (inr_mem_disjSum.mpr hs) (inr_mem_disjSum.mpr (eq.symm ▸ hr))
  · rintro ⟨i,j⟩ ⟨a,b⟩ eq
    change d i j = d a b at eq
    by_cases same : i=a
    · subst a; exact Prod.ext rfl (dinj i eq)
    · exact (disjoint_left.mp (sep (fun q => same (e.injective q)))
        (inl_mem_disjSum.mpr (dpal i j)) (inl_mem_disjSum.mpr (eq.symm ▸ dpal a b))).elim
  · intro i j
    have got := mem_sdiff.mp ((ok (e i)).2.2.2.1 (inl_mem_disjSum.mpr (dpal i j)))
    exact mem_sdiff.mpr ⟨mem_toLeft.mpr got.1,fun bad => got.2 (mem_map.mpr ⟨_,bad,rfl⟩)⟩

#print axioms family
end KotzigReservedConnectors
