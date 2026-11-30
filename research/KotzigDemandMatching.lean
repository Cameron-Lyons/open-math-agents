import research.KotzigLongPathLayout

/-! Force a matching containing prescribed colours inside the same random
vertex pool used for absorption in MPS Case B. -/
namespace KotzigDemandMatching
open Finset KotzigPathAbsorberSurvival KotzigRandomSwitcher

/-- A surviving 695-edge switcher of requested colour d contains a d-edge.
Choosing its endpoints inside the available pool puts the whole edge there. -/
theorem edge {n h : ℕ} (hn : 0 < n) (h100 : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h)
    (d : Fin n) (X : Finset (Fin (2*n+1))) (cap : X.card+1 ≤ h) :
    ∃ x ∈ sample.toRight \ X, ∃ y ∈ sample.toRight \ X, x ≠ y ∧ nd n hn x y = d := by
  classical
  let pool := sample.toRight \ X
  have room := (KotzigLongPathLayout.pool_sizes hn h100 sample good).2
  have count := card_le_card_sdiff_add_card (s:=sample.toRight) (t:=X)
  obtain ⟨u,v,hu,hv,uv⟩ := one_lt_card_iff.mp (show 1 < pool.card by dsimp [pool]; omega)
  let init := Fin.castLEEmb h100
  let c := init.trans (Equiv.swap (init 0) d).toEmbedding
  have c0 : c 0 = d := by
    change Equiv.swap (init 0) d (init 0) = d
    simp
  let bad := X.map (Function.Embedding.inr : Fin (2*n+1) ↪ Fin n ⊕ Fin (2*n+1))
  obtain ⟨U,C,sup,sub,clean⟩ := good u v uv c bad (by simpa [bad] using (show X.card ≤ h by omega))
  obtain ⟨P,inj,start,finish,mid,_,col⟩ := sup.path 0
  have all (j : Fin 696) : P j ∈ pool := by
    by_cases a : j.val = 0
    · rw [show j = 0 from Fin.ext a,start]; exact hu
    by_cases b : j.val = 695
    · rw [show j = 695 from Fin.ext b,finish]; exact hv
    let i : Fin 694 := ⟨j.val-1,by have := j.isLt; omega⟩
    have eq : i.castSucc.succ = j := Fin.ext (by dsimp [i]; omega)
    have mem : P j ∈ U := eq ▸ mid i
    apply mem_sdiff.mpr
    exact ⟨mem_toRight.mpr (sub (inr_mem_disjSum.mpr mem)),fun hz =>
      disjoint_left.mp clean (inr_mem_disjSum.mpr mem) (mem_map.mpr ⟨_,hz,rfl⟩)⟩
  rw [c0] at col
  obtain ⟨j,_,label⟩ := mem_image.mp (col.symm ▸ mem_insert_self d C)
  exact ⟨_,all j.castSucc,_,all j.succ,by intro eq; have hh := congrArg Fin.val (inj eq); simp at hh,label⟩

/-- A matching with each indexed colour on its prescribed edge, avoiding all
reserved vertices. This works even when the prescribed colours are outside the pool. -/
theorem matching {n h t : ℕ} (hn : 0 < n) (h100 : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h)
    (d : Fin t → Fin n) (X : Finset (Fin (2*n+1))) (cap : X.card+2*t ≤ h) :
    ∃ e : (Fin t × Bool) ↪ Fin (2*n+1), (∀ a, e a ∈ sample.toRight \ X) ∧
      ∀ i, nd n hn (e (i,false)) (e (i,true)) = d i := by
  classical
  let foot (a : Fin (2*n+1) × Fin (2*n+1)) : Finset (Fin (2*n+1)) := {a.1,a.2}
  let ok (i : Fin t) (a : Fin (2*n+1) × Fin (2*n+1)) :=
    a.1 ≠ a.2 ∧ a.1 ∈ sample.toRight \ X ∧ a.2 ∈ sample.toRight \ X ∧ nd n hn a.1 a.2 = d i
  obtain ⟨f,data,sep⟩ := KotzigSwitcher.pack foot (fun _ => (∅ : Finset Unit)) 2 0 t ok (by
    intro i used _ hi _
    have hi' := i.isLt
    have bound := card_union_le X used
    obtain ⟨a,ha,b,hb,ab,lab⟩ := edge hn h100 sample good (d i) (X ∪ used) (by omega)
    have aX := mem_sdiff.mp ha
    have bX := mem_sdiff.mp hb
    refine ⟨(a,b),⟨ab,mem_sdiff.mpr ⟨aX.1,fun hz => aX.2 (mem_union_left _ hz)⟩,
      mem_sdiff.mpr ⟨bX.1,fun hz => bX.2 (mem_union_left _ hz)⟩,lab⟩,?_,by simp,?_,by simp⟩
    · simp [foot,ab]
    · apply disjoint_left.mpr
      intro v hv vz
      rcases mem_insert.mp hv with rfl|hv
      · exact aX.2 (mem_union_right _ vz)
      · have eq : v = b := mem_singleton.mp hv
        exact bX.2 (mem_union_right _ (eq ▸ vz)))
  let endpoint (a : Fin t × Bool) := if a.2 then (f a.1).2 else (f a.1).1
  have mem (a) : endpoint a ∈ foot (f a.1) := by rcases a with ⟨i,b⟩; cases b <;> simp [endpoint,foot]
  have inj : Function.Injective endpoint := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    by_cases e : i=j
    · subst j
      have ne := (data i).1.1
      cases b <;> cases c <;> simp_all [endpoint]
    · exact (disjoint_left.mp (sep e).1 (mem (i,b)) (eq.symm ▸ mem (j,c))).elim
  refine ⟨⟨endpoint,inj⟩,?_,fun i => (data i).1.2.2.2⟩
  rintro ⟨i,b⟩
  cases b
  · exact (data i).1.2.1
  · exact (data i).1.2.2.1

theorem matching_on {n h : ℕ} {I : Type*} [Fintype I] (hn : 0 < n) (h100 : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h)
    (d : I → Fin n) (X : Finset (Fin (2*n+1))) (cap : X.card+2*Fintype.card I ≤ h) :
    ∃ e : (I × Bool) ↪ Fin (2*n+1), (∀ a, e a ∈ sample.toRight \ X) ∧
      ∀ i, nd n hn (e (i,false)) (e (i,true)) = d i := by
  classical
  let re := Fintype.equivFin I
  obtain ⟨g,inside,cols⟩ := matching hn h100 sample good (fun j => d (re.symm j)) X cap
  let e := (re.prodCongr (Equiv.refl Bool)).toEmbedding.trans g
  refine ⟨e,fun a => inside _,fun i => ?_⟩
  simpa [e] using cols (re i)

#print axioms edge
#print axioms matching
end KotzigDemandMatching
