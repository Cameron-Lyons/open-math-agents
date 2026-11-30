import research.KotzigCoreCoordinates

/-! Vertex-disjoint, collectively rainbow cores from the Q5/Q6 layer events
and a prescribed-colour matching inside the disjoint Q1 reservoir. -/
namespace KotzigRainbowCore
open Finset KotzigRandomSwitcher KotzigFinishingLaw KotzigCoreCoordinates

theorem separate {I K U : Type*} (pool : K → Finset U)
    (apart : Pairwise (fun a b => Disjoint (pool a) (pool b)))
    (f : I → K → U) (mem : ∀ i k, f i k ∈ pool k) (inj : ∀ k, Function.Injective (fun i => f i k)) :
    Function.Injective (fun p : I × K => f p.1 p.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change f i a = f j b at eq
  by_cases h : a=b
  · subst b; exact Prod.ext (inj _ eq) rfl
  · exact (disjoint_left.mp (apart h) (mem i a) (eq.symm ▸ mem j b)).elim

theorem split_inj {I A B U : Type*} (f : I → A → U) (g : I → B → U)
    (fi : Function.Injective (fun p : I × A => f p.1 p.2))
    (gi : Function.Injective (fun p : I × B => g p.1 p.2))
    (ne : ∀ i a j b, f i a ≠ g j b) :
    Function.Injective (fun p : I × (A ⊕ B) => Sum.elim (f p.1) (g p.1) p.2) := by
  rintro ⟨i,a|b⟩ ⟨j,c|d⟩ eq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (fi (a₁:=(i,a)) (a₂:=(j,c)) eq)
    rfl
  · exact (ne i a j d eq).elim
  · exact (ne j c i b eq.symm).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (gi (a₁:=(i,b)) (a₂:=(j,d)) eq)
    rfl

structure Core {n : ℕ} (hn : 0<n) (m k : ℕ) (V : Finset (Fin (2*n+1))) (C : Finset (Fin n)) where
  path : (Fin m × Fin (k+1)) ↪ Fin (2*n+1)
  vertices : ∀ a, path a ∈ V
  rainbow : Function.Injective (fun a : Fin m × Fin k => nd n hn (path (a.1,a.2.castSucc)) (path (a.1,a.2.succ)))
  colours : ∀ (a : Fin m) (j : Fin k), nd n hn (path (a,j.castSucc)) (path (a,j.succ)) ∈ C

theorem assemble {n M t m : ℕ} (hn : 0<n)
    (W V : Finset (Fin (2*n+1))) (pools : Fin t → Finset (Fin (2*n+1)))
    (C : Finset (Fin n)) (D : Fin t × Bool → Finset (Fin n))
    (E : ((Fin (t+1) × Fin M) × Bool) ↪ Fin (2*n+1)) (c : (Fin (t+1) × Fin M) ↪ Fin n)
    (edge : ∀ i, nd n hn (E (i,false)) (E (i,true)) = c i)
    (baseV : ∀ a, E a ∈ W) (baseC : ∀ a, c a ∈ C)
    (insW : W ⊆ V) (insV : ∀ i, pools i ⊆ V) (insD : ∀ i, D i ⊆ C)
    (outV : ∀ i, Disjoint W (pools i)) (outC : ∀ a j, c a ∉ D j)
    (sepV : Pairwise (fun i j => Disjoint (pools i) (pools j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (l r e : Fin t → ℕ)
    (left : ∀ i, middle hn (pools i) (D (i,false)) M (l i))
    (right : ∀ i, middle hn (pools i) (D (i,true)) M (r i))
    (size : ∀ i, (pools i).card ≤ M+e i) (room : m+∑ i,(l i+r i+e i) ≤ M) :
    Nonempty (Core hn m (3*t+1) V C) := by
  classical
  let endAt (b : Bool) (i : Fin (t+1)) : Fin M ↪ Fin (2*n+1) :=
    ⟨fun j => E ((i,j),b),fun {_ _} eq => congrArg (fun p => p.1.2) (E.injective eq)⟩
  have away b i j : Disjoint (univ.image (endAt b j)) (pools i) :=
    (outV i).mono_left (by intro v hv; obtain ⟨a,_,rfl⟩ := mem_image.mp hv; exact baseV _)
  obtain ⟨row,z,good⟩ := KotzigMatchedPathLayers.synchronize hn pools (fun i b => D (i,b))
    (endAt false) (endAt true) l r e left right (fun i => away true i _) (fun i => away false i _) size room
  let xy (a : Fin m) (s : Fin (t+1) × Bool) := E ((s.1,row s.1 a),s.2)
  let mid (a : Fin m) (i : Fin t) := (z i a).val
  let vertex (a : Fin m) := Sum.elim (xy a) (mid a)
  have vi : Function.Injective (fun p : Fin m × Vertex t => vertex p.1 p.2) := by
    apply split_inj
    · rintro ⟨a,i,b⟩ ⟨a',i',b'⟩ eq
      obtain ⟨h,hb⟩ := Prod.mk.inj (E.injective eq)
      obtain ⟨hi,hrow⟩ := Prod.mk.inj h
      change i = i' at hi
      change b = b' at hb
      subst i'; subst b'
      exact Prod.ext ((row i).injective hrow) rfl
    · exact separate pools sepV mid (fun a i => (z i a).property) (fun i => Subtype.val_injective.comp (z i).injective)
    · intro a s b i eq
      exact disjoint_left.mp (outV i) (baseV _) (eq.symm ▸ (show mid b i ∈ pools i from (z i b).property))
  have vm (a : Fin m) (s : Vertex t) : vertex a s ∈ V := by
    cases s with
    | inl s => exact insW (baseV _)
    | inr i => exact insV i (z i a).property
  let base (a : Fin m) (i : Fin (t+1)) := c (i,row i a)
  let arm (a : Fin m) (s : Fin t × Bool) := nd n hn (vertex a (source (.inr s))) (vertex a (target (.inr s)))
  have am a (s : Fin t × Bool) : arm a s ∈ D s := by
    rcases s with ⟨i,b⟩; cases b
    · exact (good i).1 a
    · exact (good i).2.1 a
  have ai (s : Fin t × Bool) : Function.Injective (fun a => arm a s) := by
    rcases s with ⟨i,b⟩; cases b
    · exact (good i).2.2.1
    · exact (good i).2.2.2
  let col (a : Fin m) := Sum.elim (base a) (arm a)
  have ci : Function.Injective (fun p : Fin m × Edge t => col p.1 p.2) := by
    apply split_inj
    · rintro ⟨a,i⟩ ⟨b,j⟩ eq
      obtain ⟨rfl,hr⟩ := Prod.mk.inj (c.injective eq)
      exact Prod.ext ((row i).injective hr) rfl
    · exact separate D sepD arm am ai
    · intro a i b j eq
      exact outC _ j (eq.symm ▸ am b j)
  have cm (a : Fin m) (s : Edge t) : col a s ∈ C := by
    cases s with
    | inl i => exact baseC _
    | inr s => exact insD s (am a s)
  have ce (a : Fin m) (s : Edge t) : nd n hn (vertex a (source s)) (vertex a (target s)) = col a s := by
    cases s with
    | inl i => exact edge _
    | inr s => rfl
  let v := Equiv.ofBijective (@vertexPos t) (vertex_bijective t)
  let p (a : Fin m × Fin (3*t+2)) := vertex a.1 (v.symm a.2)
  have pi : Function.Injective p := by
    intro a b eq
    have h := vi (a₁:=(a.1,v.symm a.2)) (a₂:=(b.1,v.symm b.2)) eq
    exact Prod.ext (Prod.mk.inj h).1 (v.symm.injective (Prod.mk.inj h).2)
  have value a (s : Edge t) : nd n hn (p (a,(edgePos s).castSucc)) (p (a,(edgePos s).succ)) = col a s := by
    change nd n hn (vertex a (v.symm _)) (vertex a (v.symm _)) = _
    rw [← (adjacent s).1,← (adjacent s).2]
    change nd n hn (vertex a (v.symm (v _))) (vertex a (v.symm (v _))) = _
    simpa only [Equiv.symm_apply_apply] using ce a s
  refine ⟨⟨⟨p,pi⟩,fun a => vm _ _,?_,?_⟩⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ eq
    obtain ⟨s,rfl⟩ := (edge_bijective t).2 i
    obtain ⟨u,rfl⟩ := (edge_bijective t).2 j
    have h := ci (a₁:=(a,s)) (a₂:=(b,u)) ((value a s).symm.trans (eq.trans (value b u)))
    exact congrArg (fun q : Fin m × Edge t => (q.1,edgePos q.2)) h
  · intro a i
    obtain ⟨s,rfl⟩ := (edge_bijective t).2 i
    exact (value a s) ▸ cm a s

#print axioms assemble
end KotzigRainbowCore
