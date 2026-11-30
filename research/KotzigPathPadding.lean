import research.KotzigGreedyCore
import research.KotzigReservedConnectors
import research.KotzigLongPathChain

/-! Attach two three-edge paths to each rainbow core while preserving global
vertex and colour injectivity. The length is increased by exactly six. -/
namespace KotzigPathPadding
open Finset KotzigRainbowCore KotzigRandomSwitcher KotzigLongPathChain

abbrev Slots (h : ℕ) := Fin h ⊕ (Bool × Fin 3)

def pos {h : ℕ} : Slots h → Fin (h+6)
  | .inl j => ⟨j.val+3,by have := j.isLt; omega⟩
  | .inr (false,j) => ⟨j.val,by have := j.isLt; omega⟩
  | .inr (true,j) => ⟨h+j.val+3,by have := j.isLt; omega⟩

theorem bijective (h : ℕ) : Function.Bijective (@pos h) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro (i|⟨b,i⟩) (j|⟨d,j⟩) eq
    all_goals try cases b
    all_goals try cases d
    all_goals
      have h' := congrArg Fin.val eq
      simp [pos] at h'
      first | (exfalso; have := i.isLt; have := j.isLt; omega) | (congr 2; apply Fin.ext; omega)
  · simp [Slots]

def connectorTag : Bool × Bool → Bool ⊕ Bool
  | (false,false) => .inl false
  | (false,true) => .inr false
  | (true,false) => .inr true
  | (true,true) => .inl true

def Q2 {n : ℕ} (hn : 0<n) (m : ℕ) (V : Finset (Fin (2*n+1))) (D : Finset (Fin n)) : Prop :=
  ∀ E : ((Fin m × Bool) × Bool) ↪ Fin (2*n+1), ∃ Q : (Fin m × Bool) → Fin 4 → Fin (2*n+1),
    Function.Injective (fun p : (Fin m × Bool) × Fin 4 => Q p.1 p.2) ∧
    (∀ i, Q i 0 = E (i,false) ∧ Q i 3 = E (i,true) ∧ Q i 1 ∈ V ∧ Q i 2 ∈ V) ∧
    Function.Injective (fun p : (Fin m × Bool) × Fin 3 => nd n hn (Q p.1 p.2.castSucc) (Q p.1 p.2.succ)) ∧
    ∀ i (j : Fin 3), nd n hn (Q i j.castSucc) (Q i j.succ) ∈ D

theorem q2_of_robust {n h m : ℕ} (hn : 0<n) (sample : Finset (Fin n ⊕ Fin (2*n+1)))
    (rob : KotzigShortConnections.Robust hn sample h) (cap : 14*m ≤ h) :
    Q2 hn m sample.toRight sample.toLeft := by
  intro E
  obtain ⟨Q,qi,ends,ci,mem⟩ := KotzigReservedConnectors.family hn sample rob E ∅ (by
    simp only [card_empty,zero_add,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega)
  exact ⟨Q,qi,ends,ci,fun i j => (mem_sdiff.mp (mem i j)).1⟩

theorem pad {n k m : ℕ} (hn : 0<n) (hk : 0<k)
    (V V₀ : Finset (Fin (2*n+1))) (C D : Finset (Fin n))
    (core : Core hn m k V C) (q2 : Q2 hn m V₀ D) (vsep : Disjoint V V₀) (csep : Disjoint C D)
    (T : (Fin m × Bool) ↪ Fin (2*n+1)) (out : ∀ a, T a ∉ V) :
    ∃ used ⊆ C ∪ D, Paths hn m (k+6) (fun a => T (a,false)) (fun a => T (a,true)) (V ∪ V₀) used := by
  classical
  let tip (b : Bool) : Fin (k+1) := if b then Fin.last k else 0
  have ti : Function.Injective tip := by
    intro b d eq
    cases b <;> cases d <;> simp_all [tip,Fin.ext_iff]
  let orig (a : Fin m) (b : Bool) := T (a,b)
  let endCore (a : Fin m) (b : Bool) := core.path (a,tip b)
  have ji := split_inj orig endCore T.injective (by
    rintro ⟨a,b⟩ ⟨j,d⟩ eq
    have h := Prod.mk.inj (core.path.injective eq)
    exact Prod.ext h.1 (ti h.2)) (by
    intro a b j d eq
    apply out (a,b)
    change orig a b ∈ V
    rw [eq]; exact core.vertices _)
  let termFn (p : (Fin m × Bool) × Bool) := Sum.elim (orig p.1.1) (endCore p.1.1) (connectorTag (p.1.2,p.2))
  let E : ((Fin m × Bool) × Bool) ↪ Fin (2*n+1) := ⟨termFn,by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨j,d⟩,f⟩ eq
    have h := Prod.mk.inj (ji (a₁:=(a,connectorTag (b,c))) (a₂:=(j,connectorTag (d,f))) eq)
    have tg : Function.Injective connectorTag := by decide
    have z := Prod.mk.inj (tg h.2)
    exact Prod.ext (Prod.ext h.1 z.1) z.2⟩
  obtain ⟨Q,qi,ends,rc,dc⟩ := q2 E
  let outside (a : Fin m) (s : Bool × Fin 3) := Q (a,s.1) (if s.1 then s.2.succ else s.2.castSucc)
  have oi : Function.Injective (fun p : Fin m × (Bool × Fin 3) => outside p.1 p.2) := by
    rintro ⟨a,b,i⟩ ⟨a',d,j⟩ eq
    have h := Prod.mk.inj (qi eq)
    obtain ⟨ha,hb⟩ := Prod.mk.inj h.1
    change b=d at hb
    subst d
    have ij : i=j := by
      cases b
      · exact Fin.castSucc_injective _ h.2
      · exact Fin.succ_injective _ h.2
    exact Prod.ext ha (Prod.ext rfl ij)
  let vertex (a : Fin m) := Sum.elim (fun j => core.path (a,j)) (outside a)
  have sep a (i : Fin (k+1)) b (s : Bool × Fin 3) : core.path (a,i) ≠ outside b s := by
    rintro eq
    have v := core.vertices (a,i)
    rcases s with ⟨d,j⟩
    cases d <;> fin_cases j
    · exact out (b,false) ((eq.trans (ends (b,false)).1) ▸ v)
    · exact disjoint_left.mp vsep v (eq.symm ▸ (ends (b,false)).2.2.1)
    · exact disjoint_left.mp vsep v (eq.symm ▸ (ends (b,false)).2.2.2)
    · exact disjoint_left.mp vsep v (eq.symm ▸ (ends (b,true)).2.2.1)
    · exact disjoint_left.mp vsep v (eq.symm ▸ (ends (b,true)).2.2.2)
    · exact out (b,true) ((eq.trans (ends (b,true)).2.1) ▸ v)
  have vi := split_inj (fun a j => core.path (a,j)) outside core.path.injective oi sep
  let e := Equiv.ofBijective (@pos (k+1)) (bijective (k+1))
  let P (a : Fin m) (j : Fin (k+6+1)) := vertex a (e.symm j)
  have eval (a : Fin m) (s : Slots (k+1)) : P a (pos s) = vertex a s := by
    change vertex a (e.symm (e s)) = _; rw [Equiv.symm_apply_apply]
  let ccore (a : Fin m) (j : Fin k) := nd n hn (core.path (a,j.castSucc)) (core.path (a,j.succ))
  let side (a : Fin m) (s : Bool × Fin 3) := nd n hn (Q (a,s.1) s.2.castSucc) (Q (a,s.1) s.2.succ)
  let col (a : Fin m) := Sum.elim (ccore a) (side a)
  have ci := split_inj ccore side core.rainbow (by
    rintro ⟨a,b,i⟩ ⟨j,d,f⟩ eq
    have h := Prod.mk.inj (rc eq)
    have h' := Prod.mk.inj h.1
    exact Prod.ext h'.1 (Prod.ext h'.2 h.2)) (by
    intro a i b j eq
    exact disjoint_left.mp csep (core.colours _ _) (eq.symm ▸ (show side b j ∈ D from dc _ _)))
  have value a (s : Slots k) : nd n hn (P a (pos s).castSucc) (P a (pos s).succ) = col a s := by
    rcases s with j|⟨b,j⟩
    · change nd n hn (P a (pos (.inl j.castSucc))) (P a (pos (.inl j.succ))) = _
      rw [eval,eval]; rfl
    · cases b <;> fin_cases j
      all_goals dsimp [col,Sum.elim,side]
      · change nd n hn (P a (pos (.inr (false,0)))) (P a (pos (.inr (false,1)))) = _
        rw [eval,eval]; rfl
      · change nd n hn (P a (pos (.inr (false,1)))) (P a (pos (.inr (false,2)))) = _
        rw [eval,eval]; rfl
      · change nd n hn (P a (pos (.inr (false,2)))) (P a (pos (.inl 0))) = _
        rw [eval,eval]; exact congrArg (nd n hn _) (ends (a,false)).2.1.symm
      · change nd n hn (P a (pos (.inl (Fin.last k)))) (P a (pos (.inr (true,0)))) = _
        rw [eval,eval]; exact congrArg (fun u => nd n hn u _) (ends (a,true)).1.symm
      · change nd n hn (P a (pos (.inr (true,0)))) (P a (pos (.inr (true,1)))) = _
        rw [eval,eval]; rfl
      · change nd n hn (P a (pos (.inr (true,1)))) (P a (pos (.inr (true,2)))) = _
        rw [eval,eval]; rfl
  let colours (p : Fin m × Fin (k+6)) := nd n hn (P p.1 p.2.castSucc) (P p.1 p.2.succ)
  refine ⟨univ.image colours,?_,P,?_,?_,?_,rfl⟩
  · intro d hd
    obtain ⟨⟨a,j⟩,_,rfl⟩ := mem_image.mp hd
    obtain ⟨s,rfl⟩ := (bijective k).2 j
    change nd n hn _ _ ∈ _
    rw [value]; cases s with
    | inl j => exact mem_union_left _ (core.colours _ _)
    | inr s => exact mem_union_right _ (dc _ _)
  · intro p q eq
    have h := Prod.mk.inj (vi (a₁:=(p.1,e.symm p.2)) (a₂:=(q.1,e.symm q.2)) eq)
    exact Prod.ext h.1 (e.symm.injective h.2)
  · intro a
    refine ⟨(eval a (.inr (false,0))).trans (ends (a,false)).1,?_,?_⟩
    · have h : pos (h:=k+1) (.inr (true,2)) = Fin.last (k+6) := Fin.ext (by rfl)
      rw [← h,eval]; exact (ends (a,true)).2.1
    · intro j h₀ h₁
      obtain ⟨s,rfl⟩ := (bijective (k+1)).2 j
      rw [eval]
      rcases s with i|⟨b,i⟩
      · exact mem_union_left _ (core.vertices _)
      · cases b <;> fin_cases i
        · exact (h₀ rfl).elim
        · exact mem_union_right _ (ends (a,false)).2.2.1
        · exact mem_union_right _ (ends (a,false)).2.2.2
        · exact mem_union_right _ (ends (a,true)).2.2.1
        · exact mem_union_right _ (ends (a,true)).2.2.2
        · exact (h₁ (Fin.ext (by rfl))).elim
  · rintro ⟨a,i⟩ ⟨b,j⟩ eq
    obtain ⟨s,rfl⟩ := (bijective k).2 i
    obtain ⟨u,rfl⟩ := (bijective k).2 j
    have h := ci (a₁:=(a,s)) (a₂:=(b,u)) ((value a s).symm.trans (eq.trans (value b u)))
    exact congrArg (fun p : Fin m × Slots k => (p.1,pos p.2)) h

#print axioms q2_of_robust
#print axioms pad
end KotzigPathPadding
