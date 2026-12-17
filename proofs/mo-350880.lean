import OMAStatements.S_mo_350880

namespace OMA.S_mo_350880

variable {P R I : Type} [Preorder P] [Preorder R] {M : Model P R I}


structure Plan (M : Model P R I) where
  idx : Finset I
  value : I → P
  locks : ∀ i ∈ idx, ∀ a ∈ M.A, Comp (value i) a → value i ≤ a

def Bind (g : Plan M) (r : R) : Prop := ∀ i ∈ g.idx, g.value i ≤ M.col r i

def Ready (g : Plan M) : Prop :=
  ∀ (r : R), Bind g r → ∀ n, ∃ s ∈ M.D n, s ≤ r ∧ Bind g s

def Knows (g : Plan M) (L : I → Set P) : Prop :=
  ∀ i ∈ g.idx, ∀ a ∈ M.A, a ∈ L i ↔ g.value i ≤ a

def Keeps (g h : Plan M) : Prop :=
  ∀ i ∈ g.idx, i ∈ h.idx ∧ h.value i = g.value i

def Excluded (g : Plan M) (p : P) : Prop :=
  ∀ L tests, Knows g L → Visible M L tests → ¬ Master p tests

theorem Keeps.refl (g : Plan M) : Keeps g g :=
  fun _ hi => ⟨hi,rfl⟩

theorem Keeps.trans {g h k : Plan M} (hg : Keeps g h) (hh : Keeps h k) : Keeps g k :=
  fun i hi => ⟨(hh i (hg i hi).1).1, (hh i (hg i hi).1).2.trans (hg i hi).2⟩

theorem Knows.congr {g : Plan M} {L : I → Set P} (h : Knows g L) (r : R) :
    Fits M L g.idx r ↔ Bind g r := by
  constructor
  · exact fun hr i hi => (h i hi _ (M.inside r i)).mp (hr i hi)
  · exact fun hr i hi => (h i hi _ (M.inside r i)).mpr (hr i hi)

theorem hit {g : Plan M} {p : P} {i : I} (hi : i ∈ g.idx)
    (h : g.value i ≤ p) : Excluded g p := by
  intro L tests hk hv hm
  obtain ⟨a,⟨ha,hn⟩,hc⟩ := hm _ (hv.1 i) _ h
  exact hn ((hk i hi a ha).mpr (g.locks i hi a ha hc))

/-- A failed refinement test yields a projected obstruction on the old columns. -/
theorem blocked {g : Plan M} {p z : P} {i : I} (hi : i ∉ g.idx)
    (hz : z ≤ p) (lock : ∀ a ∈ M.A, Comp z a → z ≤ a)
    (r : R) (h : Bind g r) (hr : z ≤ M.col r i) (n : ℕ)
    (hn : ¬ ∃ s ∈ M.D n, s ≤ r ∧ Bind g s ∧ z ≤ M.col s i) :
    Excluded g p := by
  intro L tests hk hv hm
  have htest := hv.2 g.idx i hi n r ((hk.congr r).mpr h)
  obtain ⟨a,⟨ha,h'⟩,hc⟩ := hm _ htest _ hz
  have hza := lock a ha hc
  rcases h' with h' | ⟨s,hs,hsr,hfit,he⟩
  · exact h' ⟨z,hza,hr⟩
  · exact hn ⟨s,hs,hsr,(hk.congr s).mp hfit,he.symm ▸ hza⟩

theorem add_or_skip (g : Plan M) (hg : Ready g) (u : R) (hu : Bind g u) (p : P) :
    ∃ h : Plan M, Keeps g h ∧ Ready h ∧ Bind h u ∧ Excluded h p := by
  classical
  obtain ⟨z,hz,hlock⟩ := M.freeze p
  obtain ⟨i,hi,hf⟩ := M.fresh u g.idx
  let f := fun j => if j = i then z else g.value j
  have fe : f i = z := if_pos rfl
  have old (j) (hj : j ∈ g.idx) : f j = g.value j :=
    if_neg (fun h : j = i => hi (h ▸ hj))
  have hl : ∀ j ∈ insert i g.idx, ∀ a ∈ M.A, Comp (f j) a → f j ≤ a := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [fe]
      exact hlock
    · rw [old j h]
      exact g.locks j h
  let k : Plan M := ⟨insert i g.idx,f,hl⟩
  have hkeep : Keeps g k := fun j hj => ⟨Finset.mem_insert_of_mem hj,old j hj⟩
  have hb (r : R) : Bind k r ↔ Bind g r ∧ z ≤ M.col r i := by
    constructor
    · intro h
      refine ⟨?_,fe ▸ (show f i ≤ M.col r i from h i (Finset.mem_insert_self _ _))⟩
      intro j hj
      have ht := h j (hkeep j hj).1
      rw [(hkeep j hj).2] at ht
      exact ht
    · rintro ⟨hr,hz⟩ j hj
      change f j ≤ _
      rcases Finset.mem_insert.mp hj with he | ha
      · subst j
        rw [fe]
        exact hz
      · rw [old j ha]
        exact hr j ha
  by_cases hready : Ready k
  · refine ⟨k,hkeep,hready,(hb u).mpr ⟨hu,hf z⟩,
      hit (i := i) (Finset.mem_insert_self _ _) ?_⟩
    change f i ≤ p
    rw [fe]
    exact hz
  · refine ⟨g,Keeps.refl _,hg,hu,?_⟩
    unfold Ready at hready
    rw [not_forall] at hready
    obtain ⟨r,hr⟩ := hready
    obtain ⟨hbr,hn⟩ := Classical.not_imp.mp hr
    obtain ⟨n,hfail⟩ := not_forall.mp hn
    obtain ⟨hbg,hrz⟩ := (hb r).mp hbr
    apply blocked hi hz hlock r hbg hrz n
    rintro ⟨s,hs,hle,ht,hz'⟩
    exact hfail ⟨s,hs,hle,(hb s).mpr ⟨ht,hz'⟩⟩

end OMA.S_mo_350880

namespace OMA.S_mo_350880

variable {P R I : Type} [Preorder P] [Preorder R] {M : Model P R I}


structure State (M : Model P R I) where
  g : Plan M
  r : R
  ok : Ready g
  holds : Bind g r

theorem step (n : ℕ) (a : State M) (p : ℕ → P) :
    ∃ b : State M, Keeps a.g b.g ∧ b.r ≤ a.r ∧ b.r ∈ M.D n ∧ Excluded b.g (p n) := by
  obtain ⟨g,hk,hg,hu,he⟩ := add_or_skip a.g a.ok a.r a.holds (p n)
  obtain ⟨s,hs,hle,hb⟩ := hg _ hu n
  exact ⟨⟨g,s,hg,hb⟩,hk,hle,hs,he⟩

/-- Every frozen coordinate eventually determines exactly its trace on A.
We do not have to decide the whole generic column. -/
theorem read_plan (w : ℕ → R) (L : I → Set P) (hl : Realizes M w L)
    (hd : ∀ n, w n ∈ M.D n) (g : Plan M) (hb : ∀ n, Bind g (w n)) :
    Knows g L := by
  intro i hi a ha
  obtain ⟨n,hn⟩ := M.check i a ha
  have hwi := hl.1 n i
  have hv := hb n i hi
  rcases hn _ (hd n) with he | he
  · exact iff_of_true (hl.2.1 i _ _ hwi he) (hv.trans he)
  · exact iff_of_false (fun h => he (hl.2.2 _ _ _ hwi h)) (fun h => he ⟨_,hv,h⟩)

theorem run (M : Model P R I) (p : ℕ → P) (start : R) :
    ∃ w : ℕ → R, w 0 ≤ start ∧
      (∀ n, w (n+1) ≤ w n) ∧ (∀ n, w n ∈ M.D n) ∧
      ∀ (L : I → Set P) (tests : Set (Set P)), Realizes M w L → Visible M L tests →
        ∀ i, ¬ Master (p i) tests := by
  let g₀ : Plan M := ⟨∅,fun _ => p 0,by simp⟩
  have h₀ (r : R) : Bind g₀ r := by simp [Bind,g₀]
  have ready₀ : Ready g₀ := by
    intro r _ n
    obtain ⟨s,hs,h⟩ := M.dense n r
    exact ⟨s,hs,h,h₀ _⟩
  let a₀ : State M := ⟨g₀,start,ready₀,h₀ _⟩
  choose f hf using fun (n : ℕ) (a : State M) => step n a p
  let z : ℕ → State M := Nat.rec a₀ f
  have succ (n : ℕ) : Keeps (z n).g (z (n+1)).g ∧ (z (n+1)).r ≤ (z n).r ∧
      (z (n+1)).r ∈ M.D n ∧ Excluded (z (n+1)).g (p n) := hf n (z n)
  have persist (n m : ℕ) (h : n ≤ m) : Keeps (z n).g (z m).g ∧ (z m).r ≤ (z n).r := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨Keeps.refl _,le_rfl⟩
    | succ m _ ih => exact ⟨ih.1.trans (succ m).1, (succ m).2.1.trans ih.2⟩
  let w := fun n => (z (n+1)).r
  have hd (n) : w n ∈ M.D n := (succ n).2.2.1
  refine ⟨w,(succ 0).2.1,fun n => (succ (n+1)).2.1,hd,?_⟩
  intro L tests hl hv n
  apply (succ n).2.2.2 L tests _ hv
  apply read_plan w L hl hd
  intro m i hi
  let k := max (n+1) (m+1)
  obtain ⟨hik,he⟩ := (persist (n+1) k (le_max_left _ _)).1 i hi
  rw [← he]
  exact ((z k).holds i hik).trans (M.mono (persist (m+1) k (le_max_right _ _)).2 i)

end OMA.S_mo_350880

namespace OMA.S_mo_350880

variable {P R I : Type} [Preorder P] [Preorder R] {M : Model P R I}


theorem product {C : Type} [Preorder C] (N : Lift P C) (p : P) (hp : p ∈ N.A) :
    ∃ q ≤ p, ∀ c : C, Master (q,c) (Set.range N.D) := by
  let A := {s : P // s ∈ N.A}
  have advance (k : ℕ) (a : A) :
      ∃ b : A, b.val ≤ a.val ∧ ∃ v ∈ N.U, v ≤ (N.schedule k).2 ∧
        (b.val,v) ∈ N.D (N.schedule k).1 := by
    obtain ⟨s,hs,v,hv,hsa,hvu,h⟩ :=
      N.dense _ _ a.property _ (N.valid k)
    exact ⟨⟨s,hs⟩,hsa,v,hv,hvu,h⟩
  choose f hf using advance
  let z : ℕ → A := Nat.rec ⟨p,hp⟩ f
  obtain ⟨q,hq⟩ := N.close (fun n => (z n).val) fun k => (hf k (z k)).1
  refine ⟨q,hq 0,?_⟩
  rintro c _ ⟨n,rfl⟩ ⟨s,t⟩ hst
  obtain ⟨u,hu,hred⟩ := N.reduce t
  obtain ⟨k,hk⟩ := N.covers n u hu
  obtain ⟨v,hv,hvu,hd⟩ := (hf k (z k)).2
  rw [hk] at hvu hd
  obtain ⟨w,hwt,hwv⟩ := hred v hv hvu
  exact ⟨((z (k+1)).val,v),hd,(s,w),⟨le_rfl,hwt⟩,⟨hst.1.trans (hq (k+1)),hwv⟩⟩

end OMA.S_mo_350880

open OMA.S_mo_350880

theorem OMA.solution : type_of% @OMA.S_mo_350880.main := by
  constructor
  · intro P C _ _ N p hp
    exact OMA.S_mo_350880.product N p hp
  intro P R I O _ _ _ M start δ e b count
  obtain ⟨a,ha⟩ := count (b δ)
  obtain ⟨w,hw,hmono,hd,avoid⟩ := OMA.S_mo_350880.run M (fun i => e (a i)) start
  refine ⟨w,hw,hmono,hd,?_⟩
  intro L tests hL hvis f ρ hbound
  have bad (β) (hβ : β ≤ ρ δ) : ¬ Master (f β) tests := by
    obtain ⟨α,hα,h⟩ := hbound β hβ
    obtain ⟨n,rfl⟩ := ha α hα
    rw [← h]
    exact avoid L tests hL hvis n
  refine ⟨bad,?_⟩
  intro h
  obtain ⟨i,_⟩ := M.fresh start ∅
  obtain ⟨β,hβ,_,hm⟩ := h _ (M.inside start i)
  exact bad β hβ hm
