import OMAStatements.S_mo_264311
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Zorn

namespace OMA.S_mo_264311

variable {I : Type} {p q r : Cond I} {s t u v : Word} {T V : Tree}

theorem Below.refl (p : Cond I) : Below p p := fun _ => Set.Subset.rfl

theorem Below.trans (h : Below p q) (k : Below q r) : Below p r :=
  fun i _ hs => k i (h i hs)

theorem Tree.eq_of_nodes {S T : Tree} (h : S.nodes = T.nodes) : S = T := by
  cases S
  cases T
  simp_all

def Meet (s t : Word) := s <+: t ∨ t <+: s

theorem Meet.before (h : Meet t v) (hs : s <+: t) (hu : u <+: v) : Meet s u := by
  rcases h with h | h
  · exact List.prefix_or_prefix_of_prefix (hs.trans h) hu
  · exact List.prefix_or_prefix_of_prefix hs (hu.trans h)

theorem Meet.forward (h : Meet s t) (le : s.length ≤ t.length) : s <+: t := by
  rcases h with h | h
  · exact h
  · rw [h.eq_of_length (le_antisymm h.length_le le)]

theorem Tree.extendOne (T : Tree) (s : Word) (hs : s ∈ T.nodes) :
    ∃ x, s ++ [x] ∈ T.nodes := by
  obtain ⟨t,⟨u,rfl⟩,ht⟩ := T.split s hs
  have h : s ++ (u ++ [true]) ∈ T.nodes := by rw [← List.append_assoc]; exact ht _
  cases u with
  | nil => exact ⟨_,h⟩
  | cons a w => exact ⟨a,T.down ⟨w ++ [true],by simp⟩ h⟩

theorem Tree.level (T : Tree) (m : ℕ) : ∃ s ∈ T.nodes, s.length = m := by
  induction m with
  | zero => exact ⟨[],T.root,rfl⟩
  | succ m ih =>
    obtain ⟨s,hs,hm⟩ := ih
    obtain ⟨x,hx⟩ := T.extendOne s hs
    exact ⟨_,hx,by simp [hm]⟩

def Fixes (T : Tree) (s : Word) := ∀ t ∈ T.nodes, Meet s t

theorem Fixes.mem (h : Fixes T s) : s ∈ T.nodes := by
  obtain ⟨t,ht,hl⟩ := T.level s.length
  exact T.down ((h t ht).forward hl.ge) ht

def cone (T : Tree) (s : Word) (hs : s ∈ T.nodes) : Tree where
  nodes := {t | t ∈ T.nodes ∧ Meet s t}
  root := ⟨T.root,Or.inr List.nil_prefix⟩
  down := by
    intro t u tu hu
    exact ⟨T.down tu hu.1,hu.2.before (List.prefix_refl _) tu⟩
  split := by
    intro t ht
    obtain ⟨v,hv,sv,tv⟩ : ∃ v ∈ T.nodes, s <+: v ∧ t <+: v := by
      rcases ht.2 with st | ts
      · exact ⟨t,ht.1,st,List.prefix_refl _⟩
      · exact ⟨s,hs,List.prefix_refl _,ts⟩
    obtain ⟨u,vu,hin⟩ := T.split v hv
    exact ⟨u,tv.trans vu,fun i =>
      ⟨hin i,Or.inl (List.prefix_append_of_prefix (sv.trans vu))⟩⟩

theorem cone_nil (T : Tree) (h : [] ∈ T.nodes) : cone T [] h = T :=
  Tree.eq_of_nodes (Set.Subset.antisymm (fun _ ht => ht.1)
    (fun _ ht => ⟨ht,Or.inl List.nil_prefix⟩))

/-- Replace just one cone. The short nodes along its stem are supplied by V. -/
def patch (T V : Tree) (s : Word) (h : Fixes V s) : Tree where
  nodes := V.nodes ∪ {u ∈ T.nodes | ¬Meet s u}
  root := Or.inl V.root
  down := by
    intro t u tu hu
    rcases hu with hu | hu
    · exact Or.inl (V.down tu hu)
    by_cases ht : Meet s t
    · rcases ht with st | ts
      · exact (hu.2 (Or.inl (st.trans tu))).elim
      · exact Or.inl (V.down ts h.mem)
    exact Or.inr ⟨T.down tu hu.1,ht⟩
  split := by
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨u,hu,hb⟩ := V.split t ht
      exact ⟨u,hu,fun b => Or.inl (hb b)⟩
    obtain ⟨u,hu,hb⟩ := T.split t ht.1
    exact ⟨u,hu,fun b => Or.inr ⟨hb b,fun k =>
      ht.2 (k.before (List.prefix_refl _) (List.prefix_append_of_prefix hu))⟩⟩

theorem patch_nil (h : Fixes V []) : patch T V [] h = V :=
  Tree.eq_of_nodes (Set.Subset.antisymm (fun _ ht =>
    ht.elim id (fun k => (k.2 (Or.inl List.nil_prefix)).elim)) (fun _ hu => Or.inl hu))

theorem patch_keeps (h : Fixes V s) (ht : t ∈ T.nodes) (le : t.length ≤ s.length) :
    t ∈ (patch T V s h).nodes := by
  by_cases k : Meet s t
  · exact Or.inl (V.down (Meet.forward (Or.symm k) le) h.mem)
  exact Or.inr ⟨ht,k⟩

theorem patch_cuts (h : Fixes V s) (hu : u ∈ (patch T V s h).nodes) (k : Meet s u) :
    u ∈ V.nodes := hu.elim id (fun z => (z.2 k).elim)

end OMA.S_mo_264311

namespace OMA.S_mo_264311

variable {I : Type} {p q r : Cond I} {F : Set I} {m : ℕ}

def Cell (F : Set I) (m : ℕ) (c : I → Word) :=
  (∀ i ∈ F, (c i).length = m) ∧ ∀ i ∉ F, c i = []

theorem levelsFinite (m : ℕ) : {s : Word | s.length = m}.Finite := by
  apply (Set.finite_range (fun f : Fin m → Bool => List.ofFn f)).subset
  intro s hs
  change s.length = m at hs
  subst m
  exact ⟨fun i => s.get i,by simp⟩

theorem cellsFinite (hF : F.Finite) (m : ℕ) : {c | Cell F m c}.Finite := by
  classical
  let := hF.to_subtype
  let ext := fun (v : F → Word) (i : I) => if hi : i ∈ F then v ⟨i,hi⟩ else []
  have hf := Set.Finite.pi (ι := F) (κ := fun _ => Word)
    (t := fun _ => {s | s.length = m}) (fun _ => levelsFinite m)
  apply (hf.image ext).subset
  intro c hc
  refine ⟨fun i => c i.val,fun i _ => hc.1 i.val i.property,?_⟩
  funext i
  by_cases hi : i ∈ F
  · simp [ext,hi]
  · simp [ext,hi,hc.2 i hi]

def Keeps (F : Set I) (m : ℕ) (p q : Cond I) :=
  Below p q ∧ ∀ i ∈ F, ∀ t ∈ (q.tree i).nodes, t.length ≤ m → t ∈ (p.tree i).nodes

theorem Keeps.refl (F : Set I) (m) (p : Cond I) : Keeps F m p p :=
  ⟨Below.refl _,fun _ _ _ ht _ => ht⟩

theorem Keeps.trans (h : Keeps F m p q) (k : Keeps F m q r) : Keeps F m p r :=
  ⟨h.1.trans k.1,fun i hi s hs le => h.2 i hi s (k.2 i hi s hs le) le⟩

def Fits (p : Cond I) (c : I → Word) := ∀ i, Fixes (p.tree i) (c i)

theorem cutAt (p : Cond I) (hF : F.Finite) {c} (hc : Cell F m c)
    (hv : ∀ i, c i ∈ (p.tree i).nodes) : ∃ q, Below q p ∧ Fits q c := by
  let f := fun i => cone (p.tree i) (c i) (hv i)
  have hs : {i | f i ≠ full}.Countable := by
    apply (hF.countable.union p.small).mono
    intro i hi
    by_cases h : i ∈ F
    · exact Or.inl h
    refine Or.inr fun eq => hi ?_
    have he : ∀ t (ht : t ∈ (p.tree i).nodes), t = [] → cone (p.tree i) t ht = p.tree i := by
      rintro _ ht rfl
      exact cone_nil _ ht
    exact (he _ _ (hc.2 i h)).trans eq
  exact ⟨⟨f,hs⟩,fun _ _ h => h.1,fun _ _ h => h.2⟩

theorem hitCell (p : Cond I) (hF : F.Finite) (m) :
    ∃ c, Cell F m c ∧ ∃ q, Below q p ∧ Fits q c := by
  classical
  choose s hs hl using fun i => (p.tree i).level m
  let c := fun i => if i ∈ F then s i else []
  have hc : Cell F m c :=
    ⟨fun i hi => by simp [c,hi,hl],fun i hi => by simp [c,hi]⟩
  refine ⟨c,hc,cutAt p hF hc ?_⟩
  intro i
  unfold c
  split
  · exact hs i
  · exact (p.tree i).root

def Dense (D : Set (Cond I)) := ∀ p, ∃ q ∈ D, Below q p

def Ready (D : Set (Cond I)) (p : Cond I) (c : I → Word) :=
  ∃ r ∈ D, ∀ s, Below s p → Fits s c → Below s r

theorem Ready.shrink {D : Set (Cond I)} {c} (h : Ready D p c) (le : Below q p) :
    Ready D q c := by
  obtain ⟨r,hr,g⟩ := h
  exact ⟨r,hr,fun s hs => g s (hs.trans le)⟩

/-- Thin a single cell to meet D. If the cell is empty it needs no change.
On unmarked coordinates the patch simply takes the new tree. -/
theorem thinOne {D : Set (Cond I)} (d : Dense D) (p : Cond I)
    (hF : F.Finite) {c} (hc : Cell F m c) : ∃ q, Keeps F m q p ∧ Ready D q c := by
  by_cases hv : ∀ i, c i ∈ (p.tree i).nodes
  · obtain ⟨t,ht,ft⟩ := cutAt p hF hc hv
    obtain ⟨r,hr,rt⟩ := d t
    have fr : Fits r c := fun i _ h => ft i _ (rt i h)
    let f := fun i => patch (p.tree i) (r.tree i) (c i) (fr i)
    have hs : {i | f i ≠ full}.Countable := by
      apply (hF.countable.union r.small).mono
      intro i hi
      by_cases h : i ∈ F
      · exact Or.inl h
      refine Or.inr fun eq => hi ?_
      have he : ∀ u (hu : Fixes (r.tree i) u), u = [] →
          patch (p.tree i) (r.tree i) u hu = r.tree i := by
        rintro _ _ rfl
        exact patch_nil _
      exact (he _ _ (hc.2 i h)).trans eq
    refine ⟨⟨f,hs⟩,⟨?_,?_⟩,r,hr,?_⟩
    · intro i u hu
      exact hu.elim (fun k => ht i (rt i k)) (fun k => k.1)
    · intro i hi u hu le
      exact patch_keeps (fr i) hu (le.trans (hc.1 i hi).ge)
    · intro s le fs i u hu
      exact patch_cuts (fr i) (T := p.tree i) (le i hu) (fs i u hu)
  obtain ⟨r,hr,_⟩ := d p
  exact ⟨p,Keeps.refl _ _ _,r,hr,fun s h f => (hv fun i => h i (f i).mem).elim⟩

theorem thinAll {D : Set (Cond I)} (d : Dense D) (p : Cond I)
    (hF : F.Finite) (m : ℕ) : ∃ q, Keeps F m q p ∧ ∀ c, Cell F m c → Ready D q c := by
  suffices aux : ∀ S : Set (I → Word), S.Finite → S ⊆ {c | Cell F m c} →
      ∃ q, Keeps F m q p ∧ ∀ c ∈ S, Ready D q c from
    aux _ (cellsFinite hF m) Set.Subset.rfl
  intro S hs
  induction S,hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨p,Keeps.refl _ _ _,by simp⟩
  | @insert c S _ _ ih =>
    intro sub
    obtain ⟨q,le,hq⟩ := ih (fun _ h => sub (Or.inr h))
    obtain ⟨r,k,hr⟩ := thinOne d q hF (m := m) (c := c) (sub (Or.inl rfl))
    refine ⟨r,k.trans le,?_⟩
    rintro v (rfl | hv)
    · exact hr
    exact (hq _ hv).shrink k.1

def Predense (A : Set (Cond I)) (p : Cond I) :=
  ∀ r, Below r p → ∃ s, Below s r ∧ ∃ t ∈ A, Below s t

theorem finiteDecision {D : Set (Cond I)} (d : Dense D) (p : Cond I)
    (hF : F.Finite) (m : ℕ) :
    ∃ q, Keeps F m q p ∧ ∃ A ⊆ D, A.Finite ∧ Predense A q := by
  obtain ⟨q,hq,h⟩ := thinAll d p hF m
  have h' : ∀ c : {c | Cell F m c}, ∃ r ∈ D, ∀ s, Below s q → Fits s c.val → Below s r :=
    fun c => h c.val c.property
  choose g hg hle using h'
  let := (cellsFinite hF m).to_subtype
  refine ⟨q,hq,Set.range g,Set.range_subset_iff.mpr hg,Set.finite_range _,?_⟩
  intro r hr
  obtain ⟨c,hc,t,ht,ft⟩ := hitCell r hF m
  exact ⟨t,ht,_,Set.mem_range_self (f := g) ⟨c,hc⟩,hle _ _ (ht.trans hr) ft⟩

end OMA.S_mo_264311

namespace OMA.S_mo_264311

variable {I : Type} {F : Set I}

def SplitsTo (p : Cond I) (F : Set I) (n m : ℕ) :=
  ∀ i ∈ F, ∀ s ∈ (p.tree i).nodes, s.length ≤ n → ∃ t, s <+: t ∧
    t.length + 1 ≤ m ∧ ∀ b, t ++ [b] ∈ (p.tree i).nodes

theorem boundSplits (p : Cond I) (hF : F.Finite) (n : ℕ) (l : ℕ) :
    ∃ m, l ≤ m ∧ SplitsTo p F n m := by
  let S : Set (I × Word) := {a | a.1 ∈ F ∧ a.2 ∈ (p.tree a.1).nodes ∧ a.2.length ≤ n}
  have hf : S.Finite := by
    apply (hF.prod ((Set.finite_lt_nat (n+1)).biUnion
      (fun k _ => levelsFinite k))).subset
    intro a h
    exact ⟨h.1,Set.mem_biUnion (show a.2.length ∈ {k | k < n+1} from Nat.lt_succ_of_le h.2.2) rfl⟩
  have ex : ∀ a : S, ∃ t, a.val.2 <+: t ∧ ∀ b, t ++ [b] ∈ (p.tree a.val.1).nodes :=
    fun a => (p.tree _).split _ a.property.2.1
  choose t ht hg using ex
  let := hf.to_subtype
  obtain ⟨m,hm⟩ := (Set.finite_range (fun a => (t a).length + 1)).bddAbove
  refine ⟨max l m,le_max_left _ _,?_⟩
  intro i hi u hu le
  let a : S := ⟨(i,u),hi,hu,le⟩
  exact ⟨t a,ht a,le_trans (hm (Set.mem_range_self a)) (le_max_right _ _),hg a⟩

structure Stage (I : Type) where
  p : Cond I
  groups : ℕ → Set I
  fin : ∀ k, (groups k).Finite
  inc : Monotone groups
  cov : ∀ i, p.tree i ≠ full → ∃ k, i ∈ groups k
  depth : ℕ

theorem start (p : Cond I) : ∃ a : Stage I, a.p = p := by
  by_cases h : {i | p.tree i ≠ full}.Nonempty
  · obtain ⟨f,hf⟩ := p.small.exists_eq_range h
    refine ⟨⟨p,fun n => f '' {k | k < n},fun n => (Set.finite_lt_nat n).image _,
      fun _ _ le => Set.image_mono (fun _ hk => lt_of_lt_of_le hk le),?_,0⟩,rfl⟩
    intro i hi
    obtain ⟨k,rfl⟩ := (show i ∈ Set.range f from hf ▸ (show i ∈ {j | p.tree j ≠ full} from hi))
    exact ⟨k+1,k,lt_add_one k,rfl⟩
  exact ⟨⟨p,fun _ => ∅,fun _ => Set.finite_empty,monotone_const,
    fun i hi => (h ⟨i,hi⟩).elim,0⟩,rfl⟩

def Step (D : Set (Cond I)) (n : ℕ) (a b : Stage I) :=
  Keeps (a.groups n) b.depth b.p a.p ∧ a.depth ≤ b.depth ∧
  (∀ k, a.groups k ⊆ b.groups k) ∧ SplitsTo a.p (a.groups n) n b.depth ∧
  ∃ A ⊆ D, A.Finite ∧ Predense A b.p

theorem advance {D : Set (Cond I)} (d : Dense D) (n : ℕ) (a : Stage I) :
    ∃ b, Step D n a b := by
  obtain ⟨m,hm,hb⟩ := boundSplits a.p (a.fin n) n a.depth
  obtain ⟨q,hq,ha⟩ := finiteDecision d a.p (a.fin n) m
  obtain ⟨b,he⟩ := start q
  let g := fun k => a.groups k ∪ b.groups k
  have cv : ∀ i, q.tree i ≠ full → ∃ k, i ∈ g k := by
    intro i hi
    obtain ⟨k,hk⟩ := b.cov i (by rw [he]; exact hi)
    exact ⟨k,Or.inr hk⟩
  refine ⟨⟨q,g,fun k => (a.fin k).union (b.fin k),
    fun _ _ le => Set.union_subset_union (a.inc le) (b.inc le),cv,m⟩,
    hq,hm,fun _ => Set.subset_union_left,hb,ha⟩

variable {D : ℕ → Set (Cond I)} {a : ℕ → Stage I}

def Run (D : ℕ → Set (Cond I)) (a : ℕ → Stage I) :=
  ∀ n, Step (D n) n (a n) (a (n+1))

theorem Run.below (h : Run D a) {n k : ℕ} (le : n ≤ k) :
    Below (a k).p (a n).p := by
  induction k,le using Nat.le_induction with
  | base => exact Below.refl _
  | succ k _ ih => exact (h k).1.1.trans ih

theorem Run.members (h : Run D a) {n k : ℕ} (le : n ≤ k) (l : ℕ) :
    (a n).groups l ⊆ (a k).groups l := by
  induction k,le using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih => exact ih.trans ((h k).2.2.1 l)

theorem Run.active (h : Run D a) {i : I} {n k : ℕ} (le : n ≤ k)
    (hi : i ∈ (a n).groups n) : i ∈ (a k).groups k :=
  (a k).inc le (h.members le n hi)

theorem Run.saved (h : Run D a) {i : I} {n : ℕ} (hi : i ∈ (a n).groups n)
    {s : Word} (hs : s ∈ ((a n).p.tree i).nodes) (le : s.length ≤ (a (n+1)).depth) :
    ∀ k, s ∈ ((a k).p.tree i).nodes := by
  have inc : Monotone (fun n => (a n).depth) := monotone_nat_of_le_succ fun k => (h k).2.1
  intro k
  rcases le_total k n with kn | nk
  · exact h.below kn i hs
  induction k,nk using Nat.le_induction with
  | base => exact hs
  | succ k hk ih =>
    exact (h k).1.2 i (h.active hk hi) _ ih (le.trans (inc (Nat.succ_le_succ hk)))

def limitTree (h : Run D a) (i : I) : Tree where
  nodes := {s | ∀ k, s ∈ ((a k).p.tree i).nodes}
  root := fun k => ((a k).p.tree i).root
  down := fun st ht k => ((a k).p.tree i).down st (ht k)
  split := by
    intro s hs
    by_cases hi : ∀ k, (a k).p.tree i = full
    · exact ⟨s,List.prefix_refl _,fun b k => by rw [hi]; exact trivial⟩
    push Not at hi
    obtain ⟨j,hj⟩ := hi
    obtain ⟨l,hl⟩ := (a j).cov i hj
    let n := max j (max l s.length)
    have hle : l ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have ha : i ∈ (a n).groups n :=
      (a n).inc hle (h.members (le_max_left j (max l s.length)) l hl)
    obtain ⟨t,st,bnd,ht⟩ := (h n).2.2.2.1 i ha s (hs n)
      (le_trans (le_max_right _ _) (le_max_right _ _))
    exact ⟨t,st,fun b => h.saved ha (ht b) (by simpa using bnd)⟩

def fusion (h : Run D a) : Cond I where
  tree := limitTree h
  small := by
    apply (Set.countable_iUnion fun k => (a k).p.small).mono
    intro i hi
    by_contra hni
    apply hi
    apply Tree.eq_of_nodes
    exact Set.Subset.antisymm (Set.subset_univ _) (fun s _ k => by
      have he : (a k).p.tree i = full := by
        by_contra ne
        exact hni (Set.mem_iUnion.mpr ⟨k,ne⟩)
      rw [he]
      exact trivial)

theorem collect (p : Cond I) (D : ℕ → Set (Cond I)) (d : ∀ n, Dense (D n)) :
    ∃ q, Below q p ∧ ∀ n, ∃ A ⊆ D n, A.Finite ∧ Predense A q := by
  obtain ⟨z,hz⟩ := start p
  choose f hf using fun n => advance (d n) n
  let a : ℕ → Stage I := Nat.rec z f
  have h : Run D a := fun n => hf n (a n)
  have below : ∀ n, Below (fusion h) (a n).p := fun n _ _ k => k n
  refine ⟨fusion h,?_,?_⟩
  · rw [← hz]
    exact below 0
  intro n
  obtain ⟨A,ha,fin,k⟩ := (h n).2.2.2.2
  exact ⟨A,ha,fin,fun r hr => k r (hr.trans (below (n+1)))⟩

end OMA.S_mo_264311

namespace OMA.S_mo_264311

variable {I : Type} {X : Name I} {n : ℕ} {p q : Cond I} {b c : Bool}

theorem Decides.shrink (h : Decides X n p b) (k : Below q p) : Decides X n q b :=
  fun r hr => h r (hr.trans k)

theorem Decides.unique (h : Decides X n p b) (k : Decides X n p c) : b = c := by
  have hh := (h p (Below.refl _)).symm.trans (k p (Below.refl _))
  cases b <;> cases c <;> simp_all

theorem decision (X : Name I) (n : ℕ) : Dense {p | ∃ b, Decides X n p b} := by
  intro p
  by_cases h : ∃ q, Below q p ∧ Hit X n q
  · obtain ⟨q,hq,r,hr,le⟩ := h
    exact ⟨q,⟨true,fun s hs => iff_of_true ⟨r,hr,hs.trans le⟩ rfl⟩,hq⟩
  exact ⟨p,⟨false,fun s hs => iff_of_false (fun k => h ⟨s,hs,k⟩) (by decide)⟩,Below.refl _⟩

theorem reading (I : Type) : Reading I := by
  intro X p
  obtain ⟨q,hq,h⟩ := collect p _ (decision X)
  choose A ha hf hp using h
  let T : Code I := fun n =>
    ⟨{r ∈ A n | Decides X n r true},(hf n).countable.mono (fun _ hr => hr.1)⟩
  refine ⟨q,hq,T,?_⟩
  intro n r hr
  obtain ⟨s,hs,t,ht,le⟩ := hp n r hr
  obtain ⟨b,hb⟩ := ha n ht
  refine ⟨s,hs,b,hb.shrink le,?_⟩
  intro u hu
  constructor
  · rintro ⟨v,hv,uv⟩
    exact (hb.shrink (hu.trans le)).unique (hv.2.shrink uv)
  · rintro rfl
    exact ⟨t,⟨ht,hb⟩,hu.trans le⟩

theorem transport {T : Code I} {A : Set ℕ}
    (h : ∀ n r, Below r p → ∃ s, Below s r ∧ ∃ b, Decides X n s b ∧ Decides (expand T) n s b)
    (le : Below q p) (d : Solid (expand T) q A b) : Solid X q A b := by
  intro n hn r hr c hc
  obtain ⟨s,hs,v,hv,ht⟩ := h n r (hr.trans le)
  exact ((hc.shrink hs).unique hv).trans (d n hn s (hs.trans hr) v ht)

end OMA.S_mo_264311

namespace OMA.S_mo_264311

variable {I : Type}
abbrev Entry (I : Type) := Cond I × Name I

def Good (X : Cond I → Name I → Prop) (A : Set (Entry I)) :=
  (∀ a ∈ A, X a.1 a.2) ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ s, Below s a.1 → Below s b.1 → a = b

theorem antichain (X : Cond I → Name I → Prop) (p : Cond I)
    (h : ∀ q, Below q p → ∃ r, Below r q ∧ ∃ Y, X r Y) :
    ∃ A, Good X A ∧ ∀ q, Below q p → ∃ s, Below s q ∧ ∃ a ∈ A, Below s a.1 := by
  have ex : ∃ m, Maximal (Good X) m := by
    apply zorn_subset {A | Good X A}
    intro C hC lin
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun _ hb => Set.subset_sUnion_of_mem hb⟩
    · intro a ha
      obtain ⟨A,hA,h⟩ := Set.mem_sUnion.mp ha
      exact (hC hA).1 a h
    intro a ha b hb
    obtain ⟨A,hA,ha⟩ := Set.mem_sUnion.mp ha
    obtain ⟨B,hB,hb⟩ := Set.mem_sUnion.mp hb
    obtain ⟨T,hT,At,Bt⟩ := lin.directedOn A hA B hB
    exact (hC hT).2 a (At ha) b (Bt hb)
  obtain ⟨A,good,mx⟩ := ex
  refine ⟨A,good,?_⟩
  intro q hq
  obtain ⟨r,hr,Y,hy⟩ := h q hq
  by_contra no
  have bad : ∀ a ∈ A, ∀ s, Below s r → Below s a.1 → False :=
    fun a ha s sr sa => no ⟨s,sr.trans hr,a,ha,sa⟩
  have ext : Good X (insert (r,Y) A) := by
    constructor
    · rintro a (rfl | ha)
      · exact hy
      exact good.1 _ ha
    rintro a (rfl | ha) b (rfl | hb) s sa sb
    · rfl
    · exact (bad b hb s sa sb).elim
    · exact (bad a ha s sb sa).elim
    exact good.2 a ha b hb s sa sb
  have ha : (r,Y) ∈ A := mx ext (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact bad (r,Y) ha r (Below.refl _) (Below.refl _)

def mix (A : Set (Entry I)) : Name I :=
  fun n => {p | ∃ a ∈ A, Below p a.1 ∧ Hit a.2 n p}

theorem agrees {A : Set (Entry I)} {X : Cond I → Name I → Prop} (g : Good X A)
    {a : Entry I} (ha : a ∈ A) {s : Cond I} (sa : Below s a.1) : Same (mix A) a.2 s := by
  intro n q b qs
  have eq : ∀ r, Below r q → (Hit (mix A) n r ↔ Hit a.2 n r) := by
    intro r rq
    have ra := (rq.trans qs).trans sa
    constructor
    · rintro ⟨t,⟨c,hc,tc,ht⟩,rt⟩
      have e := g.2 c hc a ha r (rt.trans tc) ra
      subst c
      obtain ⟨v,hv,tv⟩ := ht
      exact ⟨v,hv,rt.trans tv⟩
    exact fun k => ⟨r,⟨a,ha,ra,k⟩,Below.refl _⟩
  exact ⟨fun d r hr => (eq r hr).symm.trans (d r hr),
    fun d r hr => (eq r hr).trans (d r hr)⟩

theorem selection (I : Type) : Selection I := by
  intro X p h
  choose A hg hp using fun n => antichain (X n) p (h n)
  let Z : Name I := fun i => mix (A (Nat.unpair i).1) (Nat.unpair i).2
  refine ⟨Z,?_⟩
  intro n q hq
  obtain ⟨s,hs,a,ha,sa⟩ := hp n q hq
  have he : row Z n = mix (A n) := by funext k; simp [row,Z]
  exact ⟨s,hs,a.1,a.2,sa,(hg n).1 _ ha,by rw [he]; exact agrees (hg n) ha sa⟩

end OMA.S_mo_264311

namespace OMA.S_mo_264311

variable {I : Type}

theorem changePair (p : Cond I) {i j : I} (ne : i ≠ j) (A B : Tree) :
    ∃ q : Cond I, q.tree i = A ∧ q.tree j = B ∧
      ∀ k, k ≠ i → k ≠ j → q.tree k = p.tree k := by
  classical
  let f := fun k => if k = i then A else if k = j then B else p.tree k
  have sm : {k | f k ≠ full}.Countable := by
    apply ((p.small.insert j).insert i).mono
    intro k hk
    by_cases hi : k = i
    · exact Or.inl hi
    by_cases hj : k = j
    · exact Or.inr (Or.inl hj)
    exact Or.inr (Or.inr (by simpa [f,hi,hj] using hk))
  exact ⟨⟨f,sm⟩,show f i = A by simp [f],show f j = B by simp [f,ne.symm],
    fun k hi hj => show f k = p.tree k by simp [f,hi,hj]⟩

theorem obstruction (I : Type) [Uncountable I] : Obstruction I := by
  intro S hs D h i hi p d
  obtain ⟨j,hj⟩ : ∃ j, j ∉ insert i (S ∪ {k | p.tree k ≠ full}) := by
    by_contra! bad
    exact Set.not_countable_univ (α := I)
      (((hs.union p.small).insert i).mono (fun k _ => bad k))
  have ne : j ≠ i := fun he => hj (Or.inl he)
  have out : j ∉ S := fun m => hj (Or.inr (Or.inl m))
  have top : p.tree j = full := by
    by_contra nf
    exact hj (Or.inr (Or.inr nf))
  obtain ⟨q,qi,qj,qk⟩ := changePair p ne.symm (p.tree j) (p.tree i)
  have dq := h i hi j out ne.symm p d q qj qi qk
  obtain ⟨t,_,ht⟩ := (p.tree i).split [] (p.tree i).root
  let v := fun b => cone (p.tree i) (t ++ [b]) (ht b)
  obtain ⟨r,ri,rj,rk⟩ := changePair p ne.symm (v true) (v false)
  refine ⟨j,ne,q,r,dq,?_,?_,?_⟩
  · intro k
    by_cases hki : k = i
    · rw [hki,ri]
      exact fun _ hu => hu.1
    by_cases hkj : k = j
    · rw [hkj,top]
      exact Set.subset_univ _
    rw [rk k hki hkj]
  · intro k
    by_cases hki : k = i
    · rw [hki,qi,top]
      exact Set.subset_univ _
    by_cases hkj : k = j
    · rw [hkj,qj,rj]
      exact fun _ hu => hu.1
    rw [rk k hki hkj,qk k hki hkj]
  unfold Separate
  rw [ri,rj]
  refine ⟨t ++ [true],⟨ht _,Or.inl (List.prefix_refl _)⟩,?_,fun _ hu => hu.2⟩
  intro ht'
  have no := (ht'.2.forward (by simp)).eq_of_length (by simp)
  simp at no

end OMA.S_mo_264311

namespace OMA.S_mo_264311

open Cardinal

variable {I A B : Type}

theorem prodSmall (ha : #A ≤ 𝔠) (hb : #B ≤ 𝔠) : #(A × B) ≤ 𝔠 := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' ha hb).trans (mul_eq_self aleph0_le_continuum).le

theorem seqSmall (ha : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right ha).trans continuum_power_aleph0.le

theorem subsetsSmall (ha : #A ≤ 𝔠) : #{s : Set A // s.Countable} ≤ 𝔠 := by
  let f : (ℕ → Option A) → {s : Set A // s.Countable} :=
    fun u => ⟨some ⁻¹' Set.range u,(Set.countable_range u).preimage
      (show Function.Injective (some : A → Option A) from fun _ _ h => Option.some.inj h)⟩
  have sur : Function.Surjective f := by
    rintro ⟨s,hs⟩
    by_cases h : s.Nonempty
    · obtain ⟨g,rfl⟩ := hs.exists_eq_range h
      exact ⟨fun i => some (g i),Subtype.ext (Set.ext fun _ => by simp [f])⟩
    obtain rfl := Set.not_nonempty_iff_eq_empty.mp h
    exact ⟨fun _ => none,Subtype.ext (Set.ext fun _ => by simp [f])⟩
  apply (mk_le_of_surjective sur).trans
  apply seqSmall
  rw [mk_option]
  exact (add_le_add_left ha 1).trans (add_eq_left aleph0_le_continuum
    (one_le_aleph0.trans aleph0_le_continuum)).le

theorem treeSmall : #Tree ≤ 𝔠 := by
  have h : Function.Injective Tree.nodes := fun _ _ => Tree.eq_of_nodes
  apply (mk_le_of_injective h).trans
  rw [mk_set]
  exact power_le_power_left two_ne_zero (mk_le_aleph0 (α := Word))

def graph (p : Cond I) : {s : Set (I × Tree) // s.Countable} :=
  ⟨(fun i => (i,p.tree i)) '' {i | p.tree i ≠ full},p.small.image _⟩

theorem graphInjective (I : Type) : Function.Injective (graph (I := I)) := by
  have one : ∀ p q : Cond I, graph p = graph q → ∀ i, p.tree i ≠ full → p.tree i = q.tree i := by
    intro p q he i hi
    have hi' : (i,p.tree i) ∈ (graph q).val := by
      rw [← he]
      exact ⟨i,hi,rfl⟩
    obtain ⟨j,_,e⟩ := hi'
    have e1 : j = i := congrArg Prod.fst e
    subst j
    exact (congrArg Prod.snd e).symm
  intro p q he
  have eq : p.tree = q.tree := by
    funext i
    by_cases hp : p.tree i = full
    · by_cases hq : q.tree i = full
      · exact hp.trans hq.symm
      exact (one q p he.symm i hq).symm
    exact one p q he i hp
  cases p
  cases q
  simp_all only

/-- In CH all pairs of a starting condition and a countably listed name can
be handled in omega one steps. Arbitrary names need not fit in this list. -/
theorem enumeration (ch : #I = 𝔠) : ∃ e : I → Cond I × Code I, Function.Surjective e := by
  have hc : #(Cond I) ≤ 𝔠 := (mk_le_of_injective (graphInjective I)).trans
    (subsetsSmall (prodSmall ch.le treeSmall))
  have h : #(Cond I × Code I) ≤ #I := (prodSmall hc (seqSmall (subsetsSmall hc))).trans ch.ge
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp h
  let p : Cond I := ⟨fun _ => full,by simp⟩
  let : Nonempty (Cond I × Code I) := ⟨p,fun _ => ⟨∅,Set.countable_empty⟩⟩
  exact ⟨Function.invFun g,Function.invFun_surjective g.injective⟩

end OMA.S_mo_264311

namespace OMA.S_mo_264311

def Almost (A B : Set ℕ) := ∃ k, ∀ n ≥ k, n ∈ A → n ∈ B

theorem Almost.refl (A : Set ℕ) : Almost A A := ⟨0,fun _ _ h => h⟩

theorem Almost.mono {A B C : Set ℕ} (h : Almost A B) (sub : C ⊆ A) : Almost C B := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun n hn hc => hk _ hn (sub hc)⟩

theorem far {A : Set ℕ} (ha : A.Infinite) (k : ℕ) : ∃ n ∈ A, k < n := by
  obtain ⟨n,hn,h⟩ := ha.exists_notMem_finite (Set.finite_lt_nat (k+1))
  exact ⟨n,hn,lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_not_gt h)⟩

variable {I J : Type}

theorem finiteMeet [LinearOrder J] (F : J → Set ℕ) (inf : ∀ i, (F i).Infinite)
    (dec : ∀ i j, i ≤ j → Almost (F j) (F i)) (S : Set J) (hs : S.Finite) (k : ℕ) :
    ∃ n, k < n ∧ ∀ i ∈ S, n ∈ F i := by
  by_cases h : S.Nonempty
  · obtain ⟨j,_,hj⟩ := hs.exists_maximal h
    have le : ∀ i ∈ S, i ≤ j := by
      intro i hi
      exact (le_total i j).elim id (hj hi)
    have hh : ∀ i : S, Almost (F j) (F i.val) := fun i => dec _ _ (le _ i.property)
    unfold Almost at hh
    choose f hf using hh
    let := hs.to_subtype
    obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
    obtain ⟨n,hn,hk⟩ := far (inf j) (max k m)
    exact ⟨n,lt_of_le_of_lt (le_max_left _ _) hk,fun i hi =>
      hf ⟨i,hi⟩ n (le_trans (hm (Set.mem_range_self _)) ((le_max_right _ _).trans hk.le)) hn⟩
  exact ⟨k+1,Nat.lt_succ_self _,fun _ hi => (h ⟨_,hi⟩).elim⟩

theorem diagonal [LinearOrder J] [Countable J] (F : J → Set ℕ) (inf : ∀ i, (F i).Infinite)
    (dec : ∀ i j, i ≤ j → Almost (F j) (F i)) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ i, Almost B (F i) := by
  by_cases h : (Set.univ : Set J).Nonempty
  · obtain ⟨e,he⟩ := (Set.countable_univ (α := J)).exists_eq_range h
    choose f hk hf using fun k =>
      finiteMeet F inf dec _ ((Set.finite_lt_nat k).image e) k
    refine ⟨Set.range f,Set.infinite_of_forall_exists_gt
      (fun k => ⟨_,Set.mem_range_self k,hk k⟩),?_⟩
    intro i
    obtain ⟨l,rfl⟩ := (show i ∈ Set.range e by rw [← he]; exact Set.mem_univ _)
    obtain ⟨b,hb⟩ := ((Set.finite_lt_nat (l+1)).image f).bddAbove
    refine ⟨b+1,?_⟩
    rintro _ le ⟨k,rfl⟩
    have lk : l < k := by
      by_contra! bad
      exact (not_lt.mpr (hb (Set.mem_image_of_mem f (Nat.lt_succ_of_le bad)))) le
    exact hf k _ ⟨l,lk,rfl⟩
  exact ⟨Set.univ,Set.infinite_univ,fun i => (h ⟨i,trivial⟩).elim⟩

variable [LinearOrder I] [WellFoundedLT I]

def Job (e : I → Cond I × Code I) (i : I) (f : ∀ j, j < i → Set ℕ) (A : Set ℕ) :=
  A.Infinite ∧ (∀ j (hj : j < i), Almost A (f j hj)) ∧
  ∃ q, Below q (e i).1 ∧ ∃ b, Solid (expand (e i).2) q A b

noncomputable def takeStep (e : I → Cond I × Code I) (i : I) (f : ∀ j, j < i → Set ℕ) :=
  Classical.epsilon (Job e i f)

/-- At a limit as at a successor we first diagonalize, then apply the
no-independent-real theorem just once, to a single small name. -/
theorem tower (small : ∀ i : I, (Set.Iio i).Countable) (lav : Laver I)
    (e : I → Cond I × Code I) :
    ∃ U : I → Set ℕ, ∀ i, Job e i (fun j _ => U j) (U i) := by
  let U : I → Set ℕ := wellFounded_lt.fix (C := fun _ => Set ℕ) (takeStep e)
  refine ⟨U,?_⟩
  intro i
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    have eq : U i = takeStep e i (fun j _ => U j) :=
      wellFounded_lt.fix_eq (C := fun _ => Set ℕ) (takeStep e) i
    rw [eq]
    apply Classical.epsilon_spec
    let := (small i).to_subtype
    let F := fun j : Set.Iio i => U j.val
    have dec : ∀ j k, j ≤ k → Almost (F k) (F j) := by
      intro j k le
      rcases le.eq_or_lt with rfl | lt
      · exact Almost.refl _
      exact (ih k.val k.property).2.1 j.val lt
    obtain ⟨A,ha,hf⟩ := diagonal F (fun j => (ih j.val j.property).1) dec
    obtain ⟨q,hq,B,sub,hb,b,d⟩ := lav (e i).2 (e i).1 A ha
    exact ⟨B,hb,fun j hj => (hf ⟨j,hj⟩).mono sub,q,hq,b,d⟩

end OMA.S_mo_264311

namespace OMA.S_mo_264311

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

theorem makeBase (small : ∀ i : I, (Set.Iio i).Countable) (ch : Cardinal.mk I = Cardinal.continuum)
    (lav : Laver I) : ∃ U : I × ℕ → Set ℕ, Base U := by
  obtain ⟨e,he⟩ := enumeration ch
  obtain ⟨U,hu⟩ := tower small lav e
  have dec : ∀ i j, i ≤ j → Almost (U j) (U i) := by
    intro i j le
    rcases le.eq_or_lt with rfl | lt
    · exact Almost.refl _
    exact (hu j).2.1 i lt
  let V := fun j : I × ℕ => {n ∈ U j.1 | j.2 ≤ n}
  refine ⟨V,?_,?_,?_⟩
  · rintro ⟨i,k⟩
    apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨n,hn,le⟩ := far (hu i).1 (max k m)
    exact ⟨n,⟨hn,(le_max_left _ _).trans le.le⟩,lt_of_le_of_lt (le_max_right _ _) le⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩
    obtain ⟨a,ha⟩ := dec i _ (le_max_left i j)
    obtain ⟨b,hb⟩ := dec j _ (le_max_right i j)
    refine ⟨(max i j,max (max a b) (max k l)),?_,?_⟩
    · intro n hn
      have le := max_le_iff.mp (show max (max a b) (max k l) ≤ n from hn.2)
      exact ⟨ha n (max_le_iff.mp le.1).1 hn.1,(max_le_iff.mp le.2).1⟩
    · intro n hn
      have le := max_le_iff.mp (show max (max a b) (max k l) ≤ n from hn.2)
      exact ⟨hb n (max_le_iff.mp le.1).2 hn.1,(max_le_iff.mp le.2).2⟩
  intro X p
  obtain ⟨q,hq,T,ht⟩ := reading I X p
  obtain ⟨i,hi⟩ := he (q,T)
  obtain ⟨r,hr,b,d⟩ := (hu i).2.2
  rw [hi] at hr d
  have ds := transport ht hr d
  exact ⟨r,hr.trans hq,(i,0),b,fun n hn => ds n hn.1⟩

end OMA.S_mo_264311

open OMA.S_mo_264311

theorem OMA.solution : type_of% @OMA.S_mo_264311.main := by
  intro I _ _ _ small ch lav
  exact ⟨reading I,selection I,obstruction I,makeBase small ch lav⟩
