import OMAStatements.S_mo_495314
import Mathlib.Data.Finset.Max

namespace OMA.S_mo_495314

open Cardinal

variable {J : Type}

theorem pairing (J : Type) [Infinite J] : Nonempty (J × J ≃ J) :=
  Cardinal.eq.mp (by rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk J)])

theorem packBranch (J : Type) [Infinite J] :
    ∃ f : (ℕ → K J) → Set J, Function.Injective f := by
  obtain ⟨e⟩ := pairing J
  let i := Infinite.natEmbedding J
  let f (x : ℕ → K J) := e '' {p : J × J | ∃ n, p.1 = i n ∧ p.2 ∈ x n}
  have atBit (x n j) : e (i n,j) ∈ f x ↔ j ∈ x n := by
    constructor
    · rintro ⟨⟨a,b⟩,⟨m,he,hb⟩,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective eq)
      rwa [i.injective he]
    · exact fun h => ⟨(i n,j),⟨n,rfl,h⟩,rfl⟩
  refine ⟨f,?_⟩
  intro x y h
  funext n
  exact Set.ext fun j => by rw [← atBit,← atBit,h]

def row (e : J × J ≃ J) (x : K J) (i : J) : K J := {j | e (i,j) ∈ x}

theorem missingRow (e : J × J ≃ J) (i : J) (A : Set (K J)) (h : ¬Big A) :
    ∃ v : K J, ∀ x ∈ A, row e x i ≠ v := by
  by_contra! bad
  choose g hg he using bad
  exact h ⟨g,fun a b eq => (he a).symm.trans
    ((congrArg (fun x => row e x i) eq).trans (he b)),hg⟩

/-- Diagonalize simultaneously over J small sets. On the ith row
choose a subset omitted by all projections of the ith small set. -/
theorem avoidUnion [Infinite J] (A : J → Set (K J)) (h : ∀ i, ¬Big (A i)) :
    ∃ x : K J, ∀ i, x ∉ A i := by
  obtain ⟨e⟩ := pairing J
  choose v hv using fun i => missingRow e i (A i) (h i)
  let x : K J := {a | (e.symm a).2 ∈ v (e.symm a).1}
  refine ⟨x,?_⟩
  intro i hi
  exact hv i x hi (Set.ext fun j => by simp [row,x])

theorem Big.avoids [Uncountable J] {A : Set (K J)} (h : Big A) {D : Set (K J)}
    (hc : D.Countable) : ∃ x ∈ A, x ∉ D := by
  obtain ⟨f,hf,sub⟩ := h
  by_contra! all
  have hsm := hc.preimage hf
  have sing : Function.Injective (fun i : J => ({i} : Set J)) := by
    intro i j eq
    change ({i} : Set J) = {j} at eq
    exact Set.mem_singleton_iff.mp (show i ∈ ({j} : Set J) by rw [← eq]; exact rfl)
  have all' : f ⁻¹' D = Set.univ := Set.eq_univ_of_forall fun i => all _ (sub i)
  rw [all'] at hsm
  let := Set.countable_univ_iff.mp hsm
  exact not_countable (α := J) sing.countable

theorem Big.push {S T : Set (K J)} (h : Big S) {f : K J → K J} (inj : Function.Injective f)
    (sub : ∀ i ∈ S, f i ∈ T) : Big T := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨f ∘ g,inj.comp hg,fun i => sub _ (h i)⟩

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {A J : Type} {a b c d : List A}

@[simp] theorem segLength (x : ℕ → A) (n) : (seg x n).length = n := List.length_ofFn
@[simp] theorem segAt (x : ℕ → A) (n i) (h : i < (seg x n).length) : (seg x n)[i] = x i :=
  List.getElem_ofFn h

theorem segNext (x : ℕ → A) (n) : seg x (n+1) = seg x n ++ [x n] := by
  unfold seg
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

def Meet (s t : List A) := s <+: t ∨ t <+: s

theorem Meet.symm (h : Meet a b) : Meet b a := Or.symm h

theorem Meet.before (h : Meet c d) (ha : a <+: c) (hb : b <+: d) : Meet a b := by
  rcases h with h | h
  · exact List.prefix_or_prefix_of_prefix (ha.trans h) hb
  · exact List.prefix_or_prefix_of_prefix ha (hb.trans h)

theorem Meet.forward (h : Meet a b) (le : a.length ≤ b.length) : a <+: b := by
  rcases h with h | h
  · exact h
  · rw [h.eq_of_length (le_antisymm h.length_le le)]

theorem Meet.next {x y : A} (h : Meet (a ++ [x]) (a ++ [y])) : x = y := by
  have eq := (h.forward (by simp)).eq_of_length (by simp)
  simpa using eq

variable {p q r : Tree J} {s t : Node J}

theorem Below.refl (p : Tree J) : Below p p := Set.Subset.rfl

theorem Below.trans (h : Below p q) (k : Below q r) : Below p r := fun _ hs => k (h hs)

theorem Tree.extendOne (p : Tree J) (s : Node J) (hs : s ∈ p.nodes) :
    ∃ x, s ++ [x] ∈ p.nodes := by
  obtain ⟨t,ht,f,_,hf⟩ := p.split s hs
  obtain ⟨u,rfl⟩ := ht
  have h : s ++ (u ++ [f ∅]) ∈ p.nodes := by rw [← List.append_assoc]; exact hf _
  cases u with
  | nil => exact ⟨_,h⟩
  | cons i v => exact ⟨i,p.down ⟨v++[f ∅],by simp⟩ h⟩

theorem Tree.extendTo (p : Tree J) (s : Node J) (hs : s ∈ p.nodes) (n : ℕ) :
    ∃ t ∈ p.nodes, s <+: t ∧ n ≤ t.length := by
  induction n with
  | zero => exact ⟨s,hs,List.prefix_refl _,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,ht,le,hn⟩ := ih
    obtain ⟨i,hi⟩ := p.extendOne t ht
    exact ⟨_,hi,List.prefix_append_of_prefix le,by simpa⟩

def cone (p : Tree J) (s : Node J) (hs : s ∈ p.nodes) : Tree J where
  nodes := {t | t ∈ p.nodes ∧ Meet s t}
  empty := ⟨p.empty,Or.inr List.nil_prefix⟩
  down := by
    intro t u tu hu
    exact ⟨p.down tu hu.1,hu.2.before (List.prefix_refl _) tu⟩
  split := by
    intro t ht
    obtain ⟨v,hv,sv,tv⟩ : ∃ v ∈ p.nodes, s <+: v ∧ t <+: v := by
      rcases ht.2 with st | ts
      · exact ⟨t,ht.1,st,List.prefix_refl _⟩
      · exact ⟨s,hs,List.prefix_refl _,ts⟩
    obtain ⟨u,vu,f,hf,hin⟩ := p.split v hv
    exact ⟨u,tv.trans vu,f,hf,fun i =>
      ⟨hin i,Or.inl (List.prefix_append_of_prefix (sv.trans vu))⟩⟩

theorem coneBelow (p : Tree J) (s : Node J) (hs : s ∈ p.nodes) : Below (cone p s hs) p :=
  fun _ h => h.1

theorem coneFixes (p : Tree J) (s : Node J) (hs : s ∈ p.nodes) : Fixes (cone p s hs) s :=
  ⟨⟨hs,Or.inl (List.prefix_refl _)⟩,fun _ ht => ht.2⟩

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type} {p q r : Tree J} {s t : Node J}

def allNodes (J : Type) : Tree J where
  nodes := Set.univ
  empty := trivial
  down _ _ := trivial
  split s _ := ⟨s,List.prefix_refl _,id,Function.injective_id,fun _ => trivial⟩

theorem readback (J : Type) : ReadsTree J := by
  refine ⟨⟨allNodes J,rfl⟩,?_,?_⟩
  · intro n p
    obtain ⟨t,ht,_,le⟩ := p.extendTo _ p.empty n
    exact ⟨_,coneBelow p t ht,t,coneFixes p t ht,le⟩
  · intro p q
    by_cases h : Below q p
    · exact ⟨q,Below.refl _,Or.inl h⟩
    obtain ⟨s,hs,no⟩ := Set.not_subset.mp h
    exact ⟨_,coneBelow q s hs,Or.inr ⟨s,coneFixes q s hs,no⟩⟩

theorem Fixes.shrink (h : Fixes p s) (le : Below q p) : Fixes q s := by
  obtain ⟨t,ht,_,len⟩ := q.extendTo _ q.empty s.length
  have hs : Meet s t := h.2 t (le ht)
  exact ⟨q.down (hs.forward len) ht,fun _ hu => h.2 _ (le hu)⟩

theorem Fixes.compatible (h : Fixes p s) (k : Fixes q t) (pr : Below r p) (qr : Below r q) :
    Meet s t := (h.shrink pr).2 _ (k.shrink qr).1

/-- The canonical sequence name escapes every ground countable
family, including those which are not elementary substructures. -/
theorem escapes (J : Type) [Uncountable J] : Escapes J := by
  let E (i : ℕ) (p : Tree J) (x : K J) := ∃ s, Fixes p s ∧ s[i]? = some x
  refine ⟨E,fun _ _ _ => Iff.rfl,?_,?_,?_⟩
  · rintro i p q x y ⟨s,hs,hx⟩ ⟨t,ht,hy⟩ ⟨r,pr,qr⟩
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
    rcases hs.compatible ht pr qr with h | h
    · exact h.getElem hi
    · exact (h.getElem hj).symm
  · intro i p
    obtain ⟨q,le,t,ht,len⟩ := (readback J).2.1 (i+1) p
    exact ⟨q,le,_,t,ht,List.getElem?_eq_getElem (Nat.lt_of_succ_le len)⟩
  · intro A hc p
    obtain ⟨s,_,big⟩ := p.split _ p.empty
    obtain ⟨x,hx,miss⟩ := big.avoids hc
    exact ⟨_,coneBelow p (s++[x]) hx,s.length,x,
      ⟨_,coneFixes p _ hx,List.getElem?_concat_length⟩,miss⟩

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type}

/-- Plays are recorded in chronological order. The tree of states
used in the fusion below stores the most recent move first. -/
def play (f : Node J → K J) : ℕ → Node J
  | 0 => []
  | n+1 => play f n ++ [f (play f n)]

theorem playTail (f : Node J → K J) (n) :
    play f (n+1) = f [] :: play (fun t => f (f [] :: t)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,ih,play,List.cons_append]

def Thin (b : Node J → Set (K J)) := ∀ t, ¬Big (b t)

def Dodges (f : Node J → K J) (b : Node J → Set (K J)) := ∀ t, f t ∉ b t

def Blocked (G : Node J → Prop) (h : Node J) :=
  ∃ b, Thin b ∧ ∀ f, Dodges f b → ∃ n, ¬G ((play f n).reverse ++ h)

theorem emptySmall (J : Type) : ¬Big (∅ : Set (K J)) := by
  rintro ⟨f,_,h⟩
  exact h ∅

variable {G : Node J → Prop} {h : Node J}

theorem viableGood (v : ¬Blocked G h) : G h := by
  by_contra ng
  exact v ⟨fun _ => ∅,fun _ => emptySmall _,fun _ _ => ⟨0,ng⟩⟩

/-- If too few children are viable, forbid those children on the
first move. On each remaining child continue with its own blocker. -/
theorem viableBig (v : ¬Blocked G h) :
    Big {i : K J | ¬Blocked G (i::h)} := by
  by_contra small
  have ex (i) : ∃ b : Node J → Set (K J), Thin b ∧
      (Blocked G (i::h) → ∀ f, Dodges f b → ∃ n, ¬G ((play f n).reverse ++ (i::h))) := by
    by_cases e : Blocked G (i::h)
    · obtain ⟨b,hb,he⟩ := e
      exact ⟨b,hb,fun _ => he⟩
    exact ⟨fun _ => ∅,fun _ => emptySmall _,fun t => (e t).elim⟩
  choose b thin fail using ex
  let B : Node J → Set (K J)
    | [] => {i | ¬Blocked G (i::h)}
    | i::t => b i t
  apply v
  refine ⟨B,?_,?_⟩
  · rintro (_ | ⟨i,t⟩)
    · exact small
    · exact thin i t
  intro f hf
  have bad : Blocked G (f []::h) := by
    by_contra no
    exact hf [] no
  obtain ⟨n,hn⟩ := fail _ bad (fun t => f (f [] :: t)) (fun t => hf (f []::t))
  refine ⟨n+1,?_⟩
  simpa [playTail,List.reverse_cons] using hn

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type} [LinearOrder J]

def Good (F : Node J → List J → J) (d : J) (h : Node J) : Prop :=
  ∀ v, (∀ i ∈ v, i < d) → F h v < d

/-- Simultaneously avoid the blockers for every proposed point.
Stationarity applied to the resulting single play gives a contradiction. -/
theorem viablePoint [Infinite J] {S : Set J} (hs : Stationary S) (a : J)
    (F : Node J → List J → J) : ∃ d ∈ S, a < d ∧ ¬Blocked (Good F d) [] := by
  by_contra! fail
  have ex (d : J) : ∃ b : Node J → Set (K J), Thin b ∧
      (d ∈ S → a < d → ∀ f, Dodges f b → ∃ n, ¬Good F d (play f n).reverse) := by
    by_cases h : d ∈ S ∧ a < d
    · obtain ⟨b,hb,stop⟩ := fail d h.1 h.2
      exact ⟨b,hb,fun _ _ f hf => by simpa using stop f hf⟩
    exact ⟨fun _ => ∅,fun _ => emptySmall _,fun hd ha => (h ⟨hd,ha⟩).elim⟩
  choose b hb stop using ex
  choose f hf using fun t => avoidUnion (fun d => b d t) (fun d => hb d t)
  let g : ℕ → List J → J
    | 0, _ => a
    | n+1, v => F (play f n).reverse v
  obtain ⟨d,hd,cl⟩ := hs g
  have lt : a < d := cl 0 [] (by simp)
  obtain ⟨n,hn⟩ := stop d hd lt f (fun t => hf t d)
  exact hn (cl (n+1))

def past (e : ℕ → J) (h : Node J) := (seg e h.length).reverse

omit [LinearOrder J] in
theorem pastNext (e : ℕ → J) (h : Node J) (i : K J) :
    past e (i::h) = e h.length :: past e h := by simp [past,segNext]

theorem pastBound {e : ℕ → J} {d} (h : ∀ n, e n < d) (s : Node J) :
    ∀ i ∈ past e s, i < d := by
  induction s with
  | nil => simp [past,seg]
  | cons j s ih =>
    simp only [pastNext,List.mem_cons]
    rintro i (rfl | hi)
    · exact h _
    · exact ih _ hi

theorem enumeratePoint (d a : J) (ha : a < d) [Countable (Set.Iio d)] :
    ∃ e : ℕ → J, (∀ n, e n < d) ∧ ∀ i < d, ∃ n, e n = i := by
  have : Nonempty (Set.Iio d) := ⟨⟨a,ha⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Set.Iio d)
  refine ⟨fun n => (f n).val,fun n => (f n).property,?_⟩
  intro i hi
  obtain ⟨n,hn⟩ := hf ⟨i,hi⟩
  exact ⟨n,congrArg Subtype.val hn⟩

end OMA.S_mo_495314

namespace OMA.S_mo_495314

/-- A system of nested conditions. The indexing tree can choose
a different injection into the successors at every splitting node. -/
structure Scheme (J : Type) where
  tree : Node J → Tree J
  word : Node J → Node J
  mem : ∀ h, word h ∈ (tree h).nodes
  label : Node J → K J → K J
  inj : ∀ h, Function.Injective (label h)
  edge : ∀ h i, word h ++ [label h i] <+: word (i::h)
  nest : ∀ h i, Below (tree (i::h)) (tree h)

variable {J : Type} {a b : Node J} {i : K J}

namespace Scheme
variable (Q : Scheme J)

theorem grows (h : Node J) (i : K J) : Q.word h <+: Q.word (i::h) :=
  (List.prefix_append _ _).trans (Q.edge h i)

theorem longer (h : Node J) (i : K J) : (Q.word h).length < (Q.word (i::h)).length := by
  have le := (Q.edge h i).length_le
  simpa using le

theorem underRoot (h : Node J) : Below (Q.tree h) (Q.tree []) := by
  induction h with
  | nil => exact Below.refl _
  | cons i h ih => exact (Q.nest h i).trans ih

theorem rootBefore (h : Node J) : Q.word [] <+: Q.word h := by
  induction h with
  | nil => exact List.prefix_refl _
  | cons i h ih => exact ih.trans (Q.grows h i)

/-- At a fixed depth different histories have incompatible stems. -/
theorem atDepth (m : Meet (Q.word a) (Q.word b)) (len : a.length = b.length) : a = b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons i a ih =>
    cases b with
    | nil => simp at len
    | cons j b =>
      have ab := ih (m.before (Q.grows _ _) (Q.grows _ _)) (by simpa using len)
      subst b
      have ij := Q.inj a (m.before (Q.edge _ _) (Q.edge _ _)).next
      rw [ij]

theorem ordered (m : Meet (Q.word a) (Q.word b)) (len : a.length ≤ b.length) :
    Q.word a <+: Q.word b ∧ Below (Q.tree b) (Q.tree a) := by
  induction b with
  | nil =>
    have h := Q.atDepth m (le_antisymm len (Nat.zero_le _))
    subst a
    exact ⟨List.prefix_refl _,Below.refl _⟩
  | cons i b ih =>
    rcases len.eq_or_lt with e | lt
    · have h := Q.atDepth m e
      subst a
      exact ⟨List.prefix_refl _,Below.refl _⟩
    have h := m.before (List.prefix_refl _) (Q.grows b i)
    obtain ⟨g,l⟩ := ih h (Nat.le_of_lt_succ lt)
    exact ⟨g.trans (Q.grows b i),(Q.nest b i).trans l⟩

theorem strictDepth (h : Q.word a ++ [i] <+: Q.word b) : a.length < b.length := by
  by_contra! le
  have m : Meet (Q.word b) (Q.word a) := Or.inr ((List.prefix_append _ _).trans h)
  have l := (Q.ordered m le).1.length_le
  have t := h.length_le
  simp only [List.length_append,List.length_cons,List.length_nil] at t
  omega

end Scheme

structure Live (J : Type) where
  ok : Node J → Prop
  root : ok []
  earlier : ∀ {i h}, ok (i::h) → ok h
  many : ∀ h, ok h → Big {i | ok (i::h)}

variable {L : Live J}

theorem climb (Q : Scheme J) (good : L.ok b) {n : ℕ} (len : n ≤ b.length) :
    ∃ t, L.ok t ∧ t.length = n ∧ Q.word t <+: Q.word b := by
  induction b with
  | nil => exact ⟨[],good,(le_antisymm len (Nat.zero_le _)).symm,List.prefix_refl _⟩
  | cons i b ih =>
    rcases len.eq_or_lt with e | lt
    · exact ⟨_,good,e.symm,List.prefix_refl _⟩
    obtain ⟨t,ht,et,st⟩ := ih (L.earlier good) (Nat.le_of_lt_succ lt)
    exact ⟨t,ht,et,st.trans (Q.grows b i)⟩

/-- Any occurrence of a bit immediately past a stem identifies
the next split uniquely, even if it was read many levels later. -/
theorem nextSplit (Q : Scheme J) (good : L.ok b) (h : Q.word a ++ [i] <+: Q.word b) :
    ∃ k, L.ok (k::a) ∧ Q.label a k = i ∧ Q.word (k::a) <+: Q.word b := by
  obtain ⟨t,ht,et,st⟩ := climb Q good (Nat.succ_le_of_lt (Q.strictDepth h))
  cases t with
  | nil => simp at et
  | cons k t =>
    have meet : Meet (Q.word t) (Q.word a) :=
      List.prefix_or_prefix_of_prefix ((Q.grows t k).trans st)
        ((List.prefix_append _ _).trans h)
    have e := Q.atDepth meet (by simpa using et)
    subst t
    have branch : Meet (Q.word a ++ [Q.label a k]) (Q.word a ++ [i]) :=
      List.prefix_or_prefix_of_prefix ((Q.edge a k).trans st) h
    exact ⟨k,ht,branch.next,st⟩

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type} {p r : Tree J} {a b : Node J} {i : K J}

/-- Take all initial segments of the surviving splitting nodes. -/
def fused (Q : Scheme J) (L : Live J) : Tree J where
  nodes := {t | ∃ h, L.ok h ∧ t <+: Q.word h}
  empty := ⟨[],L.root,List.nil_prefix⟩
  down := by
    rintro s t st ⟨h,hh,g⟩
    exact ⟨h,hh,st.trans g⟩
  split := by
    rintro s ⟨h,hh,g⟩
    refine ⟨Q.word h,g,?_⟩
    exact (L.many h hh).push (Q.inj h) fun k hk => ⟨k::h,hk,Q.edge h k⟩

theorem fusedRoot (Q : Scheme J) (L : Live J) : Below (fused Q L) (Q.tree []) := by
  rintro t ⟨h,_,le⟩
  exact (Q.tree []).down le (Q.underRoot h (Q.mem h))

theorem rootFixed (Q : Scheme J) (L : Live J) : Fixes (fused Q L) (Q.word []) := by
  refine ⟨⟨[],L.root,List.prefix_refl _⟩,?_⟩
  rintro t ⟨h,_,le⟩
  exact List.prefix_or_prefix_of_prefix (Q.rootBefore _) le

variable {Q : Scheme J} {L : Live J}

theorem recoverChild (sub : Below r (fused Q L)) (step : Q.word a ++ [i] ∈ r.nodes) :
    ∃ k, L.ok (k::a) ∧ Q.word (k::a) ∈ r.nodes := by
  obtain ⟨b,hb,ab⟩ := sub step
  obtain ⟨k,hk,lab,_⟩ := nextSplit Q hb ab
  obtain ⟨t,ht,le,len⟩ := r.extendTo _ step (Q.word (k::a)).length
  obtain ⟨d,hd,td⟩ := sub ht
  obtain ⟨j,_,lj,gd⟩ := nextSplit Q hd (le.trans td)
  have e := Q.inj a (lj.trans lab.symm)
  subst j
  have meet : Meet (Q.word (k::a)) t := List.prefix_or_prefix_of_prefix gd td
  exact ⟨k,hk,r.down (meet.forward len) ht⟩

theorem atEveryDepth (sub : Below r (fused Q L)) (n : ℕ) :
    ∃ h, h.length = n ∧ L.ok h ∧ Q.word h ∈ r.nodes := by
  induction n with
  | zero => exact ⟨[],rfl,L.root,((rootFixed Q L).shrink sub).1⟩
  | succ n ih =>
    obtain ⟨h,len,_,hs⟩ := ih
    obtain ⟨i,hi⟩ := r.extendOne _ hs
    obtain ⟨k,hk,ht⟩ := recoverChild sub hi
    exact ⟨k::h,by simp [len],hk,ht⟩

/-- The cone at a chosen split in a subtree is a common extension
with the condition responsible for the corresponding decision. -/
theorem commonTail (sub : Below r (fused Q L)) (ha : Q.word a ∈ r.nodes) :
    Below (cone r _ ha) (Q.tree a) := by
  rintro t ⟨ht,cmp⟩
  rcases cmp with le | le
  · obtain ⟨b,_,g⟩ := sub ht
    have m : Meet (Q.word a) (Q.word b) := Or.inl (le.trans g)
    rcases le_total a.length b.length with ab | ba
    · exact (Q.tree a).down g ((Q.ordered m ab).2 (Q.mem b))
    · exact (Q.tree a).down (g.trans (Q.ordered m.symm ba).1) (Q.mem a)
  exact (Q.tree a).down le (Q.mem a)

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type}

theorem rootChoices (p : Tree J) :
    ∃ s ∈ p.nodes, ∃ l : K J → K J, Function.Injective l ∧ ∀ k, s ++ [l k] ∈ p.nodes := by
  obtain ⟨s,_,l,hl,h⟩ := p.split _ p.empty
  exact ⟨s,p.down (List.prefix_append _ _) (h ∅),l,hl,h⟩

/-- Any splitting node in a tree deciding an initial segment
has to extend that segment. -/
theorem splitPast [Nonempty J] {p : Tree J} {u s : Node J} (h : Fixes p u)
    {l : K J → K J} (inj : Function.Injective l) (large : ∀ k, s ++ [l k] ∈ p.nodes) :
    u <+: s := by
  by_cases le : u.length ≤ s.length
  · have m : Meet u s := h.2 _ (p.down (List.prefix_append _ _) (large ∅))
    exact m.forward le
  have ext (k) : s ++ [l k] <+: u :=
    (show Meet u _ from h.2 _ (large k)).symm.forward (by simp; omega)
  have e : Meet (s ++ [l ∅]) (s ++ [l Set.univ]) :=
    List.prefix_or_prefix_of_prefix (ext _) (ext _)
  exact (Set.empty_ne_univ (inj e.next)).elim

structure Choices (p : Tree J) (E : J → Tree J → J → Prop) where
  stem : {q // Below q p} → Node J
  hit : ∀ q, stem q ∈ q.val.nodes
  lab : {q // Below q p} → K J → K J
  inj : ∀ q, Function.Injective (lab q)
  next : {q // Below q p} → J → K J → {q // Below q p}
  out : {q // Below q p} → J → K J → J
  nest : ∀ q i k, Below (next q i k).val q.val
  grows : ∀ q i k, stem q ++ [lab q k] <+: stem (next q i k)
  result : ∀ q i k, E i (next q i k).val (out q i k)

variable {p : Tree J} {E : J → Tree J → J → Prop}

theorem prepare [Nonempty J]
    (dense : ∀ i q, Below q p → ∃ r, Below r q ∧ ∃ v, E i r v) :
    Nonempty (Choices p E) := by
  let A := {q // Below q p}
  choose s hs l hl h using fun q : A => rootChoices q.val
  let sub (q : A) (k : K J) := cone q.val _ (h q k)
  have down (q : A) (k) : Below (sub q k) q.val := coneBelow _ _ _
  have ex (q : A) (i : J) (k : K J) : ∃ r : A, ∃ v, Below r.val (sub q k) ∧ E i r.val v := by
    obtain ⟨t,ht,v,hv⟩ := dense i _ ((down q k).trans q.property)
    exact ⟨⟨t,ht.trans ((down q k).trans q.property)⟩,v,ht,hv⟩
  choose next out hn say using ex
  refine ⟨⟨s,hs,l,hl,next,out,fun q i k => (hn q i k).trans (down _ _),?_,say⟩⟩
  intro q i k
  have fix := (coneFixes _ _ (h q k)).shrink (hn q i k)
  exact splitPast fix (hl _) (h _)

namespace Choices

variable (C : Choices p E)

def follow : Node J → List J → {q // Below q p}
  | [], _ => ⟨p,Below.refl _⟩
  | _::_, [] => ⟨p,Below.refl _⟩
  | k::h, i::v => C.next (follow h v) i k

def values (a : J) : Node J → List J → J
  | [], _ => a
  | _::_, [] => a
  | k::h, i::v => C.out (C.follow h v) i k

def atNode (e : ℕ → J) (h : Node J) := C.follow h (past e h)

theorem nextEq (e : ℕ → J) (h : Node J) (k : K J) :
    C.atNode e (k::h) = C.next (C.atNode e h) (e h.length) k := by
  rw [atNode,pastNext,follow]
  rfl

def build (e : ℕ → J) : Scheme J where
  tree h := (C.atNode e h).val
  word h := C.stem (C.atNode e h)
  mem h := C.hit _
  label h := C.lab (C.atNode e h)
  inj h := C.inj _
  edge h k := by rw [C.nextEq]; exact C.grows _ _ _
  nest h k := by rw [C.nextEq]; exact C.nest _ _ _

theorem records (e : ℕ → J) (a : J) (h : Node J) (k : K J) :
    E (e h.length) ((C.build e).tree (k::h)) (C.values a (k::h) (past e (k::h))) := by
  change E _ (C.atNode e (k::h)).val _
  rw [C.nextEq,pastNext,values]
  exact C.result _ _ _

end Choices

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type} {G : Node J → Prop}

def stays (G : Node J → Prop) : Node J → Prop
  | [] => ¬Blocked G []
  | i::h => (¬Blocked G (i::h)) ∧ stays G h

theorem staysHere {h : Node J} (good : stays G h) : ¬Blocked G h := by
  cases h with
  | nil => exact good
  | cons => exact good.1

def liveSet (root : ¬Blocked G []) : Live J where
  ok := stays G
  root := root
  earlier h := h.2
  many h active := by
    obtain ⟨f,hf,hg⟩ := viableBig (staysHere active)
    exact ⟨f,hf,fun i => ⟨hg i,active⟩⟩

theorem stationaryPreserved (J : Type) [LinearOrder J] [Uncountable J]
    (count : ∀ d : J, Countable (Set.Iio d)) : Preserves J := by
  intro S hs p E dense
  obtain ⟨C⟩ := prepare dense
  let a := Classical.arbitrary J
  obtain ⟨d,hd,ad,v⟩ := viablePoint hs a (C.values a)
  let := count d
  obtain ⟨e,bd,sur⟩ := enumeratePoint d a ad
  let Q := C.build e
  let L := liveSet v
  have base : Below (Q.tree []) p := (C.atNode e []).property
  refine ⟨fused Q L,(fusedRoot Q L).trans base,d,hd,?_⟩
  intro i hi r hr
  obtain ⟨n,rfl⟩ := sur i hi
  obtain ⟨h,len,ok,mem⟩ := atEveryDepth hr (n+1)
  have good := viableGood (staysHere (show stays (Good (C.values a) d) h from ok))
  have lt := good _ (pastBound bd h)
  refine ⟨_,_,_,coneBelow r _ mem,commonTail hr mem,lt,?_⟩
  cases h with
  | nil => simp at len
  | cons k h =>
    have eq : h.length = n := by simpa using len
    rw [← eq]
    exact C.records _ _ _ _

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type} {A : Set J} {b : J → Ray} {p q r : Code A}

theorem Adds.trans (h : Adds b r q) (k : Adds b q p) : Adds b r p := by
  refine ⟨fun _ e => h.1 (k.1 e),fun _ e => h.2.1 (k.2.1 e),?_⟩
  intro w hw wn j hj
  by_cases e : w ∈ q.marks
  · exact k.2.2 w e wn j hj
  · exact h.2.2 w hw e j (k.2.1 hj)

theorem merge {Y : Set Word} (hp : Allows b p Y) (hq : Allows b q Y) :
    ∃ r, Adds b r p ∧ Adds b r q := by
  classical
  let r : Code A := ⟨p.marks ∪ q.marks,p.block ∪ q.block,
    fun j hj => (Finset.mem_union.mp hj).elim (p.legal j) (q.legal j)⟩
  have sub (w) (hw : w ∈ r.marks) : w ∈ Y :=
    (Finset.mem_union.mp hw).elim (hp.1 _) (hq.1 _)
  exact ⟨r,⟨Finset.subset_union_left,Finset.subset_union_left,
      fun w hw => hp.2 _ (sub _ hw)⟩,Finset.subset_union_right,Finset.subset_union_right,
      fun w hw => hq.2 _ (sub _ hw)⟩

theorem marksCentered (b : J → Ray) (p q : Code A) (eq : p.marks = q.marks) :
    ∃ r, Adds b r p ∧ Adds b r q := by
  have allow (r : Code A) : Allows b r (r.marks : Set Word) :=
    ⟨fun _ e => e,fun _ e hn => (hn e).elim⟩
  exact merge (allow p) (by rw [eq]; exact allow q)

theorem restrain (b : J → Ray) (p : Code A) (j : J) (hj : j ∈ A) :
    ∃ q, Adds b q p ∧ j ∈ q.block := by
  classical
  let q : Code A := ⟨p.marks,insert j p.block,fun i hi =>
    (Finset.mem_insert.mp hi).elim (fun eq => eq.symm ▸ hj) (p.legal _)⟩
  exact ⟨q,⟨fun _ e => e,fun _ e => Finset.mem_insert_of_mem e,
    fun _ e hn => (hn e).elim⟩,Finset.mem_insert_self _ _⟩

theorem restraintBound (b : J → Ray) (p : Code A) (j : J) (hj : j ∈ p.block) :
    ∃ n, ∀ Y, Allows b p Y → ∀ k ≥ n, seg (b j) k ∉ Y := by
  refine ⟨p.marks.sup List.length + 1,?_⟩
  intro Y ok k hk h
  have bad : seg (b j) k ∉ p.marks := by
    intro hm
    have le := Finset.le_sup (f := List.length) hm
    rw [segLength] at le
    exact (Nat.not_succ_le_self _) (hk.trans le)
  exact ok.2 _ h bad _ hj ⟨k,rfl⟩

theorem longMark (inj : Function.Injective b) (p : Code A) (j : J) (hj : j ∉ A) (n : ℕ) :
    ∃ q, Adds b q p ∧ ∃ k ≥ n, seg (b j) k ∈ q.marks := by
  classical
  have diff (i : J) : ∃ k, i ∈ p.block → b i k ≠ b j k := by
    by_contra! no
    have eq := inj (funext fun k => (no k).2)
    exact hj (eq ▸ p.legal _ (no 0).1)
  choose pos hp using diff
  let k := max n (p.block.sup pos + 1)
  have fresh (i) (hi : i ∈ p.block) : ¬onPath (b i) (seg (b j) k) := by
    rintro ⟨m,eq⟩
    have me : k = m := by simpa using congrArg List.length eq
    subst m
    have lt : pos i < k := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup hi))
      (le_max_right _ _)
    have h := congrArg (fun s : Word => s[pos i]?) eq
    simp [seg,lt] at h
    exact hp i hi h.symm
  let q : Code A := ⟨insert (seg (b j) k) p.marks,p.block,p.legal⟩
  refine ⟨q,⟨fun _ e => Finset.mem_insert_of_mem e,fun _ e => e,?_⟩,
    k,le_max_left _ _,Finset.mem_insert_self _ _⟩
  intro w hw hn
  rw [(Finset.mem_insert.mp hw).resolve_right hn]
  exact fresh

end OMA.S_mo_495314

namespace OMA.S_mo_495314

variable {J : Type} {A : Set J} {b : J → Ray}

theorem coding (inj : Function.Injective b) (A : Set J) : Coding b A :=
  ⟨⟨∅,∅,by simp⟩,fun _ _ _ => Adds.trans,marksCentered _,
    fun _ _ _ => merge,restrain _,longMark inj,restraintBound _⟩

theorem recover (b : J → Ray) (A : Set J) : Recover b A := by
  intro G Y allows hits unbounded generic
  constructor
  · ext j
    constructor
    · intro hj
      obtain ⟨p,hp,hj⟩ := hits j hj
      obtain ⟨n,hn⟩ := restraintBound b p j hj
      exact ⟨n,hn _ (allows p hp)⟩
    · rintro ⟨n,hn⟩
      by_contra no
      obtain ⟨p,hp,k,hk,hm⟩ := unbounded j no n
      exact hn k hk ((allows p hp).1 _ hm)
  · exact Set.ext fun p => ⟨allows p,fun h => generic p (fun q hq => merge (allows _ hq) h)⟩

theorem packMarks : ∃ g : Set Word → Ray, Function.Injective g := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Word
  refine ⟨fun Y n => decide (n ∈ e '' Y),?_⟩
  intro X Y eq
  ext w
  have atW := congrFun eq (e w)
  simpa [he.mem_set_image] using atW

theorem cohenColumns : Columns := by
  refine ⟨inferInstance,?_⟩
  intro n D dense p
  let s (i : Fin n) := p[i.val]?.getD []
  obtain ⟨t,ht,good⟩ := dense s
  let u (i : ℕ) := if hi : i < n then t ⟨i,hi⟩ else p[i]?.getD []
  let q := List.ofFn (fun i : Fin (max n p.length) => u i.val)
  have len : q.length = max n p.length := List.length_ofFn
  have hq (i) (hi : i < q.length) : q[i] = u i := List.getElem_ofFn hi
  refine ⟨q,⟨(le_max_right _ _).trans len.ge,?_⟩,t,good,?_⟩
  · intro i hi
    rw [hq]
    by_cases h : i < n
    · simpa [s,u,h,List.getElem?_eq_getElem hi] using ht ⟨i,h⟩
    · simp [u,h,List.getElem?_eq_getElem hi]
  · intro i
    have hi : i.val < q.length := by rw [len]; exact i.isLt.trans_le (le_max_left _ _)
    rw [List.getElem?_eq_getElem hi,hq]
    simp [u]

end OMA.S_mo_495314

open OMA.S_mo_495314

theorem OMA.solution : type_of% @OMA.S_mo_495314.main := by
  intro J _ _ count
  exact ⟨stationaryPreserved J count,readback J,escapes J,packBranch J,
    fun b inj A => ⟨coding inj A,recover b A⟩,packMarks,cohenColumns⟩
