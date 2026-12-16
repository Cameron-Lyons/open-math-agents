import OMAStatements.S_mo_419219
import Mathlib.Tactic.Choose

/-!
# Recovering a countable potential copy

Every countably presentable state can be represented by one of
countably many states. Consequently a state is countably presentable
as soon as all its immediate successors are. We apply this first
along the well-founded part of the clock. Outside that part the
counter values are invisible, giving a countable presentation
directly. Inside it the readings and the remaining time can both
be recovered. Thus equivalent roots pass all bounded tests. Finally
we close a countable subset under representatives of extension types.
-/

namespace OMA.S_mo_419219

variable {U J A B C : Type} {E : Net A} {F : Net B} {G : Net C}

theorem Sim.self (E : Net A) (x : A) : Sim E E x x := by
  refine ⟨Eq,?_,rfl⟩
  rintro a _ rfl n
  exact ⟨fun b h => ⟨b,h,rfl⟩,fun b h => ⟨b,h,rfl⟩⟩

theorem Sim.symm {a b} (h : Sim E F a b) : Sim F E b a := by
  obtain ⟨R,hR,h⟩ := h
  exact ⟨fun y x => R x y,fun y x hr n =>
    ⟨(hR x y hr n).2,(hR x y hr n).1⟩,h⟩

theorem Sim.trans {a b c} (h : Sim E F a b) (k : Sim F G b c) : Sim E G a c := by
  obtain ⟨R,hR,h⟩ := h
  obtain ⟨S,hS,k⟩ := k
  refine ⟨fun x z => ∃ y, R x y ∧ S y z,?_,b,h,k⟩
  rintro x z ⟨y,hr,hs⟩ n
  constructor
  · intro u hu
    obtain ⟨v,hv,h1⟩ := (hR x y hr n).1 u hu
    obtain ⟨w,hw,h2⟩ := (hS y z hs n).1 v hv
    exact ⟨w,hw,v,h1,h2⟩
  · intro w hw
    obtain ⟨v,hv,h2⟩ := (hS y z hs n).2 w hw
    obtain ⟨u,hu,h1⟩ := (hR x y hr n).2 v hv
    exact ⟨u,hu,v,h1,h2⟩

theorem Sim.forth {a b} (h : Sim E F a b) {n x} (hx : E n a x) :
    ∃ y, F n b y ∧ Sim E F x y := by
  obtain ⟨R,hR,h⟩ := h
  obtain ⟨y,hy,hr⟩ := (hR a b h n).1 x hx
  exact ⟨y,hy,R,hR,hr⟩

def Small (E : Net A) (x : A) : Prop := ∃ F : Net ℕ, ∃ i, Sim E F x i

theorem Small.step {x y : A} {n} (h : Small E x) (hy : E n x y) : Small E y := by
  obtain ⟨F,i,h⟩ := h
  obtain ⟨j,_,hj⟩ := h.forth hy
  exact ⟨F,j,hj⟩

/-- Replace the system by countably many representatives, closing edges
up to bisimilarity. The new edges need not be decidable. -/
theorem present {S : Set A} (hc : S.Countable) {a : A} (ha : a ∈ S)
    (closed : ∀ x ∈ S, ∀ n y, E n x y → ∃ z ∈ S, Sim E E y z) : Small E a := by
  obtain ⟨g,hg⟩ := hc.exists_eq_range ⟨a,ha⟩
  have mem (i) : g i ∈ S := by rw [hg]; exact Set.mem_range_self _
  let F : Net ℕ := fun n i j => ∃ u, E n (g i) u ∧ Sim E E u (g j)
  obtain ⟨i,rfl⟩ := (show a ∈ Set.range g from hg ▸ ha)
  refine ⟨F,i,fun x j => Sim E E x (g j),?_,Sim.self _ _⟩
  intro x j h n
  constructor
  · intro y he
    obtain ⟨w,hw,hs⟩ := h.forth he
    obtain ⟨z,hz,hzw⟩ := closed _ (mem j) n w hw
    obtain ⟨k,rfl⟩ := (show z ∈ Set.range g from hg ▸ hz)
    exact ⟨k,⟨w,hw,hzw⟩,hs.trans hzw⟩
  · rintro k ⟨u,hu,hs⟩
    obtain ⟨y,hy,hyu⟩ := h.symm.forth hu
    exact ⟨y,hy,hyu.symm.trans hs⟩

variable [LinearOrder J] {d : Diagram U} {D : Type} [Preorder D]

/-- All countably presentable states together have a countable set of
representatives. We use countability of the shadow only here. -/
theorem representatives (V : View U J D d) (hc : (shadow V).Countable) :
    ∃ S : Set (State U J), S.Countable ∧ (∀ x ∈ S, Small (Step d) x) ∧
      ∀ x : State U J, Small (Step d) x → ∃ y ∈ S, Sim (Step d) (Step d) x y := by
  let T : Set D := {b | ∃ (E : Net ℕ) (i : ℕ) (s : State U J),
    V.tree E i = b ∧ Sim (Step d) E s i}
  have ct : T.Countable := by
    apply hc.mono
    rintro _ ⟨E,i,s,rfl,hs⟩
    exact ⟨V.treeCount _ _,V.effective _ _ s hs⟩
  have ex (b : T) : ∃ (E : Net ℕ) (i : ℕ) (s : State U J),
      V.tree E i = b.val ∧ Sim (Step d) E s i := b.property
  choose E i s he hs using ex
  let := ct.to_subtype
  refine ⟨Set.range s,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact ⟨E b,i b,hs b⟩
  · rintro x ⟨F,j,hx⟩
    let b : T := ⟨V.tree F j,F,j,x,rfl,hx⟩
    exact ⟨s b,Set.mem_range_self _,hx.trans
      ((V.reflect _ _ _ _ (he b).symm).trans (hs b).symm)⟩

theorem fromChildren (V : View U J D d) (hc : (shadow V).Countable)
    (x : State U J) (h : ∀ n y, Step d n x y → Small (Step d) y) : Small (Step d) x := by
  obtain ⟨S,hS,hs,covers⟩ := representatives V hc
  apply present (hS.insert x) (Set.mem_insert _ _)
  intro z hz n y hy
  have sm : Small (Step d) y := by
    rcases hz with rfl | hz
    · exact h n y hy
    · exact (hs z hz).step hy
  obtain ⟨u,hu,he⟩ := covers _ sm
  exact ⟨u,Set.mem_insert_of_mem _ hu,he⟩

end OMA.S_mo_419219

namespace OMA.S_mo_419219

open State

variable {U J : Type} [LinearOrder J] {d : Diagram U}

inductive Blur (H : Clock J) : State U J → State U J → Prop where
  | refl (x) : Blur H x x
  | unreadable {i j} (n m : ℕ) : i ∉ H.good → j ∉ H.good → Blur H (tick i n) (tick j m)
  | hide {z} (i v w) : z ∉ H.good → Blur H (cell z i v) (cell z i w)

theorem Blur.symm {H : Clock J} {s t : State U J} (h : Blur H s t) : Blur H t s := by
  cases h with
  | refl => exact Blur.refl _
  | unreadable _ _ h1 h2 => exact Blur.unreadable _ _ h2 h1
  | hide _ _ _ hz => exact Blur.hide _ _ _ hz

theorem precedes (H : Clock J) {i j} (hi : i ∈ H.good) (hj : j ∉ H.good) : i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · exact (hj (h ▸ hi)).elim
  · exact (hj (H.down hi h)).elim

theorem Blur.respond {H : Clock J} {s t : State U J} (h : Blur H s t)
    {n x} (hx : Step d n s x) : ∃ y, Step d n t y ∧ Blur H x y := by
  cases h with
  | refl => exact ⟨x,hx,Blur.refl x⟩
  | @unreadable i j a b hi hj =>
    obtain ⟨l,hl,hb⟩ := H.tail _ hj
    cases hx with
    | @lower _ _ k hk =>
      by_cases he : k ∈ H.good
      · exact ⟨_,Step.lower (precedes H he hj),Blur.refl _⟩
      · exact ⟨_,Step.lower hl,Blur.unreadable _ _ he hb⟩
    | count => exact ⟨_,Step.lower hl,Blur.unreadable _ _ hi hb⟩
  | hide i v w hz =>
    cases hx with
    | clock => exact ⟨_,Step.clock,Blur.refl _⟩
    | read => exact ⟨_,Step.read,Blur.unreadable _ _ hz hz⟩
    | move u hu => exact ⟨_,Step.move u hu,Blur.hide _ _ _ hz⟩

/-- The outer index z stays fixed, so all later readings are hidden too. -/
theorem Blur.sim {H : Clock J} {s t : State U J} (h : Blur H s t) :
    Sim (Step d) (Step d) s t := by
  refine ⟨Blur H,?_,h⟩
  intro a b hab n
  constructor
  · exact fun _ hx => hab.respond hx
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hab.symm.respond hy
    exact ⟨x,hx,hxy.symm⟩

def ticks (U J : Type) : Set (State U J) :=
  Set.range (fun p : J × ℕ => tick p.1 p.2)

omit [LinearOrder J] in
theorem tickMem (i : J) (n : ℕ) : tick i n ∈ ticks U J := ⟨(i,n),rfl⟩

theorem tickClosed {s t : State U J} {n} (hs : s ∈ ticks U J) (ht : Step d n s t) :
    t ∈ ticks U J := by
  obtain ⟨⟨i,k⟩,rfl⟩ := hs
  cases ht <;> exact tickMem _ _

variable [Countable J]

theorem smallTick (d : Diagram U) (i : J) (n : ℕ) :
    Small (Step d) (tick i n) := by
  apply present (S := ticks U J) (Set.countable_range _) (tickMem _ _)
  exact fun _ hs _ t ht => ⟨t,tickClosed hs ht,Sim.self _ _⟩

theorem smallTail (H : Clock J) (d : Diagram U) {z : J} (hz : z ∉ H.good)
    (i : J) (v : Tup U) : Small (Step d) (cell z i v) := by
  let S : Set (State U J) := Set.range (fun k => cell z k v)
  have hc : (ticks U J ∪ S).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  apply present hc (Or.inr ⟨i,rfl⟩)
  intro a ha n b hb
  rcases ha with h | ⟨k,rfl⟩
  · exact ⟨b,Or.inl (tickClosed h hb),Sim.self _ _⟩
  cases hb with
  | read | clock => exact ⟨_,Or.inl (tickMem _ _),Sim.self _ _⟩
  | @move _ _ _ j x hj => exact ⟨cell z j v,Or.inr ⟨j,rfl⟩,(Blur.hide _ _ _ hz).sim⟩

variable {D : Type} [Preorder D]

theorem smallInitial (H : Clock J) (V : View U J D d) (hc : (shadow V).Countable)
    (z i : J) (hi : i ∈ H.good) (v : Tup U) : Small (Step d) (cell z i v) := by
  induction i using H.wf.induction generalizing v with
  | h i ih =>
    apply fromChildren V hc
    intro n y hy
    cases hy with
    | read | clock => exact smallTick _ _ _
    | move x hlt => exact ih _ ⟨hlt,hi⟩ (H.down hi hlt) _

theorem smallRoot (H : Clock J) (V : View U J D d) (hc : (shadow V).Countable)
    (v : Tup U) : Small (Step (J := J) d) (root v) := by
  apply fromChildren V hc
  intro n y hy
  cases hy with
  | start i =>
    by_cases hi : i ∈ H.good
    · exact smallInitial H V hc i i hi v
    · exact smallTail H d hi i v

end OMA.S_mo_419219

namespace OMA.S_mo_419219

open State
variable {U J : Type} [LinearOrder J] {d : Diagram U} {H : Clock J}

abbrev Same (d : Diagram U) (s t : State U J) := Sim (Step d) (Step d) s t

/-- A well-founded counter cannot be bisimilar to one of its children. -/
theorem noLoop {i : J} (hi : i ∈ H.good) (n : ℕ) {s : State U J}
    (e : Step d 4 (tick i n) s) : ¬ Same d (tick i n) s := by
  induction i using H.wf.induction generalizing n s with
  | h i ih =>
    induction n using Nat.strong_induction_on generalizing s with
    | h n smaller =>
      intro hsim
      obtain ⟨t,ht,hs⟩ := hsim.forth e
      cases e with
      | lower he => exact ih _ ⟨he,hi⟩ (H.down hi he) 0 ht hs
      | count he => exact smaller _ he ht hs

theorem noParent {i : J} (hi : i ∈ H.good) (n : ℕ) {s : State U J}
    (e : Step d 4 s (tick i n)) : ¬ Same d (tick i n) s := by
  intro h
  obtain ⟨t,ht,hs⟩ := h.symm.forth e
  exact noLoop hi n ht hs

theorem indexEq {i j} (hi : i ∈ H.good) (h : Same d (tick i 0) (tick j 0)) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · exact (noParent hi 0 (Step.lower e) h).elim
  · exact e
  · exact (noLoop hi 0 (Step.lower e) h).elim

theorem valueEq {i n m} (hi : i ∈ H.good) (h : Same d (tick i n) (tick i m)) :
    n = m := by
  rcases lt_trichotomy n m with e | e | e
  · exact (noParent hi n (Step.count e) h).elim
  · exact e
  · exact (noLoop hi n (Step.count e) h).elim

theorem align {z z' i j v w} (hi : i ∈ H.good)
    (h : Same d (cell z i v) (cell z' j w)) : i = j := by
  obtain ⟨s,hs,he⟩ := h.forth Step.clock
  cases hs
  exact indexEq hi he

theorem decode {z i j v w} (hz : z ∈ H.good)
    (h : Same d (cell z i v) (cell z j w)) : d v = d w := by
  obtain ⟨s,hs,he⟩ := h.forth Step.read
  cases hs
  exact valueEq hz he

theorem response {z i j v w} (hi : i ∈ H.good)
    (h : Same d (cell z i v) (cell z i w)) (hj : j < i) (x : U) :
    ∃ y, Same d (cell z j (x::v)) (cell z j (y::w)) := by
  obtain ⟨s,hs,he⟩ := h.forth (Step.move x hj)
  cases hs with
  | move y _ =>
    have eq := align (H.down hi hj) he
    subst_vars
    exact ⟨y,he⟩

/-- A fixed good z protects the readings throughout a descending play.
Induct on the height available to the challenger. -/
theorem blocksLoss {z k i v w} (hz : z ∈ H.good) (hk : k ∈ H.good)
    (h : Same d (cell z k v) (cell z k w)) (ltik : i < k) : ¬ Loss d i v w := by
  induction k using H.wf.induction generalizing i v w with
  | h k ih =>
    intro hl
    have hi := H.down hk ltik
    cases hl with
    | atom bad => exact bad (decode hz h)
    | left x f lt sub =>
      obtain ⟨y,hy⟩ := response hk h ltik x
      exact ih i ⟨ltik,hk⟩ hi hy (lt y) (sub y)
    | right y f lt sub =>
      obtain ⟨x,hx⟩ := response hk h.symm ltik y
      exact ih i ⟨ltik,hk⟩ hi hx.symm (lt x) (sub x)

theorem readRoot (hl : Low H d) {v w}
    (hs : Same d (root (J := J) v) (root w)) : Twin d v w := by
  by_contra h
  obtain ⟨i,hi,loss⟩ := hl _ _ h
  obtain ⟨j,hj,lt⟩ := H.next _ hi
  obtain ⟨s,e,he⟩ := hs.forth (Step.start j)
  cases e with
  | start u =>
    have eq := align hj he
    subst u
    exact blocksLoss hj hj he lt loss

theorem searchLoss {A : Type} (T : Search H d A) (a : A) :
    Loss d (T.rank a) (T.l a) (T.r a) := by
  suffices ∀ i, ∀ b : A, T.rank b = i → Loss d i (T.l b) (T.r b) from this _ a rfl
  intro i
  induction i using H.wf.induction with
  | h i ih =>
    rintro b rfl
    by_cases h : d (T.l b) = d (T.r b)
    · rcases T.next b h with ⟨x,hx⟩ | ⟨y,hy⟩
      · choose f hf vl vr using hx
        apply Loss.left x (fun y => T.rank (f y)) hf
        intro y
        have l := ih _ ⟨hf y,T.bounded b⟩ (f y) rfl
        rwa [vl y,vr y] at l
      · choose f hf vl vr using hy
        apply Loss.right y (fun x => T.rank (f x)) hf
        intro x
        have l := ih _ ⟨hf x,T.bounded b⟩ (f x) rfl
        rwa [vl x,vr x] at l
    · exact Loss.atom h

end OMA.S_mo_419219

namespace OMA.S_mo_419219

variable {U : Type} {d : Diagram U}

theorem Twin.refl (d : Diagram U) (v) : Twin d v v := by
  refine ⟨Eq,?_,rfl⟩
  rintro a b rfl
  exact ⟨rfl,fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩⟩

theorem twinSystem (d : Diagram U) : System d (Twin d) := by
  rintro a b ⟨R,hr,h⟩
  obtain ⟨e,lt,rt⟩ := hr _ _ h
  refine ⟨e,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := lt x
    exact ⟨y,R,hr,hy⟩
  · intro y
    obtain ⟨x,hx⟩ := rt y
    exact ⟨x,R,hr,hx⟩

theorem Twin.trans {v w u} (h : Twin d v w) (k : Twin d w u) : Twin d v u := by
  refine ⟨fun a b => ∃ c, Twin d a c ∧ Twin d c b,?_,w,h,k⟩
  rintro a b ⟨c,ha,hb⟩
  obtain ⟨e,lt,rt⟩ := twinSystem d _ _ ha
  obtain ⟨f,lt',rt'⟩ := twinSystem d _ _ hb
  refine ⟨e.trans f,?_,?_⟩
  · intro x
    obtain ⟨z,hz⟩ := lt x
    obtain ⟨y,hy⟩ := lt' z
    exact ⟨y,_,hz,hy⟩
  · intro y
    obtain ⟨z,hz⟩ := rt' y
    obtain ⟨x,hx⟩ := rt z
    exact ⟨x,_,hx,hz⟩

def Over (S : Set U) (v : Tup U) : Prop := ∀ x ∈ v, x ∈ S

theorem tuples {S : Set U} (hS : S.Countable) : {v | Over S v}.Countable := by
  let := hS.to_subtype
  apply (Set.countable_range (fun v : List S => v.map Subtype.val)).mono
  intro v hv
  change Over S v at hv
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons x v ih =>
    obtain ⟨w,hw⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    exact ⟨⟨x,hv x (by simp)⟩::w,congrArg (List.cons x) hw⟩

theorem stage {s : ℕ → Set U} (hm : Monotone s) {v} (hv : Over (⋃ n, s n) v) :
    ∃ n, Over (s n) v := by
  induction v with
  | nil => exact ⟨0,by simp [Over]⟩
  | cons x v ih =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hv x (by simp))
    obtain ⟨j,hj⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    refine ⟨max i j,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm (le_max_left _ _) hi
    · exact hm (le_max_right _ _) (hj _ hy)

theorem close [Infinite U] {I : Type} [Countable I] (F : I → Tup U → U) :
    ∃ S : Set U, S.Countable ∧ S.Infinite ∧ ∀ i v, Over S v → F i v ∈ S := by
  obtain ⟨T,_,hc,hi⟩ := (Set.infinite_univ (α := U)).exists_subset_countable_infinite
  let add (S : Set U) := S ∪ ⋃ i, F i '' {v | Over S v}
  let s : ℕ → Set U := Nat.rec T (fun _ S => add S)
  have hm : Monotone s := monotone_nat_of_le_succ fun _ _ hx => Or.inl hx
  have ct (n) : (s n).Countable := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      exact ih.union (Set.countable_iUnion (fun i => (tuples ih).image (F i)))
  refine ⟨⋃ n, s n, Set.countable_iUnion ct,
    hi.mono (fun _ hx => Set.mem_iUnion.mpr ⟨0,hx⟩),?_⟩
  intro i v hv
  obtain ⟨n,hn⟩ := stage hm hv
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inr (Set.mem_iUnion.mpr ⟨i,v,hn,rfl⟩)⟩

/-- Pick a representative of every extension type over each finite tuple.
The closure under these choices gives a countable potential copy. -/
theorem copyOfTypes [Infinite U] {I : Type} [Countable I] (c : Tup U → I)
    (hc : ∀ v w, c v = c w → Twin d v w) :
    ∃ S : Set U, S.Countable ∧ S.Infinite ∧ Copy d S := by
  classical
  have ex (i) (v : Tup U) : ∃ y, ∀ x, c (x::v) = i → c (y::v) = i := by
    by_cases h : ∃ x, c (x::v) = i
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ _ => hy⟩
    · exact ⟨Classical.arbitrary U,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose f hf using ex
  obtain ⟨S,hS,hi,closed⟩ := close f
  refine ⟨S,hS,hi,fun v w => Twin d v w ∧ Over S w,⟨Twin.refl _ _,by simp [Over]⟩,?_⟩
  rintro v w ⟨h,hw⟩
  obtain ⟨he,lt,rt⟩ := twinSystem d _ _ h
  refine ⟨hw,he,?_,?_⟩
  · intro x
    obtain ⟨u,hu⟩ := lt x
    let i := c (u::w)
    have hy := closed i w hw
    refine ⟨f i w,hy,hu.trans (hc _ _ (hf i w u rfl).symm),?_⟩
    simpa [Over] using And.intro hy hw
  · intro y hy
    obtain ⟨x,hx⟩ := rt y
    refine ⟨x,hx,?_⟩
    simpa [Over] using And.intro hy hw

end OMA.S_mo_419219

open OMA.S_mo_419219
open OMA.S_mo_419219.State

theorem OMA.solution : type_of% @OMA.S_mo_419219.main := by
  intro U J _ H d
  refine ⟨fun _ T a => searchLoss T a,?_⟩
  intro _ _ low D _ V hc
  obtain ⟨S,hS,_,covers⟩ := representatives V hc
  have ex (v : Tup U) : ∃ b : S, Same d (root v) b.val := by
    obtain ⟨x,hx,he⟩ := covers _ (smallRoot H V hc v)
    exact ⟨⟨x,hx⟩,he⟩
  choose c he using ex
  let := hS.to_subtype
  have types (v w) (e : c v = c w) : Twin d v w := by
    have h := he v
    rw [e] at h
    exact readRoot low (h.trans (he w).symm)
  obtain ⟨T,ht,hi,hcopy⟩ := copyOfTypes c types
  obtain ⟨sub,dom⟩ := V.invariant T hcopy
  exact ⟨⟨T,ht,hi,hcopy⟩,V.sub T,⟨V.subCount _ ht hi,sub⟩,
    fun _ h => h.2.trans dom⟩
