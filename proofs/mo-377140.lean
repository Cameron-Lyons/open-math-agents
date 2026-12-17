import OMAStatements.S_mo_377140

namespace OMA.S_mo_377140

variable (F : Frame)

lemma eq_rev {p : F.P} {x y : F.N} (h : F.eq p x y) : F.eq p y x := F.sym p x y h

lemma eq_step {p : F.P} {x y z : F.N} (h : F.eq p x y) (k : F.eq p y z) :
    F.eq p x z := F.trans p x y z h k

lemma eq_below {p q : F.P} {x y : F.N} (l : q ≤ p) (h : F.eq p x y) : F.eq q x y :=
  F.weak p q x y l h

lemma below {p q : F.P} {x a : F.N} (l : q ≤ p) (h : F.mem p x a) : F.mem q x a :=
  (F.member _ _ _).mpr fun r t => (F.member p _ _).mp h r (le_trans t l)

lemma right_mem {p : F.P} {x a b : F.N} (e : F.eq p a b) (h : F.mem p x a) : F.mem p x b :=
  F.congr _ _ _ _ e h

lemma left_mem {p : F.P} {x y a : F.N} (e : F.eq p x y) (h : F.mem p x a) : F.mem p y a := by
  refine (F.member _ _ _).mpr ?_
  intro q l
  obtain ⟨r, hr, s, z, hz, hs, ez⟩ := (F.member _ _ _).mp h q l
  exact ⟨r, hr, s, z, hz, hs, eq_step F (eq_rev F (eq_below F (le_trans hr l) e)) ez⟩

lemma from_body {p s : F.P} {x a : F.N} (h : (s,x) ∈ F.body a) (l : p ≤ s) : F.mem p x a :=
  (F.member _ _ _).mpr fun q t => ⟨q, le_rfl, s, x, h, le_trans t l, F.refl _ _⟩

lemma memb_density {p : F.P} {x a : F.N} (h : Dense F p fun r => F.mem r x a) :
    F.mem p x a := by
  refine (F.member _ _ _).mpr ?_
  intro q l
  obtain ⟨r, hr, hm⟩ := h q l
  obtain ⟨s, hs, w⟩ := (F.member _ _ _).mp hm r le_rfl
  exact ⟨s, le_trans hs hr, w⟩

lemma undoP (g : F.G) (p : F.P) : F.act g (F.act g⁻¹ p) = p := by
  rw [← F.mulP, mul_inv_cancel, F.idP]

lemma pullP (g : F.G) (p : F.P) : F.act g⁻¹ (F.act g p) = p := by
  rw [← F.mulP, inv_mul_cancel, F.idP]

lemma shiftMem (g : F.G) (p : F.P) (x a : F.N) (h : F.mem p x a) :
    F.mem (F.act g p) (F.move g x) (F.move g a) := by
  refine (F.member _ _ _).mpr ?_
  intro q hq
  have l := F.monoP g⁻¹ _ _ hq
  rw [pullP] at l
  obtain ⟨r, hr, s, z, hz, hs, ez⟩ := (F.member _ _ _).mp h _ l
  have t := F.monoP g _ _ hr
  rw [undoP] at t
  exact ⟨_, t, _, _, F.equiv g _ _ _ hz, F.monoP g _ _ hs, F.shiftEq g _ _ _ ez⟩

def Nodes (a : F.N) : Set F.N := Prod.snd '' F.body a

lemma nodes_cnt (a : F.N) : (Nodes F a).Countable := (F.cnt a).image _

lemma node {p : F.P} {x a : F.N} (h : (p,x) ∈ F.body a) : x ∈ Nodes F a :=
  ⟨(p,x),h,rfl⟩

lemma toNode {p : F.P} {x a : F.N} (h : F.mem p x a) :
    ∃ r, r ≤ p ∧ ∃ u ∈ Nodes F a, F.eq r x u := by
  obtain ⟨r, hr, s, u, hu, _, he⟩ := (F.member _ _ _).mp h p le_rfl
  exact ⟨_, hr, _, node F hu, he⟩

lemma fixOne (d : Finset ℕ) : Fixed F d 1 := fun i _ => F.idI i

lemma fixMul {d : Finset ℕ} {g h : F.G} (u : Fixed F d g) (v : Fixed F d h) :
    Fixed F d (g*h) := by
  intro i hi
  rw [F.mulI, v i hi, u i hi]

lemma splitFix {d e : Finset ℕ} {g : F.G} (u : Fixed F (d ∪ e) g) :
    Fixed F d g ∧ Fixed F e g :=
  ⟨fun i h => u i (Finset.mem_union.mpr (.inl h)), fun i h => u i (Finset.mem_union.mpr (.inr h))⟩

end OMA.S_mo_377140

namespace OMA.S_mo_377140

variable (F : Frame)

/-- One countable list of witnesses predense wherever the fiber is inhabited. -/
lemma rowList (R : F.P → F.N → Prop) :
    ∃ L : Set (F.P × F.N), L.Countable ∧ (∀ u ∈ L, R u.1 u.2) ∧
      ∀ p y, R p y → ∃ s z, (s,z) ∈ L ∧ ∃ r, r ≤ p ∧ r ≤ s := by
  obtain ⟨t, ht, hc, cover⟩ := F.ccc {p | ∃ y, R p y}
  let _ : Countable t := hc
  have w : ∀ p : t, ∃ y, R p.val y := fun p => ht p.property
  choose f hf using w
  refine ⟨Set.range (fun i : t => (i.val, f i)), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hf i
  · intro p y hy
    obtain ⟨s, hs, h⟩ := cover p ⟨y,hy⟩
    exact ⟨s, f ⟨s,hs⟩, ⟨⟨s,hs⟩, rfl⟩, h⟩

def Orbit (d : Finset ℕ) (L : Set (F.P × F.N)) : Set (F.P × F.N) :=
  {v | ∃ g, Fixed F d g ∧ ∃ u ∈ L, v = (F.act g u.1, F.move g u.2)}

lemma orbit_pack (d : Finset ℕ) (L : Set (F.P × F.N)) (hc : L.Countable) :
    ∃ b, F.body b = Orbit F d L := by
  apply F.pack
  · have _ : Countable L := hc
    apply (Set.countable_range (fun t : F.G × L =>
      (F.act t.1 t.2.val.1, F.move t.1 t.2.val.2))).mono
    rintro v ⟨g, _, u, hu, rfl⟩
    exact ⟨(g,⟨u,hu⟩), rfl⟩
  · refine ⟨d, ?_⟩
    intro g hg p y h
    obtain ⟨k,hk,u,hu,e⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨g*k, fixMul F hg hk, u, hu, by rw [F.mulP, F.mulN]⟩

lemma orbit_base {L : Set (F.P × F.N)} {p y} (d : Finset ℕ) (h : (p,y) ∈ L) :
    (p,y) ∈ Orbit F d L :=
  ⟨1, fixOne F _, (p,y), h, by simp only [F.idP, F.idN]⟩

/-- Countable predense lists, then close under all permutations fixing
the common support. The last implication is strong collection. -/
theorem collectOn (R : F.P → F.N → F.N → Prop) (hR : Binary F R)
    (S : Set F.N) (hc : S.Countable)
    (cover : ∀ p x y, R p x y → ∃ q, q ≤ p ∧ ∃ u ∈ S, F.eq q x u) :
    ∃ b, (∀ p x y, R p x y → Dense F p (fun q => ∃ z, F.mem q z b ∧ R q x z)) ∧
      (∀ p z, F.mem p z b → Dense F p (fun q => ∃ x, R q x z)) := by
  obtain ⟨down, sub, d, rot⟩ := hR
  choose L cnt sound pred using fun u : F.N => rowList F (fun p y => R p u y)
  let T := ⋃ u ∈ S, L u
  have ctT : T.Countable := hc.biUnion fun u _ => cnt u
  obtain ⟨b, hb⟩ := orbit_pack F d T ctT
  refine ⟨b, ?_, ?_⟩
  · intro p x y h q hq
    obtain ⟨s, hs, u, hu, ex⟩ := cover q x y (down _ _ _ _ hq h)
    have w := sub _ _ _ _ _ ex (F.refl _ _) (down _ _ _ _ (le_trans hs hq) h)
    obtain ⟨t,z,hz,r,hr,hr'⟩ := pred u s y w
    have zz : (t,z) ∈ F.body b := by
      rw [hb]
      exact orbit_base F d (L := T) (Set.mem_biUnion hu hz)
    refine ⟨r, le_trans hr hs, z, from_body F zz hr', ?_⟩
    exact sub _ _ _ _ _ (eq_rev F (eq_below F hr ex)) (F.refl _ _)
      (down _ _ u z hr' (sound u (t,z) hz))
  · intro p z h q hq
    obtain ⟨r,hr,s,w,hw,ls,e⟩ := (F.member _ _ _).mp h q hq
    rw [hb] at hw
    obtain ⟨g,hg,⟨t,v⟩,hv,et⟩ := hw
    obtain ⟨u,_,hl⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj et
    have a := rot g hg t u v (sound u (t,v) hl)
    exact ⟨r,hr,F.move g u,sub _ _ _ _ _ (F.refl _ _) (eq_rev F e)
      (down _ _ _ _ ls a)⟩

end OMA.S_mo_377140

namespace OMA.S_mo_377140

variable (F : Frame)

theorem strong : Collection F := by
  intro R hR a
  let T := fun p x y => F.mem p x a ∧ R p x y
  obtain ⟨da,ha⟩ := F.supp a
  obtain ⟨down,con,d,rot⟩ := hR
  have hT : Binary F T := by
    refine ⟨fun _ _ _ _ l h => ⟨below F l h.1, down _ _ _ _ l h.2⟩,
      fun _ _ _ _ _ e f h => ⟨left_mem F e h.1, con _ _ _ _ _ e f h.2⟩, da ∪ d, ?_⟩
    intro g hg p x y h
    obtain ⟨u,v⟩ := splitFix F hg
    have z := shiftMem F g _ _ _ h.1
    rw [ha g u] at z
    exact ⟨z,rot g v _ _ _ h.2⟩
  obtain ⟨b, f, k⟩ := collectOn F T hT _ (nodes_cnt F a) (fun _ _ _ h => toNode F h.1)
  refine ⟨b, ?_, k⟩
  intro p x y hx hy q hq
  obtain ⟨r,l,z,hz,_,hz'⟩ := f p x y ⟨hx,hy⟩ q hq
  exact ⟨r,l,z,hz,hz'⟩

/-- Turn a supported predicate with a countable local supply of names
into a single name, using collection on the diagonal. -/
lemma makeSet (T : F.P → F.N → Prop) (hT : Unary F T)
    (S : Set F.N) (hc : S.Countable)
    (cover : ∀ p x, T p x → ∃ q, q ≤ p ∧ ∃ u ∈ S, F.eq q x u) :
    ∃ b, ∀ p z, F.mem p z b ↔ Dense F p (fun q => T q z) := by
  let R := fun p x y => T p x ∧ F.eq p x y
  obtain ⟨down,con,d,rot⟩ := hT
  have hR : Binary F R := by
    refine ⟨fun _ _ _ _ l h => ⟨down _ _ _ l h.1, eq_below F l h.2⟩,
      fun _ _ _ _ _ e f h => ⟨con _ _ _ e h.1,
        eq_step F (eq_rev F e) (eq_step F h.2 f)⟩,
      d, fun g hg _ _ _ h => ⟨rot g hg _ _ h.1,F.shiftEq _ _ _ _ h.2⟩⟩
  obtain ⟨b,f,k⟩ := collectOn F R hR S hc (fun p x _ h => cover p x h.1)
  refine ⟨b, fun p z => ⟨?_,?_⟩⟩
  · intro h q hq
    obtain ⟨r,l,x,hx,e⟩ := k p z h q hq
    exact ⟨r,l,con _ _ _ e hx⟩
  · intro h
    apply memb_density F
    intro q hq
    obtain ⟨r,l,t⟩ := h q hq
    obtain ⟨s,ls,w,hw,_,e⟩ := f r z z ⟨t,F.refl _ _⟩ r le_rfl
    exact ⟨s,le_trans ls l,left_mem F (eq_rev F e) hw⟩

lemma separated : Separation F := by
  intro T hT a
  obtain ⟨da,ha⟩ := F.supp a
  obtain ⟨down,con,d,rot⟩ := hT
  apply makeSet F _ _ (Nodes F a) (nodes_cnt F a) (fun _ _ h => toNode F h.1)
  refine ⟨fun _ _ _ l h => ⟨below F l h.1,down _ _ _ l h.2⟩,
    fun _ _ _ e h => ⟨left_mem F e h.1, con _ _ _ e h.2⟩, da ∪ d, ?_⟩
  intro g hg p x h
  obtain ⟨u,v⟩ := splitFix F hg
  have z := shiftMem F g _ _ _ h.1
  rw [ha g u] at z
  exact ⟨z,rot g v _ _ h.2⟩

lemma unionName : UnionAxiom F := by
  intro a
  let T := fun p z => ∃ y, F.mem p z y ∧ F.mem p y a
  obtain ⟨d,hd⟩ := F.supp a
  have uni : Unary F T := by
    refine ⟨?_,?_,d,?_⟩
    · rintro p q z l ⟨y,h1,h2⟩
      exact ⟨y,below F l h1,below F l h2⟩
    · rintro p z w e ⟨y,h1,h2⟩
      exact ⟨y,left_mem F e h1,h2⟩
    · rintro g hg p z ⟨y,h1,h2⟩
      have k := shiftMem F g _ _ _ h2
      rw [hd g hg] at k
      exact ⟨_,shiftMem F g _ _ _ h1,k⟩
  apply makeSet F T uni _ ((nodes_cnt F a).biUnion fun u _ => nodes_cnt F u)
  rintro p z ⟨y,m,n⟩
  obtain ⟨r,l,u,hu,e⟩ := toNode F n
  obtain ⟨s,t,v,hv,e'⟩ := toNode F (right_mem F e (below F l m))
  exact ⟨s, le_trans t l, v, Set.mem_biUnion hu hv, e'⟩

lemma minimal (T : F.P → F.N → Prop) (hT : Unary F T) (x : F.N) :
    ∀ p, T p x → ∃ q, q ≤ p ∧ ∃ y, T q y ∧ ∀ r, r ≤ q → ∀ z, F.mem r z y → ¬ T r z := by
  induction x using F.wf.induction with
  | h x ih =>
    intro p hx
    by_cases h : ∃ r, r ≤ p ∧ ∃ z, F.mem r z x ∧ T r z
    · obtain ⟨r,hr,z,m,hz⟩ := h
      obtain ⟨s,ls,k,u,hu,_,e⟩ := (F.member _ _ _).mp m r le_rfl
      have t := hT.2.1 s _ _ e (hT.1 _ _ _ ls hz)
      obtain ⟨q,lq,w⟩ := ih u ⟨k,hu⟩ s t
      exact ⟨q, le_trans lq (le_trans ls hr), w⟩
    · exact ⟨p,le_rfl,x,hx, fun r hr z m hz => h ⟨r,hr,z,m,hz⟩⟩

lemma founded : Foundation F := by
  intro T hT p x hx q hq
  exact minimal F T hT x q (hT.1 _ _ _ hq hx)

end OMA.S_mo_377140

namespace OMA.S_mo_377140

variable (F : Frame)

lemma paired : Pairing F := by
  intro a b
  obtain ⟨d,hd⟩ := F.supp a
  obtain ⟨e,he⟩ := F.supp b
  let T := fun p z => F.eq p z a ∨ F.eq p z b
  have ht : Unary F T := by
    refine ⟨fun _ _ _ l h => Or.imp (eq_below F l) (eq_below F l) h,
      fun _ _ _ r h => Or.imp (eq_step F (eq_rev F r)) (eq_step F (eq_rev F r)) h, d ∪ e, ?_⟩
    intro g hg p z h
    obtain ⟨u,v⟩ := splitFix F hg
    rcases h with h|h
    · have m := F.shiftEq g _ _ _ h
      rw [hd g u] at m
      exact .inl m
    · have m := F.shiftEq g _ _ _ h
      rw [he g v] at m
      exact .inr m
  apply makeSet F T ht {a,b} ((Set.countable_singleton b).insert a)
  intro p z h
  rcases h with h|h
  · exact ⟨p,le_rfl,a,by simp,h⟩
  · exact ⟨p,le_rfl,b,by simp,h⟩

lemma presentRows {J : Type} [Countable J] (v : J → F.N)
    (turn : ∀ g i, ∃ j, F.move g (v i) = v j) : Present F v := by
  let S := Set.range fun i => (F.hi, v i)
  have h : ∃ a, F.body a = S := by
    refine F.pack S (Set.countable_range _) ⟨∅, ?_⟩
    intro g _ p z hz
    obtain ⟨i, e⟩ := hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨j,hj⟩ := turn g i
    exact ⟨j,by rw [F.topP, hj]⟩
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun p z => ⟨?_,?_⟩⟩
  · intro m q hq
    obtain ⟨r,l,s,w,hw,_,e⟩ := (F.member _ _ _).mp m q hq
    rw [ha] at hw
    obtain ⟨i,k⟩ := hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact ⟨r,l,i,e⟩
  · intro m
    refine (F.member _ _ _).mpr ?_
    intro q hq
    obtain ⟨r,l,i,e⟩ := m q hq
    exact ⟨r,l,F.hi,v i,by rw [ha];exact ⟨i,rfl⟩,F.leHi _,e⟩

variable (B : Blocks F)

lemma stdBody (n : ℕ) (p : F.P) (z : F.N) :
    F.mem p z (B.num n) ↔ Dense F p (fun r => ∃ m < n, F.eq r z (B.num m)) := by
  rw [F.member]
  constructor
  · intro h q hq
    obtain ⟨r,l,s,y,hy,_,e⟩ := h q hq
    rw [B.std] at hy
    obtain ⟨m,hm,k⟩ := hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact ⟨r,l,m,hm,e⟩
  · intro h q hq
    obtain ⟨r,l,m,hm,e⟩ := h q hq
    exact ⟨r,l,F.hi,B.num m,by rw [B.std];exact ⟨m,hm,rfl⟩,F.leHi _,e⟩

lemma zeroEmpty : IsEmptyAt F (B.num 0) := by
  intro p z h
  obtain ⟨_,_,_,k,_⟩ := (stdBody F B 0 p z).mp h p le_rfl
  exact Nat.not_lt_zero _ k

lemma stdSucc (n : ℕ) : Succ F (B.num n) (B.num (n+1)) := by
  intro p z
  rw [stdBody]
  constructor
  · intro h q hq
    obtain ⟨r,l,m,hm,e⟩ := h q hq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with lt|rfl
    · exact ⟨r,l,.inl ((stdBody F B _ _ _).mpr fun s hs =>
        ⟨s,le_rfl,m,lt,eq_below F hs e⟩)⟩
    · exact ⟨r,l,.inr e⟩
  · intro h q hq
    obtain ⟨r,l,hr⟩ := h q hq
    rcases hr with hr|hr
    · obtain ⟨s,t,m,hm,e⟩ := (stdBody F B _ _ _).mp hr r le_rfl
      exact ⟨s,le_trans t l,m,Nat.lt_succ_of_lt hm,e⟩
    · exact ⟨r,l,n,Nat.lt_succ_self _,hr⟩

lemma stdFix (n : ℕ) (g : F.G) : F.move g (B.num n) = B.num n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply F.inj
    ext ⟨p,z⟩
    constructor
    · intro h
      have t := F.equiv g⁻¹ _ _ _ h
      rw [← F.mulN, inv_mul_cancel, F.idN, B.std] at t
      obtain ⟨m,hm,u⟩ := t
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj u
      have ep := congrArg (F.act g) e₁
      have ey := congrArg (F.move g) e₂
      rw [undoP,F.topP] at ep
      rw [← F.mulN, mul_inv_cancel, F.idN, ih m hm] at ey
      rw [B.std]
      exact ⟨m,hm,Prod.ext ep ey⟩
    · intro h
      have m := F.equiv g _ _ _ h
      rw [B.std] at h
      obtain ⟨k,hk,u⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      rw [F.topP,ih k hk] at m
      exact m

include B in
lemma infiniteModel : InfinityAxiom F := by
  obtain ⟨w,hw⟩ := presentRows F B.num (fun g n => ⟨n,stdFix F B n g⟩)
  have mem (p : F.P) (n : ℕ) : F.mem p (B.num n) w :=
    (hw p _).mpr fun q _ => ⟨q,le_rfl,n,F.refl _ _⟩
  refine ⟨w,B.num 0,zeroEmpty F B,mem _ _,?_⟩
  intro p x hx q hq
  obtain ⟨r,l,n,e⟩ := (hw _ _).mp hx q hq
  refine ⟨r,l,_,mem r (n+1),?_⟩
  intro s hs z
  rw [stdSucc F B n s z]
  constructor
  · intro h t ht
    obtain ⟨u,hu,hh⟩ := h t ht
    have eu := eq_rev F (eq_below F (le_trans hu (le_trans ht hs)) e)
    exact ⟨u,hu,Or.imp (right_mem F eu) (fun k => eq_step F k eu) hh⟩
  · intro h t ht
    obtain ⟨u,hu,hh⟩ := h t ht
    have eu := eq_below F (le_trans hu (le_trans ht hs)) e
    exact ⟨u,hu,Or.imp (right_mem F eu) (fun k => eq_step F k eu) hh⟩

end OMA.S_mo_377140

namespace OMA.S_mo_377140

variable (F : Frame)

/-- Countably many possible ground values of any partial single-valued name. -/
lemma possible {J : Type} (R : F.P → J → Prop)
    (down : ∀ p q i, q ≤ p → R p i → R q i)
    (func : ∀ p i j, R p i → R p j → i = j) :
    {i | ∃ p, R p i}.Countable := by
  obtain ⟨t,ht,hc,cover⟩ := F.ccc {p | ∃ i, R p i}
  have _ : Countable t := hc
  have h : ∀ p : t, ∃ i, R p.val i := fun p => ht p.property
  choose f hf using h
  apply (Set.countable_range f).mono
  rintro i ⟨p,hp⟩
  obtain ⟨q,hq,r,k,l⟩ := cover p ⟨i,hp⟩
  exact ⟨⟨q,hq⟩,func r _ _ (down _ _ _ l (hf ⟨q,hq⟩)) (down _ _ _ k hp)⟩

lemma omitLarge {J : Type} [Uncountable J] (v : J → F.N)
    (distinct : ∀ p i j, F.eq p (v i) (v j) → i = j) : Omitted F v := by
  intro a p h
  have single (z : F.N) : {i | ∃ q, F.eq q (v i) z}.Countable :=
    possible F (fun q i => F.eq q (v i) z) (fun _ _ _ l e => eq_below F l e)
      (fun q i j e f => distinct q i j (eq_step F e (eq_rev F f)))
  apply (Set.not_countable_univ (α := J))
  apply ((nodes_cnt F a).biUnion (fun z _ => single z)).mono
  intro i _
  obtain ⟨r,_,u,hu,e⟩ := toNode F (h i)
  exact Set.mem_biUnion hu ⟨r,e⟩

lemma xObstruction : NoOrdinalInjection F := by
  rintro L D down inj ⟨d,rot⟩ full
  obtain ⟨i,hi⟩ := d.exists_notMem
  obtain ⟨p,l,hp⟩ := full i
  obtain ⟨g,hg,ne,r,t,u⟩ := F.fresh d p i hi
  exact ne (inj r _ _ l (down _ _ _ _ u (rot g hg _ _ _ hp)) (down _ _ _ _ t hp))

variable (B : Blocks F)

/-- Countable support plus just ONE additional row suffices to bound
the range on the whole block, even before evaluating the name. -/
lemma yBound : Bounded F B := by
  rintro D down single ⟨s,hc,rot⟩
  obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
    by_contra! h
    exact Set.not_countable_univ (α := B.I) (hc.mono fun i _ => h i)
  let out (u : B.I ⊕ ℕ) := {l | ∃ p, D p u l}
  have ctOut (u) : (out u).Countable :=
    possible F (fun p l => D p u l) (fun _ _ _ h e => down _ _ _ _ h e)
      (fun _ _ _ => single _ _ _ _)
  have ctLeft := (hc.insert j).biUnion (fun i _ => ctOut (.inl i))
  have ctRight := Set.countable_iUnion (fun n : ℕ => ctOut (.inr n))
  apply (ctLeft.union ctRight).mono
  rintro l ⟨p,i,h⟩
  rcases i with i|n
  · left
    by_cases hi : i ∈ s
    · exact Set.mem_biUnion (Set.mem_insert_of_mem j hi) ⟨p,h⟩
    · exact Set.mem_biUnion (Set.mem_insert j s) ⟨_,rot i hi j hj p l h⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨n,p,h⟩)

lemma checkOrdinal (i : B.I) (p : F.P) (z : F.N) :
    F.mem p z (B.o i) ↔ Dense F p (fun q => ∃ j < i, F.eq q z (B.o j)) := by
  rw [F.member]
  constructor
  · intro h q hq
    obtain ⟨r,l,s,y,hy,_,e⟩ := h q hq
    rw [B.ordinal] at hy
    obtain ⟨j,hj,k⟩ := hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact ⟨r,l,j,hj,e⟩
  · intro h q hq
    obtain ⟨r,l,j,hj,e⟩ := h q hq
    exact ⟨r,l,F.hi,B.o j,by rw [B.ordinal];exact ⟨j,hj,rfl⟩,F.leHi _,e⟩

theorem obstruction : Obstructions F B :=
  ⟨presentRows F B.x (fun g i => ⟨_, B.first g i⟩), xObstruction F,
   omitLarge F _ B.distinctO, omitLarge F _ B.distinctY,
   yBound F B, checkOrdinal F B, B.realY, B.realX⟩

include B in
theorem modelProof : Model F :=
  ⟨fun _ _ _ => (F.member _ _ _).mp, F.ext, ⟨_,zeroEmpty F B⟩, paired F,
    unionName F, infiniteModel F B, separated F, founded F, strong F⟩

end OMA.S_mo_377140

open OMA.S_mo_377140

theorem OMA.solution : type_of% @OMA.S_mo_377140.main := by
  intro D C
  exact ⟨modelProof D C, obstruction D C⟩
