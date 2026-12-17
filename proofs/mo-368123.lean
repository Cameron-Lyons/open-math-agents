import OMAStatements.S_mo_368123

namespace OMA.S_mo_368123


/-- Exchange an interval of columns with a fresh interval. -/
def slide (l m j : ℕ) : ℕ :=
  if l ≤ j ∧ j < m then j + m else if l + m ≤ j ∧ j < m + m then j - m else j

theorem slide_twice (l m j : ℕ) : slide l m (slide l m j) = j := by
  unfold slide
  by_cases h : l ≤ j ∧ j < m
  · rw [if_pos h,if_neg (fun k => Nat.not_lt.mpr (Nat.le_add_left _ _) k.2),
      if_pos ⟨Nat.add_le_add_right h.1 m,Nat.add_lt_add_right h.2 m⟩,Nat.add_sub_cancel]
  rw [if_neg h]
  by_cases k : l + m ≤ j ∧ j < m + m
  · have e := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) k.1)
    have lt : j - m < m := (Nat.add_lt_add_iff_right).mp (e.symm ▸ k.2 : j-m+m < m+m)
    have ge : l ≤ j - m := (Nat.add_le_add_iff_right).mp (e.symm ▸ k.1 : l+m ≤ j-m+m)
    rw [if_pos k,if_pos ⟨ge,lt⟩,e]
  rw [if_neg k,if_neg h,if_neg k]

def relocate (n m : ℕ) : Motion n where
  map i j := if i < m then slide (if i < n then n else 0) m j else j
  twice i j := by
    by_cases hi : i < m
    · rw [if_pos hi,if_pos hi,slide_twice]
    rw [if_neg hi,if_neg hi]
  fixes i j hi hj := by
    rw [if_pos hi]
    by_cases hm : i < m
    · rw [if_pos hm,slide,if_neg (fun k => Nat.not_le.mpr hj k.1),
        if_neg (fun k => Nat.not_le.mpr hj (Nat.le_trans (Nat.le_add_right _ _) k.1))]
    exact if_neg hm
  small := by
    refine ⟨m+m,?_⟩
    intro i j h
    by_cases hi : i < m
    · have hj := h.resolve_left (fun g => (Nat.not_le.mpr hi) (Nat.le_trans
        (Nat.le_add_right m m) g))
      rw [if_pos hi,slide,if_neg (fun k => Nat.not_lt.mpr
        (Nat.le_trans (Nat.le_add_right _ _) hj) k.2),if_neg (fun k => Nat.not_lt.mpr hj k.2)]
    exact if_neg hi

theorem move_fresh {n m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : ¬ (i < n ∧ j < n)) : m ≤ (relocate n m).map i j := by
  change m ≤ if i < m then slide (if i < n then n else 0) m j else j
  have low : (if i < n then n else 0) ≤ j := by
    split
    · next e => exact Nat.le_of_not_lt (fun f => h ⟨e,f⟩)
    exact Nat.zero_le _
  rw [if_pos hi,slide,if_pos ⟨low,hj⟩]
  exact Nat.le_add_left _ _

theorem exists_move {n : ℕ} (σ : Motion n) (p : Patch) : ∃ q, Moved σ p q := by
  obtain ⟨m,hm⟩ := p.bounded
  obtain ⟨l,hl⟩ := σ.small
  let q : Patch := {
    val := fun i j k b => p.val i (σ.map i j) k b
    unique := fun i j => p.unique i (σ.map i j)
    bounded := by
      refine ⟨l+m,?_⟩
      intro i j k b h
      obtain ⟨hi,hj,hk⟩ := hm i _ k b h
      refine ⟨Nat.lt_of_lt_of_le hi (Nat.le_add_left _ _),?_,
        Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _)⟩
      by_cases e : l ≤ j
      · rw [hl i j (.inr e)] at hj
        exact Nat.lt_of_lt_of_le hj (Nat.le_add_left _ _)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge e) (Nat.le_add_right _ _) }
  exact ⟨q,fun _ _ _ _ => Iff.rfl⟩

theorem projection : Projection := by
  intro n B C move consistent p q b c hp hq h
  obtain ⟨r,hr⟩ := p.bounded
  obtain ⟨s,hs⟩ := q.bounded
  let σ := relocate n (r+s)
  obtain ⟨p',hσ⟩ := exists_move σ p
  apply consistent _ q _ c (move σ _ _ _ hσ hp) hq
  intro i j k u v hu hv
  have hu' := (hσ i j k u).mp hu
  have hs' := hs i j k v hv
  have hr' := hr i _ k u hu'
  have low : i < n ∧ j < n := by
    have hi := Nat.lt_of_lt_of_le hs'.1 (Nat.le_add_left s r)
    have hj := Nat.lt_of_lt_of_le hs'.2.1 (Nat.le_add_left s r)
    have bad (e : ¬ (i < n ∧ j < n)) : False := by
      have lt : σ.map i j < r := hr'.2.1
      have ge : r+s ≤ σ.map i j := move_fresh hi hj e
      exact Nat.not_le.mpr lt (Nat.le_trans (Nat.le_add_right _ _) ge)
    by_cases h₁ : i < n
    · by_cases h₂ : j < n
      · exact ⟨h₁,h₂⟩
      exact (bad fun e => h₂ e.2).elim
    exact (bad fun e => h₁ e.1).elim
  rw [σ.fixes i j low.1 low.2] at hu'
  exact h i j k u v hu' hv low.1 low.2


end OMA.S_mo_368123

namespace OMA.S_mo_368123


theorem at_left (a b : ℕ) : interchange a b a = b := if_pos rfl

theorem at_right {a b : ℕ} (h : a ≠ b) : interchange a b b = a := by
  rw [interchange,if_neg (Ne.symm h),if_pos rfl]

theorem outside {i a b : ℕ} (h : i ≠ a) (e : i ≠ b) : interchange a b i = i := by
  rw [interchange,if_neg h,if_neg e]

/-- If both places were omitted, every further condition is fixed. -/
theorem fixed_pair {a b : ℕ} (h : a ≠ b) {p : Block} (ha : p.hole a) (hb : p.hole b) :
    Shift a b p p := by
  constructor
  · intro i
    by_cases hi : i = a
    · subst i
      rw [at_left]
      exact ⟨fun _ => hb,fun _ => ha⟩
    by_cases hj : i = b
    · subst i
      rw [at_right h]
      exact ⟨fun _ => ha,fun _ => hb⟩
    rw [outside hi hj]
  intro g i k c
  have no (j) (e : p.hole j) : ¬ p.val g j k c := fun v => p.visible _ _ _ _ v e
  by_cases hi : i = a
  · subst i
    rw [at_left]
    exact ⟨fun v => (no a ha v).elim,fun v => (no b hb v).elim⟩
  by_cases hj : i = b
  · subst i
    rw [at_right h]
    exact ⟨fun v => (no b hb v).elim,fun v => (no a ha v).elim⟩
  rw [outside hi hj]

/-- On a cone keeping 2 visible, transpose it with an unused place.
The two finite traces have a common extension. -/
theorem fresh_swap (p : Block) (holes : ∀ j, p.hole j ↔ j = 0 ∨ j = 1) :
    ∃ b q, 2 ≠ b ∧ Shift 2 b p q ∧ Compatible p q := by
  obtain ⟨m,hm⟩ := p.bounded
  let b := 3 + m
  have lt : 2 < b := Nat.le_add_right _ _
  have ne := Nat.ne_of_lt lt
  have empty (g k c) (v : p.val g b k c) : False :=
    Nat.not_lt.mpr (Nat.le_add_left _ _) (hm g b k c v).1
  have vis : ¬ p.hole 2 := by
    intro e
    rcases (holes 2).mp e with h|h <;> cases h
  have free : ¬ p.hole b := by
    intro e
    rcases (holes b).mp e with h|h
    · exact (Nat.ne_of_gt (Nat.lt_trans (show 0 < 2 by decide) lt)) h
    exact (Nat.ne_of_gt (Nat.lt_trans (show 1 < 2 by decide) lt)) h
  have same (i) : p.hole i ↔ p.hole (interchange 2 b i) := by
    by_cases e : i = 2
    · subst i
      rw [at_left]
      exact ⟨fun v => (vis v).elim,fun v => (free v).elim⟩
    by_cases d : i = b
    · subst i
      rw [at_right ne]
      exact ⟨fun v => (free v).elim,fun v => (vis v).elim⟩
    rw [outside e d]
  let q : Block := {
    hole := p.hole
    pair := p.pair
    val := fun g i k c => p.val g (interchange 2 b i) k c
    unique := fun g i => p.unique g (interchange 2 b i)
    visible := fun g i k c h e => p.visible g _ k c h ((same i).mp e)
    bounded := by
      refine ⟨b+1,?_⟩
      intro g i k c h
      have h' := hm g _ k c h
      have big : m ≤ b+1 := Nat.le_succ_of_le (Nat.le_add_left _ _)
      refine ⟨?_,Nat.lt_of_lt_of_le h'.2 big⟩
      by_cases e : i = 2
      · exact e.symm ▸ Nat.lt_succ_of_lt lt
      by_cases d : i = b
      · exact d.symm ▸ Nat.lt_succ_self b
      have hx : interchange 2 b i < m := h'.1
      rw [outside e d] at hx
      exact Nat.lt_of_lt_of_le hx big }
  refine ⟨b,q,ne,⟨same,fun _ _ _ _ => Iff.rfl⟩,fun _ => Iff.rfl,?_⟩
  intro g i k c d h v
  change p.val g (interchange 2 b i) k d at v
  by_cases e : i = 2
  · subst i
    rw [at_left] at v
    exact (empty g k d v).elim
  by_cases f : i = b
  · subst i
    exact (empty g k c h).elim
  rw [outside e f] at v
  exact p.unique _ _ _ _ _ h v


end OMA.S_mo_368123

namespace OMA.S_mo_368123


/-- Use two different lifts of the same transposition. The first
gives two distinct inputs to the purported injection. The second fixes
a condition separating their outputs. Both lifts give the same input
on the translated visible trace, hence already in the ground. -/
theorem obstruction (T D Z : Type) : ¬ Nonempty (Candidate T D Z) := by
  rintro ⟨C⟩
  obtain ⟨t,d,p,z,holes,hz⟩ := C.covers 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨b,q,ne,shift,compat⟩ := fresh_swap p holes
  obtain ⟨u,σ,hu,carry,_⟩ := C.lift t 2 b ne
  have hσ := carry d p q _ _ shift hz
  rw [at_left] at hσ
  have hz' := C.down _ _ _ _ _ _ hu hz
  have diff (v) (hv : C.stronger v u) : ¬ C.eq v z (σ z) := by
    intro e
    exact ne (C.single v d p q _ _ _ _ compat
      (C.down _ _ _ _ _ _ hv hz') (C.down _ _ _ _ _ _ hv hσ) e)
  obtain ⟨v,d',r,k,x,y,hv,ha,hb,hx,hy,hne⟩ :=
    C.separate u z (σ z) (C.domain _ _ _ _ _ hz') (C.domain _ _ _ _ _ hσ) diff 2 b ne
  obtain ⟨w,ρ,hw,send,sendBit⟩ := C.lift v 2 b ne
  have hρ := send d p q _ _ shift (C.down _ _ _ _ _ _ hv hz')
  rw [at_left] at hρ
  have hk := sendBit d' r r _ _ _ (fixed_pair ne ha hb) hx
  have eq := C.injective w d q b (ρ z) (σ z) hρ
    (C.down _ _ _ _ _ _ (C.trans u v w hw hv) hσ)
  exact hne (C.consistent _ _ _ _ _ _ _ _ hk (C.downBit _ _ _ _ _ _ _ hw hy) eq)


end OMA.S_mo_368123

namespace OMA.S_mo_368123

variable {A B : Type}

/-- Double negation elimination in ZF. -/
theorem notNot (em : EM) {p : Prop} (h : ¬ ¬ p) : p := (em p).resolve_right h

/-! Adapted from my proof for mo-440704 (PR #307882).
Cantor–Bernstein, using only the graph of a uniquely specified
function. A point is active if it is reached from outside the range of
the reverse embedding after finitely many double steps. -/

inductive Active (f : A → B) (g : B → A) : A → Prop where
  | start (a) (h : ¬∃ b, g b = a) : Active f g a
  | step (a) (h : Active f g a) : Active f g (g (f a))

theorem cantorBernstein (em : EM) (uc : UniqueValues)
    (h : Embeds A B) (k : Embeds B A) : Same A B := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  let R (a : A) (b : B) := (Active f g a ∧ f a = b) ∨ (¬Active f g a ∧ g b = a)
  have sv (a : A) : ∃! b, R a b := by
    rcases em (Active f g a) with yes|no
    · refine ⟨f a,.inl ⟨yes,rfl⟩,?_⟩
      rintro z (hz|hz)
      · exact hz.2.symm
      · exact (hz.1 yes).elim
    · obtain ⟨b,hb⟩ := notNot em (p := ∃ b, g b = a) (fun hn => no (.start a hn))
      refine ⟨b,.inr ⟨no,hb⟩,?_⟩
      rintro z (hz|hz)
      · exact (no hz.1).elim
      · exact hg (hz.2.trans hb.symm)
  obtain ⟨u,hu⟩ := uc A B R sv
  refine ⟨u, ?_, ?_⟩
  · intro a a' he
    have hh : R a' (u a) := he.symm ▸ hu a'
    rcases hu a with ⟨h₁,e₁⟩|⟨h₁,e₁⟩ <;> rcases hh with ⟨h₂,e₂⟩|⟨h₂,e₂⟩
    · exact hf (e₁.trans e₂.symm)
    · exact (h₂ ((congrArg g e₁).trans e₂ ▸ Active.step a h₁)).elim
    · exact (h₁ ((congrArg g e₂).trans e₁ ▸ Active.step a' h₂)).elim
    · exact e₁.symm.trans e₂
  · intro b
    have inImage (a : A) (ha : R a b) : ∃ t, u t = b := ⟨a,(sv a).unique (hu a) ha⟩
    rcases em (Active f g (g b)) with hact|hn
    · have lastStep : ∀ a, Active f g a → g b = a →
          ∃ v, Active f g v ∧ f v = b := by
        intro a ha e
        cases ha with
        | start _ hs => exact (hs ⟨b,e⟩).elim
        | step v hv => exact ⟨v,hv,hg e.symm⟩
      obtain ⟨a,ha,he⟩ := lastStep _ hact rfl
      exact inImage a (.inl ⟨ha,he⟩)
    · exact inImage _ (.inr ⟨hn,rfl⟩)


end OMA.S_mo_368123

namespace OMA.S_mo_368123


variable {U : Type}

def Asc (o : OrderData U) : List U → Prop
  | [] => True
  | a::s => (∀ b ∈ s, o.lt a b) ∧ Asc o s

theorem ascending_insert (o : OrderData U) (a : U) (s : List U) (hs : Asc o s) :
    ∃ t, Asc o t ∧ ∀ b, b ∈ t ↔ b = a ∨ b ∈ s := by
  induction s with
  | nil =>
    refine ⟨[a],⟨fun _ h => (List.not_mem_nil h).elim,trivial⟩,fun _ => List.mem_cons⟩
  | cons c s ih =>
    obtain ⟨low,rest⟩ := hs
    rcases o.tri a c with h|h|h
    · refine ⟨a::c::s,⟨?_,low,rest⟩,fun _ => List.mem_cons⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact h
      exact o.trans h (low b hb)
    · subst c
      refine ⟨a::s,⟨low,rest⟩,fun b => ⟨fun hb => .inr hb,?_⟩⟩
      rintro (rfl|hb)
      · exact List.mem_cons_self
      exact hb
    obtain ⟨t,ht,e⟩ := ih rest
    refine ⟨c::t,⟨?_,ht⟩,?_⟩
    · intro b hb
      rcases (e b).mp hb with rfl|hb
      · exact h
      exact low _ hb
    intro b
    rw [List.mem_cons,e,List.mem_cons]
    exact or_left_comm

theorem sort (o : OrderData U) (s : List U) :
    ∃ t, Asc o t ∧ ∀ a, a ∈ t ↔ a ∈ s := by
  induction s with
  | nil => exact ⟨[],trivial,fun _ => Iff.rfl⟩
  | cons a s ih =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨u,hu,d⟩ := ascending_insert o a t ht
    exact ⟨u,hu,fun b => by rw [d,List.mem_cons,e]⟩

theorem asc_equal {o : OrderData U} {s t : List U} (hs : Asc o s) (ht : Asc o t)
    (same : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t => exact (List.not_mem_nil ((same b).mpr List.mem_cons_self)).elim
  | cons a s ih =>
    cases t with
    | nil => exact (List.not_mem_nil ((same a).mp List.mem_cons_self)).elim
    | cons b t =>
      obtain ⟨ha,rest⟩ := hs
      obtain ⟨hb,more⟩ := ht
      have eq : a = b := by
        rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with h|h
        · exact h
        rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with k|k
        · exact k.symm
        exact (o.irrefl a (o.trans (ha _ k) (hb _ h))).elim
      subst b
      have r : s = t := by
        apply ih rest more
        intro c
        have e := same c
        rw [List.mem_cons,List.mem_cons] at e
        constructor
        · intro hc
          exact (e.mp (.inr hc)).resolve_left (fun h => o.irrefl _ (h ▸ ha _ hc))
        intro hc
        exact (e.mpr (.inr hc)).resolve_left (fun h => o.irrefl _ (h ▸ hb _ hc))
      rw [r]

theorem inter_list (em : EM) (s t : List U) :
    ∃ u : List U, ∀ a, a ∈ u ↔ a ∈ s ∧ a ∈ t := by
  induction s with
  | nil =>
    exact ⟨[],fun _ => ⟨fun h => (List.not_mem_nil h).elim,And.left⟩⟩
  | cons a s ih =>
    obtain ⟨u,e⟩ := ih
    rcases em (a ∈ t) with yes|no
    · refine ⟨a::u,?_⟩
      intro b
      rw [List.mem_cons,e,List.mem_cons]
      constructor
      · rintro (rfl|h)
        · exact ⟨.inl rfl,yes⟩
        exact ⟨.inr h.1,h.2⟩
      rintro ⟨h|h,k⟩
      · exact .inl h
      exact .inr ⟨h,k⟩
    refine ⟨u,?_⟩
    intro b
    rw [e,List.mem_cons]
    constructor
    · exact fun h => ⟨.inr h.1,h.2⟩
    rintro ⟨h|h,k⟩
    · exact (no (h ▸ k)).elim
    exact ⟨h,k⟩


end OMA.S_mo_368123

namespace OMA.S_mo_368123


namespace Side

variable {A I X : Type} {block : A → ℕ} (S : Side block I X)

abbrev Place := {a // S.live a}

def onPlaces : OrderData S.Place where
  lt a b := S.order.lt (S.label a) (S.label b)
  irrefl a := S.order.irrefl (S.label a)
  trans := S.order.trans
  tri a b := (S.order.tri (S.label a) (S.label b)).imp_right
    (fun h => h.imp_left (fun e => S.distinct e))

def Needs (x : X) (a : S.Place) : Prop :=
  ∀ t i, S.read t i = x → a ∈ t

/-- Remove dispensable places, allowing any number of repetitions
and any order in a representation. -/
theorem trim (em : EM) (x : X) (todo s : List S.Place) (i : I) (h : S.read s i = x)
    (hs : ∀ a ∈ s, a ∈ todo ∨ S.Needs x a) :
    ∃ t j, S.read t j = x ∧ ∀ a ∈ t, S.Needs x a := by
  induction todo generalizing s i with
  | nil =>
    exact ⟨s,i,h,fun a ha => (hs a ha).resolve_left List.not_mem_nil⟩
  | cons a todo ih =>
    rcases em (S.Needs x a) with yes|no
    · apply ih s i h
      intro b hb
      rcases hs b hb with k|k
      · rcases List.mem_cons.mp k with e|e
        · exact .inr (e.symm ▸ yes)
        exact .inl e
      exact .inr k
    have absent : ∃ t j, S.read t j = x ∧ a ∉ t := by
      apply notNot em
      intro hn
      exact no fun t j hj => notNot em (fun e => hn ⟨t,j,hj,e⟩)
    obtain ⟨t,j,ht,miss⟩ := absent
    obtain ⟨u,hu⟩ := inter_list em s t
    obtain ⟨k,he⟩ := S.meet s t i j (h.trans ht.symm) u
      (fun b bs bt => (hu b).mpr ⟨bs,bt⟩)
    apply ih u k (he.trans h)
    intro b hb
    obtain ⟨bs,bt⟩ := (hu b).mp hb
    rcases hs b bs with h'|h'
    · exact .inl ((List.mem_cons.mp h').resolve_left (fun e => miss (e ▸ bt)))
    exact .inr h'

theorem supports (em : EM) (uc : UniqueValues) :
    ∃ L : X → List S.Place, ∀ x, ∃ i, S.read (L x) i = x := by
  let P (x : X) (s : List S.Place) :=
    Asc S.onPlaces s ∧ (∀ a, a ∈ s ↔ S.Needs x a) ∧ ∃ i, S.read s i = x
  have one (x : X) : ∃! s, P x s := by
    obtain ⟨s,i,e⟩ := S.cover x
    obtain ⟨t,j,h,ht⟩ := S.trim em x s s i e (fun _ k => .inl k)
    obtain ⟨u,hu,eu⟩ := sort S.onPlaces t
    have mem (a) : a ∈ u ↔ S.Needs x a :=
      (eu a).trans ⟨ht a,fun f => f t j h⟩
    obtain ⟨k,hk⟩ := S.meet t t j j rfl u (fun a ha _ => (eu a).mpr ha)
    refine ⟨u,⟨hu,mem,k,hk.trans h⟩,?_⟩
    rintro v ⟨hv,mv,_⟩
    exact asc_equal hv hu (fun a => (mv a).trans (mem a).symm)
  obtain ⟨L,h⟩ := uc _ _ P one
  exact ⟨L,fun x => (h x).2.2⟩

theorem encode (em : EM) (uc : UniqueValues) (c : Codes I) :
    Embeds X (List S.Place × I) := by
  obtain ⟨L,h⟩ := S.supports em uc
  let P (x : X) (i : I) := S.read (L x) i = x ∧ ∀ j, S.read (L x) j = x → ¬ c.lt j i
  have one (x) : ∃! i, P x i := by
    obtain ⟨i,hi,mi⟩ := c.least _ (h x)
    refine ⟨i,⟨hi,mi⟩,?_⟩
    rintro j ⟨hj,mj⟩
    rcases c.tri j i with lt|eq|gt
    · exact (mi _ hj lt).elim
    · exact eq
    exact (mj _ hi gt).elim
  obtain ⟨f,hf⟩ := uc _ _ P one
  refine ⟨fun x => (L x,f x),?_⟩
  intro x y he
  exact (hf x).1.symm.trans ((congrArg (fun t => S.read t.1 t.2) he).trans (hf y).1)

end Side


end OMA.S_mo_368123

namespace OMA.S_mo_368123


namespace Side

variable {A I X Y : Type} {block : A → ℕ} (S : Side block I X) (T : Side block I Y)

/-- An exceptional place is coded by its block and whether another
exceptional place in that block comes earlier in the left label order. -/
def Earlier (a : S.Place) : Prop :=
  ∃ b : S.Place, ¬ T.live b.val ∧ block b.val = block a.val ∧ S.onPlaces.lt b a

theorem first_of_two {a b : S.Place} (ha : ¬ T.live a.val) (hb : ¬ T.live b.val)
    (e : block a.val = block b.val) (lt : S.onPlaces.lt a b) :
    ¬ S.Earlier T a ∧ S.Earlier T b := by
  refine ⟨?_,a,ha,e,lt⟩
  rintro ⟨c,hc,h,low⟩
  rcases T.two _ _ _ hc ha hb h e with ca|cb|ab
  · exact S.onPlaces.irrefl a (Subtype.ext ca ▸ low)
  · have bad := S.onPlaces.trans low lt
    exact S.onPlaces.irrefl b (Subtype.ext cb ▸ bad)
  exact S.onPlaces.irrefl b (Subtype.ext ab ▸ lt)

include S T

theorem toOther (em : EM) (uc : UniqueValues) (c : Codes I) : Embeds S.Place Y := by
  obtain ⟨tag,inj⟩ := c.tags
  obtain ⟨pack,pack_inj⟩ := T.pack
  let R (a : S.Place) (p : List Y × I) :=
    (∃ h : T.live a.val, p = ([T.label ⟨a.val,h⟩],tag (0,false))) ∨
    (¬ T.live a.val ∧ ∃ b : Bool, (b = true ↔ S.Earlier T a) ∧
      p = ([],tag (block a.val,b)))
  have one (a : S.Place) : ∃! p, R a p := by
    rcases em (T.live a.val) with yes|no
    · refine ⟨_,.inl ⟨yes,rfl⟩,?_⟩
      rintro _ (⟨_,rfl⟩|⟨h,_⟩)
      · rfl
      exact (h yes).elim
    have marker : ∃ b : Bool, b = true ↔ S.Earlier T a := by
      rcases em (S.Earlier T a) with h|h
      · exact ⟨true,fun _ => h,fun _ => rfl⟩
      exact ⟨false,(fun e => by cases e),fun e => (h e).elim⟩
    obtain ⟨b,hb⟩ := marker
    refine ⟨_,.inr ⟨no,b,hb,rfl⟩,?_⟩
    rintro _ (⟨h,_⟩|⟨_,d,hd,rfl⟩)
    · exact (no h).elim
    have eq : d = b := by
      cases b <;> cases d
      · rfl
      · cases hb.mpr (hd.mp rfl)
      · cases hd.mpr (hb.mp rfl)
      · rfl
    rw [eq]
  obtain ⟨f,hf⟩ := uc _ _ R one
  refine ⟨fun a => pack (f a),?_⟩
  intro a b he
  have h := pack_inj he
  have same : R b (f a) := h.symm ▸ hf b
  rcases hf a with ⟨ha,ea⟩|⟨ha,i,hi,ea⟩ <;>
    rcases same with ⟨hb,eb⟩|⟨hb,j,hj,eb⟩ <;>
    have sep := ea.symm.trans eb
  · have lab := (List.cons.inj (Prod.mk.inj sep).1).1
    exact Subtype.ext (congrArg (fun t : T.Place => t.val) (T.distinct lab))
  · cases (Prod.mk.inj sep).1
  · cases (Prod.mk.inj sep).1
  obtain ⟨e,rfl⟩ := Prod.mk.inj (inj (Prod.mk.inj sep).2)
  rcases S.onPlaces.tri a b with lt|eq|gt
  · obtain ⟨no,yes⟩ := S.first_of_two T ha hb e lt
    exact (no (hi.mp (hj.mpr yes))).elim
  · exact eq
  obtain ⟨no,yes⟩ := S.first_of_two T hb ha e.symm gt
  exact (no (hj.mp (hi.mpr yes))).elim

theorem across (em : EM) (uc : UniqueValues) (c : Codes I) : Embeds X Y := by
  obtain ⟨f,hf⟩ := S.encode em uc c
  obtain ⟨g,hg⟩ := S.toOther T em uc c
  obtain ⟨pack,hu⟩ := T.pack
  have gm : Function.Injective (List.map g) := by
    intro s t
    induction s generalizing t with
    | nil => cases t <;> intro h <;> cases h; rfl
    | cons a s ih =>
      cases t with
      | nil => intro h; cases h
      | cons b t =>
        intro h
        obtain ⟨e,r⟩ := List.cons.inj h
        rw [hg e,ih r]
  refine ⟨fun x => pack ((f x).1.map g,(f x).2),?_⟩
  intro x y h
  obtain ⟨e,d⟩ := Prod.mk.inj (hu h)
  exact hf (Prod.ext (gm e) d)

theorem compare (em : EM) (uc : UniqueValues) (c : Codes I) : Same X Y :=
  cantorBernstein em uc (S.across T em uc c) (T.across S em uc c)

end Side


end OMA.S_mo_368123

open OMA.S_mo_368123

theorem OMA.solution : type_of% @OMA.S_mo_368123.main := by
  refine ⟨projection,obstruction,?_⟩
  intro em uc A I X Y block codes S T
  exact S.compare T em uc codes
