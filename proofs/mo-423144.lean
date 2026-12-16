import OMAStatements.S_mo_423144
import Mathlib.Data.List.OfFn

namespace OMA.S_mo_423144

variable {s t u : Stem} {r x : Ray} {A : Type}

def init (x : Ray) (n : ℕ) : Stem := ⟨n,cut x n⟩
def path (s : Stem) : Ray := fun i => if h : i < s.len then s.bit ⟨i,h⟩ else false

theorem path_ext (s : Stem) : below (path s) s :=
  fun i => dif_pos i.isLt

theorem init_ext (x : Ray) (n : ℕ) : below x (init x n) := fun _ => rfl

theorem below.mono (ht : below x t) (h : s ≤ t) : below x s := h.2 _ ht

theorem below.le (hs : below x s) (ht : below x t) (h : s.len ≤ t.len) : s ≤ t :=
  ⟨h,fun _ hy i => (hy (i.castLE h)).trans
      ((ht (i.castLE h)).symm.trans (hs i))⟩

theorem below.eq (hs : below x s) (ht : below x t) (h : s.len = t.len) : s = t := by
  cases s with | mk m a =>
    cases t with | mk n b =>
      change m = n at h
      subst n
      exact congrArg (Stem.mk m) (funext fun i => (hs i).symm.trans (ht i))

theorem stem_countable : Countable Stem := by
  let f (s : Stem) := List.ofFn s.bit
  have hi : Function.Injective f := by
    intro s t h
    dsimp [f] at h
    have hl : s.len = t.len := by simpa using congrArg List.length h
    cases s with | mk m a =>
      cases t with | mk n b =>
        change m = n at hl
        subst n
        have he : a = b := List.ofFn_injective h
        exact congrArg (Stem.mk m) he
  exact hi.countable

def plus (x y : Ray) : Ray := fun i => x i ^^ y i

theorem back (x r : Ray) : plus (plus x r) r = x := by
  funext i
  simp [plus]

theorem below.twist (hx : below x s) (r : Ray) : below (plus x r) (flip r s) := by
  intro i
  change (x i ^^ r i) = (s.bit i ^^ r i)
  rw [hx i]

theorem flip_back (s : Stem) (r : Ray) : flip r (flip r s) = s := by
  have h := ((path_ext s).twist r).twist r
  rw [back] at h
  exact h.eq (path_ext s) rfl

theorem flip_le (h : s ≤ t) (r : Ray) : flip r s ≤ flip r t :=
  ((path_ext t).mono h |>.twist r).le ((path_ext t).twist r) h.1

theorem flip_same {x y : Ray} (h : ∀ i < s.len, x i = y i) : flip x s = flip y s := by
  unfold flip
  apply congrArg (Stem.mk s.len)
  exact funext fun i => congrArg (fun b => s.bit i ^^ b) (h i i.isLt)

def twist (r : Ray) (Y : Reading A) : Reading A where
  val s := Y.val (flip r s)
  stable h := Y.stable (flip_le h r)
  dense s i := by
    obtain ⟨t,a,ht,ha⟩ := Y.dense (flip r s) i
    refine ⟨flip r t,a,?_,?_⟩
    · simpa only [flip_back] using flip_le ht r
    · rw [flip_back,ha]

end OMA.S_mo_423144

namespace OMA.S_mo_423144

open Order

theorem ideal_ray (G : Ideal Stem) : ∃ x : Ray, ∀ s ∈ G, below x s := by
  classical
  let seen (i : ℕ) := ∃ t ∈ G, i < t.len
  let x (i : ℕ) := if h : seen i then path h.choose i else false
  refine ⟨x,?_⟩
  intro s hs i
  have hi : seen i := ⟨s,hs,i.isLt⟩
  unfold x
  rw [dif_pos hi]
  obtain ⟨u,_,ht,hu⟩ := G.directed hi.choose hi.choose_spec.1 s hs
  have e := ((path_ext u).mono ht) ⟨i,hi.choose_spec.2⟩
  exact (((path_ext hi.choose) ⟨i,hi.choose_spec.2⟩).trans e.symm).trans
    (((path_ext u).mono hu) i)

/-- Baire category on Cantor space, stated using cylinders and density. -/
theorem dense_piece {I : Type} [Countable I] (F : I → Ray → Prop)
    (h : ∀ x, ∃ i, F i x) :
    ∃ i s, ∀ t, s ≤ t → ∃ x, below x t ∧ F i x := by
  classical
  let := Encodable.ofCountable I
  by_contra hn
  have fail : ∀ i s, ∃ t, s ≤ t ∧ ∀ x, below x t → ¬ F i x := by
    intro i s
    by_contra hh
    apply hn
    refine ⟨i,s,?_⟩
    intro t ht
    by_contra he
    exact hh ⟨t,ht,fun x hx hf => he ⟨x,hx,hf⟩⟩
  let D : I → Cofinal Stem := fun i =>
    ⟨{t | ∀ x, below x t → ¬ F i x},by
      intro s
      obtain ⟨t,ht,hx⟩ := fail i s
      exact ⟨t,hx,ht⟩⟩
  let s := init (fun _ => false) 0
  obtain ⟨x,hx⟩ := ideal_ray (idealOfCofinals s D)
  obtain ⟨i,hi⟩ := h x
  obtain ⟨t,ht,hu⟩ := cofinal_meets_idealOfCofinals s D i
  exact (show ∀ y, below y t → ¬ F i y from ht) x (hx t hu) hi

theorem uniform_matches (A : Name → Prop) (hi : Invariant A)
    (hc : Covered A) (Y : Name) (hy : A Y) :
    ∃ (E : Name) (s u : Stem), ∀ r, below r u → Match s (twist r Y) E := by
  obtain ⟨E,hE⟩ := hc
  let F (i : Stem × ℕ) (r : Ray) := Match i.1 (twist r Y) (E i.2)
  have cover : ∀ r, ∃ i, F i r := by
    intro r
    obtain ⟨Z,hz,ha⟩ := hi Y hy r
    obtain ⟨s,n,hm⟩ := hE Z ha
    refine ⟨(s,n),?_⟩
    intro t ht i a b h1 h2
    exact hm t ht i a b ((hz t i).trans h1) h2
  let := stem_countable
  obtain ⟨⟨s,n⟩,u,h⟩ := dense_piece F cover
  refine ⟨E n,s,u,?_⟩
  intro r hr t ht i a b h1 h2
  let L := max u.len t.len
  obtain ⟨x,hx,hf⟩ := h (init r L) (hr.le (init_ext r L) (le_max_left _ _))
  have he : flip x t = flip r t :=
    flip_same fun j hj => hx ⟨j,lt_of_lt_of_le hj (le_max_right _ _)⟩
  apply hf t ht i a b _ h2
  change Y.val (flip x t) i = some a
  rw [he]
  exact h1

end OMA.S_mo_423144

namespace OMA.S_mo_423144

/-- All pairs of extensions of the two fixed stems can be aligned by
one of the allowed flips, after increasing the length if necessary. -/
theorem align (s u : Stem) :
    ∃ p v, s ≤ v ∧ ∀ q, p ≤ q → ∀ t, v ≤ t →
      ∃ r, below r u ∧ ∃ a, t ≤ a ∧ q ≤ flip r a := by
  let L := max s.len u.len
  let x := path s
  let r := path u
  let v := init x L
  let p := init (plus x r) L
  refine ⟨p,v,(path_ext s).le (init_ext _ _) (le_max_left _ _),?_⟩
  intro q hq t ht
  let d := plus (path t) (path q)
  have hd : below d u := by
    intro i
    let j : Fin L := ⟨i,lt_of_lt_of_le i.isLt (le_max_right _ _)⟩
    have h1 : path t i = x i := ((path_ext t).mono ht) j
    have h2 : path q i = plus x r i := ((path_ext q).mono hq) j
    change (path t i ^^ path q i) = u.bit i
    rw [h1,h2]
    change (x i ^^ (x i ^^ r i)) = u.bit i
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    exact path_ext u i
  let a := init (path t) (max t.len q.len)
  refine ⟨d,hd,a,(path_ext t).le (init_ext _ _) (le_max_left _ _),?_⟩
  have he : plus (path t) d = path q := by
    funext i
    change (path t i ^^ (path t i ^^ path q i)) = path q i
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have hk : below (path q) (flip d a) := he ▸ (init_ext _ _).twist d
  exact (path_ext q).le hk (le_max_right _ _)

theorem old_value (A : Name → Prop) (hi : Invariant A)
    (hc : Covered A) (Y : Name) (hy : A Y) : Old Y := by
  obtain ⟨E,s,u,h⟩ := uniform_matches A hi hc Y hy
  obtain ⟨p,v,hv,ha⟩ := align s u
  choose t y ht he using E.dense v
  refine ⟨p,y,?_⟩
  intro q hq i b hb
  obtain ⟨r,hr,a,ha',hk⟩ := ha q hq (t i) (ht i)
  exact (h r hr a (hv.trans ((ht i).trans ha')) i b (y i)
    (Y.stable hk hb) (E.stable ha' (he i))).symm

theorem no_selection (A : Name → Prop) (hi : Invariant A)
    (hn : ∀ Y, A Y → ¬Old Y) (hy : ∃ Y, A Y) : ¬Covered A := by
  obtain ⟨Y,h⟩ := hy
  intro hc
  exact hn Y h (old_value A hi hc Y h)

end OMA.S_mo_423144

namespace OMA.S_mo_423144

theorem invariant_tree (T : Tree) : Invariant (Forced T) := by
  intro Y hy r
  refine ⟨twist r Y,fun _ _ => rfl,?_⟩
  intro Z
  obtain ⟨W,hw⟩ := hy (twist r Z)
  refine ⟨twist r W,?_⟩
  intro s n a b d h1 h2 h3
  apply hw (flip r s) n a b d h1 _ h3
  intro i
  change Z.val (flip r (flip r s)) i = _
  rw [flip_back]
  exact h2 i

variable {A : Type}

def constant (x : ℕ → A) : Reading A where
  val _ i := some (x i)
  stable _ h := h
  dense s i := ⟨s,x i,le_rfl,rfl⟩

def Dcd (Y : Reading A) (s : Stem) (n : ℕ) :=
  ∀ i < n, ∃ a, Y.val s i = some a

theorem Dcd.mono {Y : Reading A} {s t : Stem} {n : ℕ}
    (h : Dcd Y s n) (he : s ≤ t) : Dcd Y t n := by
  intro i hi
  obtain ⟨a,ha⟩ := h i hi
  exact ⟨a,Y.stable he ha⟩

theorem read_more (Y : Reading A) (s : Stem) (n : ℕ) :
    ∃ t, s ≤ t ∧ Dcd Y t n := by
  induction n with
  | zero => exact ⟨s,le_rfl,by simp [Dcd]⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,a,hu,ha⟩ := Y.dense t n
    refine ⟨u,ht.trans hu,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact ⟨a,ha⟩
    · exact h.mono hu i hl

open Order

theorem simultaneous (Y : Name) (W : Reading ℕ) (s : Stem) :
    ∃ (w : ℕ → ℕ), ∀ n, ∃ t, s ≤ t ∧ Dcd Y t n ∧ Reads W t (cut w n) := by
  let D : ℕ → Cofinal Stem := fun n =>
    ⟨{t | Dcd Y t n ∧ Dcd W t n},by
      intro t
      obtain ⟨u,hu,hy⟩ := read_more Y t n
      obtain ⟨v,hv,hw⟩ := read_more W u n
      exact ⟨v,⟨hy.mono hv,hw⟩,hu.trans hv⟩⟩
  let G := idealOfCofinals s D
  have hs : s ∈ G := mem_idealOfCofinals s D
  have meet : ∀ n, ∃ t ∈ G, s ≤ t ∧ Dcd Y t n ∧ Dcd W t n := by
    intro n
    obtain ⟨u,h,hg⟩ := cofinal_meets_idealOfCofinals s D n
    obtain ⟨t,ht,he,hk⟩ := G.directed s hs u hg
    obtain ⟨hy,hw⟩ := (show Dcd Y u n ∧ Dcd W u n from h)
    exact ⟨t,ht,he,hy.mono hk,hw.mono hk⟩
  choose t ht he hy hw using meet
  choose w h using fun i => hw (i+1) i (Nat.lt_succ_self i)
  refine ⟨w,fun n => ⟨t n,he n,hy n,?_⟩⟩
  intro i
  obtain ⟨v,hv⟩ := hw n i i.isLt
  obtain ⟨a,_,ha,hb⟩ := G.directed _ (ht n) _ (ht (i+1))
  exact hv.trans ((W.stable ha hv).symm.trans (W.stable hb (h i)))

theorem old_body (T : Tree) (Y : Name) (h : Forced T Y) (ho : Old Y) :
    ∃ y, Body T y := by
  obtain ⟨s,y,hy⟩ := ho
  refine ⟨y,?_⟩
  intro z
  obtain ⟨W,hw⟩ := h (constant z)
  obtain ⟨w,hd⟩ := simultaneous Y W s
  refine ⟨w,?_⟩
  intro n
  obtain ⟨t,ht,h1,h2⟩ := hd n
  apply hw t n _ _ _ _ (fun _ => rfl) h2
  intro i
  obtain ⟨a,ha⟩ := h1 i i.isLt
  exact ha.trans (congrArg some (hy t ht i a ha).symm)

theorem no_projection (T : Tree) (hempty : ∀ y, ¬Body T y)
    (h : ∃ Y, Forced T Y) : ¬Covered (Forced T) := by
  apply no_selection _ (invariant_tree T) _ h
  intro Y hy ho
  obtain ⟨y,hb⟩ := old_body T Y hy ho
  exact hempty y hb

end OMA.S_mo_423144

open OMA.S_mo_423144

theorem OMA.solution : type_of% @OMA.S_mo_423144.main := by
  refine ⟨?_,old_value,no_selection,invariant_tree,no_projection⟩
  intro R
  constructor
  · rintro ⟨x,a,h⟩
    refine ⟨fun _ => false,⟨(x,a),?_⟩,?_⟩
    · intro b
      obtain ⟨d,hd⟩ := h b
      exact ⟨d,rfl,hd⟩
    · rintro y ⟨_,hy⟩
      obtain ⟨_,he,_⟩ := hy x
      exact he
  · rintro ⟨_,⟨⟨x,a⟩,h⟩,_⟩
    refine ⟨x,a,?_⟩
    intro b
    obtain ⟨d,_,hr⟩ := h b
    exact ⟨d,hr⟩
