import OMAStatements.S_mo_444270

namespace OMA.S_mo_444270

variable {A B : Type} {P : Order A}


theorem obstruction_not_proper [Nonempty A] (bad : Obstruction P) : ¬ Proper P := by
  obtain ⟨D, dense, fail⟩ := bad
  rintro ⟨F, G, hc, hg, good⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  let next := fun X : Set A => X ∪ (⋃ p ∈ X, ⋃ q ∈ X, F p q) ∪
    (⋃ n, ⋃ p ∈ X, G (D n) p)
  let S : ℕ → Set A := Nat.rec {a} fun _ X => next X
  have succ : ∀ n, S (n+1) = next (S n) := fun _ => rfl
  have mono : Monotone S := monotone_nat_of_le_succ fun n _ h => Or.inl (Or.inl h)
  have small : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton _
    | succ n ih =>
      exact (ih.union (ih.biUnion fun p _ => ih.biUnion fun q _ => hc p q)).union
        (Set.countable_iUnion fun j => ih.biUnion fun p _ => hg (D j) p)
  let X := ⋃ n, S n
  have count : X.Countable := Set.countable_iUnion small
  have f : ∀ p ∈ X, ∀ q ∈ X, F p q ⊆ X := by
    intro p hp q hq r hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩
    rw [succ]
    exact Or.inl (Or.inr (Set.mem_biUnion (mono (le_max_left i j) hi)
      (Set.mem_biUnion (mono (le_max_right i j) hj) hr)))
  have g : ∀ n, ∀ p ∈ X, G (D n) p ⊆ X := by
    intro n p hp r hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨i+1, Or.inr (Set.mem_iUnion.mpr
      ⟨n, Set.mem_biUnion hi hr⟩)⟩
  obtain ⟨q, _, ok⟩ := good X D count f dense g a (Set.mem_iUnion.mpr ⟨0, rfl⟩)
  exact fail X count q ok

theorem predense (ccc : CCC P) (D : Set A) :
    ∃ X : Set A, X.Countable ∧ X ⊆ D ∧
      (Dense P D → ∀ p, ∃ x ∈ X, Comp P p x) := by
  let S := {s : Set A | s ⊆ D ∧ ∀ p ∈ s, ∀ q ∈ s, Comp P p q → p = q}
  have union : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ t ∈ S, ∀ s ∈ c, s ⊆ t := by
    intro c hc line
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro p hp
      obtain ⟨s, hs, ps⟩ := Set.mem_sUnion.mp hp
      exact (hc hs).1 ps
    · intro p hp q hq cmp
      obtain ⟨s, hs, ps⟩ := Set.mem_sUnion.mp hp
      obtain ⟨t, ht, qt⟩ := Set.mem_sUnion.mp hq
      rcases line.total hs ht with l|l
      · exact (hc ht).2 _ (l ps) _ qt cmp
      · exact (hc hs).2 _ ps _ (l qt) cmp
  obtain ⟨s, hs, mx⟩ := zorn_subset S union
  refine ⟨s, ccc _ hs.2, hs.1, ?_⟩
  intro dense p
  obtain ⟨q, qd, qp⟩ := dense p
  by_contra fail
  have apart : ∀ x ∈ s, ¬ Comp P q x := by
    rintro x hx ⟨r, rq, rx⟩
    exact fail ⟨x, hx, r, P.trans rq qp, rx⟩
  have mem : insert q s ∈ S := by
    refine ⟨Set.insert_subset qd hs.1, ?_⟩
    rintro x (rfl|hx) y (rfl|hy) co
    · rfl
    · exact False.elim (apart _ hy co)
    · obtain ⟨r, a, b⟩ := co
      exact False.elim (apart _ hx ⟨r, b, a⟩)
    · exact hs.2 _ hx _ hy co
  exact apart q (mx mem (Set.subset_insert _ _) (Set.mem_insert _ _)) ⟨q, P.refl _, P.refl _⟩

theorem proper_of_ccc (ccc : CCC P) : Proper P := by
  choose X hX sub hit using predense ccc
  refine ⟨fun _ _ => ∅, fun D _ => X D, fun _ _ => Set.countable_empty, fun D _ => hX D, ?_⟩
  intro Y D _ _ dense cap p hp
  refine ⟨p, P.refl _, ?_⟩
  intro n q _
  obtain ⟨x, hx, cmp⟩ := hit _ (dense n) q
  exact ⟨x, sub _ hx, cap n p hp hx, cmp⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {A B I : Type}


def Thin (s : Set I) (f : I → A) : Prop :=
  (∃ v, ∀ i ∈ s, f i = v) ∨ ∀ v, {i ∈ s | f i = v}.Countable

theorem thin_down {s t : Set I} {f : I → A} (h : Thin s f) (sub : t ⊆ s) :
    Thin t f := by
  rcases h with ⟨v,e⟩ | small
  · exact Or.inl ⟨v, fun i hi => e i (sub hi)⟩
  · right
    intro v
    apply (small v).mono
    exact fun _ h' => And.intro (sub h'.1) h'.2

theorem thin_family (s : Set I) (h : ¬s.Countable)
    (f : B → I → A) (L : Set B) (fin : L.Finite) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∀ j ∈ L, Thin t (f j) := by
  induction L, fin using Set.Finite.induction_on with
  | empty => exact ⟨s, Set.Subset.rfl, h, fun _ x => False.elim x⟩
  | @insert a L _ _ ih =>
    obtain ⟨t, sub, big, ok⟩ := ih
    by_cases test : ∀ v, {i ∈ t | f a i = v}.Countable
    · refine ⟨t, sub, big, ?_⟩
      rintro j (rfl|hj)
      · exact Or.inr test
      · exact ok _ hj
    · obtain ⟨v, hv⟩ := not_forall.mp test
      have st : {i ∈ t | f a i = v} ⊆ t := fun _ hx => hx.1
      refine ⟨_, st.trans sub, hv, ?_⟩
      rintro j (rfl|hj)
      · exact Or.inl ⟨v, fun _ hi => hi.2⟩
      · exact thin_down (ok _ hj) st

theorem uniform (s : Set I) (big : ¬s.Countable) :
    ∃ U : Ultrafilter I, ∀ p : I → Prop,
      {i ∈ s | ¬ p i}.Countable → ∀ᶠ i in (U : Filter I), p i := by
  let D : Filter I := {
    sets := {t | (s \ t).Countable}
    univ_sets := by
      change (s \ Set.univ).Countable
      rw [Set.sdiff_univ]
      exact Set.countable_empty
    sets_of_superset := fun h st => Set.Countable.mono (Set.sdiff_subset_sdiff_right st) h
    inter_sets := by
      intro a b ha hb
      apply ((show (s \ a).Countable from ha).union hb).mono
      intro i hi
      by_cases ia : i ∈ a
      · exact Or.inr ⟨hi.1, fun ib => hi.2 ⟨ia, ib⟩⟩
      · exact Or.inl ⟨hi.1, ia⟩ }
  have : D.NeBot := by
    constructor
    intro bot
    have h : (s \ ∅).Countable := show ∅ ∈ D by rw [bot]; trivial
    rw [Set.sdiff_empty] at h
    exact big h
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le D
  exact ⟨U, fun _ h => hU h⟩

theorem thinning (f : B → I → A) [Finite B] (big : ¬ (Set.univ : Set I).Countable) :
    ∃ U : Ultrafilter I,
      (∀ i, ∀ᶠ j in (U : Filter I), i ≠ j) ∧
      ∀ k, (∃ v, ∀ᶠ i in (U : Filter I), f k i = v) ∨
        ∀ C : Set A, C.Countable → ∀ᶠ i in (U : Filter I), f k i ∉ C := by
  obtain ⟨s, _, hs, thin⟩ := thin_family _ big f Set.univ Set.finite_univ
  obtain ⟨U, u⟩ := uniform _ hs
  refine ⟨U, fun i => u _ ?_, ?_⟩
  · exact (Set.countable_singleton i).mono fun _ h => (not_not.mp h.2).symm
  intro k
  rcases thin k trivial with ⟨v, eq⟩|small
  · refine Or.inl ⟨v, u _ ?_⟩
    exact Set.countable_empty.mono fun _ h => False.elim (h.2 (eq _ h.1))
  · refine Or.inr fun C hc => u _ ?_
    apply (hc.biUnion fun v _ => small v).mono
    intro i h
    exact Set.mem_iUnion₂.mpr ⟨f k i, not_not.mp h.2, h.1, rfl⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {B I : Type} {Q : Order B}


structure Branchless (Q : Order B) : Prop where
  line : ∀ r p q, Q.le r p → Q.le r q → Q.le p q ∨ Q.le q p
  short : ∀ S : Set B, (∀ p ∈ S, ∀ q ∈ S, Q.le p q ∨ Q.le q p) → S.Countable

def Fair (Q : Order B) (x y : B × ℕ) :=
  Q.le x.1 y.1 → (x.1 = y.1 ↔ x.2 = y.2)

structure Paint (Q : Order B) where
  marks : Set (B × ℕ)
  fin : marks.Finite
  fair : ∀ x ∈ marks, ∀ y ∈ marks, Fair Q x y

def spec (Q : Order B) : Order (Paint Q) where
  le p q := q.marks ⊆ p.marks
  refl _ := Set.Subset.rfl
  trans f g := g.trans f
  antisymm := by
    rintro ⟨p, a, b⟩ ⟨q, c, d⟩ qp pq
    have eq : p = q := Set.Subset.antisymm pq qp
    subst q
    rfl

theorem paint_join {p q : Paint Q}
    (left : ∀ x ∈ p.marks, ∀ y ∈ q.marks, Fair Q x y)
    (right : ∀ y ∈ q.marks, ∀ x ∈ p.marks, Fair Q y x) : Comp (spec Q) p q := by
  have h : ∀ x ∈ p.marks ∪ q.marks, ∀ y ∈ p.marks ∪ q.marks, Fair Q x y := by
    rintro x (hp|hq) y (hp'|hq')
    · exact p.fair x hp y hp'
    · exact left x hp y hq'
    · exact right x hq y hp'
    · exact q.fair x hq y hq'
  exact ⟨⟨_, p.fin.union q.fin, h⟩, fun _ => Or.inl, fun _ => Or.inr⟩

theorem enum_paint (p : Paint Q) :
    ∃ (n : ℕ) (f : Fin n → B × ℕ), p.marks = Set.range f := by
  let _ := p.fin.fintype
  let e := Fintype.equivFin p.marks
  refine ⟨_, fun i => (e.symm i).val, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property

def Escapes (U : Ultrafilter I) (x : I → B × ℕ) :=
  ∀ C : Set (B × ℕ), C.Countable → ∀ᶠ i in (U : Filter I), x i ∉ C

theorem no_future (t : Branchless Q) (U : Ultrafilter I)
    (x y : I → B × ℕ) (hx : Escapes U x) :
    ∀ᶠ i in (U : Filter I), ∀ᶠ j in (U : Filter I), ¬ Q.le (y j).1 (x i).1 := by
  let C := {a | ∀ᶠ j in (U : Filter I), Q.le (y j).1 a}
  have small : C.Countable := by
    apply t.short
    intro a ha b hb
    obtain ⟨j, ja, jb⟩ := (Filter.Eventually.and ha hb).exists
    exact t.line (y j).1 a b ja jb
  apply (hx _ (small.prod Set.countable_univ)).mono
  intro i hi
  apply Ultrafilter.compl_mem_iff_notMem.mpr
  exact fun e => hi ⟨e, trivial⟩

theorem no_past (t : Branchless Q) (U : Ultrafilter I)
    (x y : I → B × ℕ) (hy : Escapes U y) :
    ∀ᶠ i in (U : Filter I), ∀ᶠ j in (U : Filter I), ¬ Q.le (x i).1 (y j).1 := by
  apply Eventually.of_forall
  intro i
  have small := t.short {a | Q.le (x i).1 a}
    (fun a ha b hb => t.line (x i).1 a b ha hb)
  exact (hy _ (small.prod Set.countable_univ)).mono fun j hj e => hj ⟨e, trivial⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {B I : Type} {Q : Order B}


def BothWays (Q : Order B) (x y : B × ℕ) := Fair Q x y ∧ Fair Q y x

theorem pairwise_mark (t : Branchless Q) (U : Ultrafilter I) (p : I → Paint Q)
    (x y : I → B × ℕ) (px : ∀ i, x i ∈ (p i).marks) (py : ∀ i, y i ∈ (p i).marks)
    (hx : (∃ v, ∀ᶠ i in (U : Filter I), x i = v) ∨ Escapes U x)
    (hy : (∃ v, ∀ᶠ i in (U : Filter I), y i = v) ∨ Escapes U y) :
    ∀ᶠ i in (U : Filter I), ∀ᶠ j in (U : Filter I), BothWays Q (x i) (y j) := by
  have self (i : I) : BothWays Q (x i) (y i) :=
    ⟨(p i).fair _ (px i) _ (py i), (p i).fair _ (py i) _ (px i)⟩
  rcases hx with ⟨v,hv⟩|esc
  · exact hv.mono fun i hi => hv.mono fun j hj => by rw [hi, ← hj]; exact self j
  rcases hy with ⟨v,hv⟩|esc'
  · exact hv.mono fun i hi => hv.mono fun j hj => by rw [hj, ← hi]; exact self i
  apply ((no_past t U x y esc').and (no_future t U x y esc)).mono
  exact fun _ h => (h.1.and h.2).mono fun _ r =>
    ⟨fun l => False.elim (r.1 l), fun l => False.elim (r.2 l)⟩

theorem double_all {J : Type} [Finite J] (U : Ultrafilter I) (r : I → I → J → Prop)
    (h : ∀ k, ∀ᶠ i in (U : Filter I), ∀ᶠ j in (U : Filter I), r i j k) :
    ∀ᶠ i in (U : Filter I), ∀ᶠ j in (U : Filter I), ∀ k, r i j k := by
  have first : ∀ᶠ i in (U : Filter I), ∀ k, ∀ᶠ j in (U : Filter I), r i j k :=
    eventually_all.mpr h
  exact first.mono fun _ hi => eventually_all.mpr hi

theorem compatible_pair (t : Branchless Q) {n : ℕ} (p : I → Paint Q)
    (f : I → Fin n → B × ℕ) (hf : ∀ i, (p i).marks = Set.range (f i))
    (big : ¬ (Set.univ : Set I).Countable) :
    ∃ i j, i ≠ j ∧ Comp (spec Q) (p i) (p j) := by
  obtain ⟨U, diff, thin⟩ := thinning (fun k i => f i k) big
  have hf' (k : Fin n) (i : I) : f i k ∈ (p i).marks := by
    rw [hf]
    exact ⟨k,rfl⟩
  have ev := double_all U (fun i j (k : Fin n × Fin n) =>
    BothWays Q (f i k.1) (f j k.2))
    (fun k => pairwise_mark t U p _ _ (hf' k.1) (hf' k.2) (thin k.1) (thin k.2))
  obtain ⟨i, hi⟩ := ev.exists
  obtain ⟨j, hj, ij⟩ := (hi.and (diff i)).exists
  refine ⟨i, j, ij, paint_join ?_ ?_⟩
  · rw [hf, hf]
    rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩
    exact (hj (k,l)).1
  · rw [hf, hf]
    rintro _ ⟨l,rfl⟩ _ ⟨k,rfl⟩
    exact (hj (k,l)).2

theorem spec_ccc (t : Branchless Q) : CCC (spec Q) := by
  intro S anti
  let W := fun (n : ℕ) => {p ∈ S | ∃ f : Fin n → B × ℕ, p.marks = Set.range f}
  have small (n : ℕ) : (W n).Countable := by
    by_contra big
    have h : ¬ (Set.univ : Set (W n)).Countable := by
      rw [Set.countable_univ_iff, Set.countable_coe_iff]
      exact big
    choose f hf using fun i : W n => i.property.2
    obtain ⟨i,j,ij,cmp⟩ := compatible_pair t (fun i : W n => i.val) f hf h
    exact ij (Subtype.ext (anti _ i.property.1 _ j.property.1 cmp))
  apply (Set.countable_iUnion small).mono
  intro p hp
  obtain ⟨n, e⟩ := enum_paint p
  exact Set.mem_iUnion.mpr ⟨n, hp, e⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {B I : Type} {Q : Order B}


def no_paint (Q : Order B) : Paint Q :=
  ⟨∅, Set.finite_empty, fun _ h => False.elim h⟩

theorem fresh (p : Paint Q) (x : B) (hx : x ∉ Prod.fst '' p.marks) :
    ∃ q : Paint Q, (spec Q).le q p ∧ ∃ n, (x,n) ∈ q.marks := by
  obtain ⟨n, hn⟩ := (p.fin.image Prod.snd).exists_notMem
  have fair : ∀ a ∈ insert (x,n) p.marks, ∀ b ∈ insert (x,n) p.marks, Fair Q a b := by
    rintro a (rfl|ha) b (rfl|hb)
    · exact fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
    · exact fun _ => ⟨fun e => False.elim (hx ⟨_,hb,e.symm⟩),
        fun e => False.elim (hn ⟨_,hb,e.symm⟩)⟩
    · exact fun _ => ⟨fun e => False.elim (hx ⟨_,ha,e⟩),
        fun e => False.elim (hn ⟨_,ha,e⟩)⟩
    · exact p.fair _ ha _ hb
  exact ⟨⟨_, p.fin.insert (x,n), fair⟩, Set.subset_insert _ _, n, Set.mem_insert _ _⟩

def Hit (Q : Order B) (n : ℕ) (p : Paint Q × B) :=
  ∃ x, (x,n) ∈ p.1.marks ∧ Q.le p.2 x

def test (Q : Order B) (n : ℕ) :=
  {p | Hit Q n p ∨ ∀ r, (prod (spec Q) Q).le r p → ¬ Hit Q n r}

theorem test_dense (Q : Order B) (n : ℕ) : Dense (prod (spec Q) Q) (test Q n) := by
  intro p
  by_cases h : ∃ r, (prod (spec Q) Q).le r p ∧ Hit Q n r
  · obtain ⟨r, e, y⟩ := h
    exact ⟨r, Or.inl y, e⟩
  · exact ⟨p, Or.inr fun r e y => h ⟨r,e,y⟩, (prod _ _).refl _⟩

/-- At each color a predense set must account for every node
which can be put on the generic branch with that color. -/
theorem product_bad (t : Branchless Q)
    (tall : ∀ b : B, ∀ C : Set B, C.Countable → ∃ x, Q.le x b ∧ x ∉ C) :
    Obstruction (prod (spec Q) Q) := by
  refine ⟨test Q, test_dense Q, ?_⟩
  intro X small p master
  let V := fun r : Paint Q × B => Prod.fst '' r.1.marks
  let C := V p ∪ (⋃ r ∈ X, V r)
  have count : C.Countable := (p.1.fin.countable.image _).union
    (small.biUnion fun r _ => r.1.fin.countable.image _)
  obtain ⟨x, old, ne⟩ := tall p.2 C count
  obtain ⟨q, qp, n, mark⟩ := fresh p.1 x (fun h => ne (Or.inl h))
  obtain ⟨s, hs, sx, w, wq, ws⟩ := master n (q,x) ⟨qp, old⟩
  rcases hs with ⟨y, my, sy⟩|block
  · have mx : (x,n) ∈ w.1.marks := wq.1 mark
    have my' : (y,n) ∈ w.1.marks := ws.1 my
    have eq : x = y := by
      rcases t.line w.2 x y wq.2 (Q.trans ws.2 sy) with xy|yx
      · exact (w.1.fair _ mx _ my' xy).mpr rfl
      · exact ((w.1.fair _ my' _ mx yx).mpr rfl).symm
    exact ne (Or.inr (Set.mem_biUnion sx (show x ∈ V s from ⟨_, my, eq.symm⟩)))
  · exact block w ws ⟨x, wq.1 mark, wq.2⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]


theorem next (o : OmegaOne K) (a : K) : ∃ b, a < b := by
  obtain ⟨b, h⟩ := o.bound {a} (Set.countable_singleton _)
  exact ⟨b,h a rfl⟩

structure Ladders (K : Type) [LinearOrder K] where
  step : K → ℕ → K
  rising : ∀ d, Limit d → StrictMono (step d)
  below : ∀ d, Limit d → ∀ n, step d n < d
  high : ∀ d, Limit d → ∀ i < d, ∃ n, i < step d n
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop

theorem one_ladder (o : OmegaOne K) (d : K) (hd : Limit d) :
    ∃ f : ℕ → K, StrictMono f ∧ (∀ n, f n < d) ∧ ∀ i < d, ∃ n, i < f n := by
  have short : (Set.Iio d).Countable := (o.short d).mono fun _ h => le_of_lt h
  obtain ⟨e, he⟩ := short.exists_eq_range hd.1
  have lt (n : ℕ) : e n < d := by
    change e n ∈ Set.Iio d
    rw [he]
    exact ⟨n, rfl⟩
  have move (i : Set.Iio d) (n : ℕ) : ∃ j : Set.Iio d, max i.val (e n) < j.val := by
    obtain ⟨j, hj, jd⟩ := hd.2 _ (max_lt i.property (lt n))
    exact ⟨⟨j,jd⟩, hj⟩
  choose g hg using move
  let f : ℕ → Set.Iio d := Nat.rec ⟨e 0, lt 0⟩ fun n v => g v n
  refine ⟨fun n => (f n).val, strictMono_nat_of_lt_succ ?_, fun n => (f n).property, ?_⟩
  · exact fun n => (le_max_left _ _).trans_lt (hg (f n) n)
  · intro i id
    have h : i ∈ Set.Iio d := id
    rw [he] at h
    obtain ⟨n, rfl⟩ := h
    exact ⟨n+1,(le_max_right _ _).trans_lt (hg (f n) n)⟩

theorem ladders (o : OmegaOne K) : Nonempty (Ladders K) := by
  have all (d : K) : ∃ f : ℕ → K, Limit d →
      StrictMono f ∧ (∀ n, f n < d) ∧ ∀ i < d, ∃ n, i < f n := by
    by_cases h : Limit d
    · obtain ⟨f, hf⟩ := one_ladder o d h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => d, fun hd => False.elim (h hd)⟩
  choose s hs using all
  obtain ⟨U, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact ⟨⟨s, fun d h => (hs d h).1, fun d h => (hs d h).2.1, fun d h => (hs d h).2.2, U, hu⟩⟩

def Reads (L : Ladders K) (d : K) (x : K → RealCode) (a : RealCode) :=
  ∀ k, ∀ᶠ n in (L.U : Filter ℕ), x (L.step d n) k = a k

def Meets (L : Ladders K) (c : K → RealCode) (d : K) (x : K → RealCode) :=
  ∀ b, Limit b → b ≤ d → Reads L b x (c b)

theorem tail_read {L : Ladders K} {d i : K} (hd : Limit d) (hi : i < d)
    {x y : K → RealCode} (eq : ∀ j, i ≤ j → j < d → x j = y j)
    {a : RealCode} (hx : Reads L d x a) : Reads L d y a := by
  intro k
  obtain ⟨n, hn⟩ := L.high d hd i hi
  exact ((hx k).and ((eventually_ge_atTop n).filter_mono L.free)).mono fun m h =>
    (congrFun (eq _ (hn.le.trans ((L.rising d hd).monotone h.2)) (L.below d hd m)) k).symm.trans h.1

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]


noncomputable def pack (o : OmegaOne K) (x : K → RealCode) (d : K) (n : ℕ) : Bool := by
  classical
  exact if h : ∃ i, o.base i = d ∧ o.slot i = n.unpair.1 then
    x (Classical.choose h) n.unpair.2 else false

theorem unpack (o : OmegaOne K) (x : K → RealCode) (i : K) (k : ℕ) :
    pack o x (o.base i) (Nat.pair (o.slot i) k) = x i k := by
  unfold pack
  rw [Nat.unpair_pair]
  have h : ∃ j, o.base j = o.base i ∧ o.slot j = o.slot i := ⟨i,rfl,rfl⟩
  rw [dif_pos h]
  obtain ⟨a,b⟩ := Classical.choose_spec h
  rw [o.blocks _ _ a b]

def Missed (L : Ladders K) (c : K → RealCode) :=
  ¬ ∃ x : K → RealCode, ∀ d, Limit d → Reads L d x (c d)

/-- If every target were attainable, repeatedly take a preimage
after packing the next ω-block into a single target real. The first
blocks of these countably many preimages recover everything. -/
theorem diagonal (o : OmegaOne K) (L : Ladders K) : ∃ c, Missed L c := by
  classical
  by_contra fail
  have pre (x : K → RealCode) :
      ∃ y, ∀ d, Limit d → Reads L d y (pack o x d) := by
    by_contra no
    exact fail ⟨_, no⟩
  choose g hg using pre
  let z := fun (s : Set K) => Nat.rec (motive := fun _ => K → RealCode)
    (fun i _ => decide (i ∈ s)) (fun _ x => g x)
  let key := fun (s : Set K) (m : ℕ) =>
    pack o (z s m) o.zero
  apply Function.cantor_injective (fun s => o.code (o.zero, key s))
  intro s t same
  have same0 : key s = key t := congrArg Prod.snd (o.inj same)
  have eq : ∀ i (m : ℕ), z s m i = z t m i := by
    intro i
    apply o.wf.induction i
    intro j ih m
    have block : pack o (z s m) (o.base j) = pack o (z t m) (o.base j) := by
      rcases o.start j with zero|lim
      · rw [zero]
        exact congrFun same0 m
      funext k
      obtain ⟨n, a, b⟩ := ((hg (z s m) _ lim k).and (hg (z t m) _ lim k)).exists
      exact a.symm.trans ((congrFun (ih _ ((L.below _ lim n).trans_le (o.prior j)) (m+1)) k).trans b)
    funext k
    exact (unpack o (z s m) j k).symm.trans
      ((congrFun block _).trans (unpack o (z t m) j k))
  ext i
  have bit : decide (i ∈ s) = decide (i ∈ t) := congrFun (eq i 0) 0
  exact ⟨fun h => of_decide_eq_true (bit.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (bit.trans (decide_eq_true h))⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]

variable {L : Ladders K} {c : K → RealCode}


def zeros : RealCode := fun _ => false

structure Node (L : Ladders K) (c : K → RealCode) where
  h : K
  x : K → RealCode
  off : ∀ i, h ≤ i → x i = zeros
  good : Meets L c h x

def Ext (p q : Node L c) : Prop :=
  q.h ≤ p.h ∧ ∀ i, i < q.h → p.x i = q.x i

theorem node_eq {p q : Node L c} (eq : p.h = q.h)
    (hx : ∀ i, i < p.h → p.x i = q.x i) : p = q := by
  have e : p.x = q.x := by
    funext i
    rcases lt_or_ge i p.h with l|l
    · exact hx i l
    · exact (p.off i l).trans (q.off i (eq ▸ l)).symm
  cases p
  cases q
  cases eq
  cases e
  rfl

theorem ext_refl (p : Node L c) : Ext p p :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem ext_trans {p q r : Node L c} (a : Ext p q) (b : Ext q r) : Ext p r :=
  ⟨b.1.trans a.1, fun i hi => (a.2 i (hi.trans_le b.1)).trans (b.2 i hi)⟩

def tree (L : Ladders K) (c : K → RealCode) : Order (Node L c) where
  le := Ext
  refl := ext_refl
  trans := ext_trans
  antisymm := fun a b => node_eq (le_antisymm b.1 a.1) fun i hi => (b.2 i hi).symm

theorem short_codes (o : OmegaOne K) (L : Ladders K) (c : K → RealCode) :
    ∃ f : Node L c → K, Function.Injective f := by
  choose e he using fun d => (o.short d).exists_eq_range (show (Set.Iic d).Nonempty from ⟨d, le_rfl⟩)
  refine ⟨fun p => o.code (p.h, fun n => p.x (e p.h n)), ?_⟩
  intro p q eq
  have same := o.inj eq
  have h : p.h = q.h := congrArg Prod.fst same
  apply node_eq h
  intro i hi
  have l : i ∈ Set.Iic p.h := hi.le
  rw [he] at l
  obtain ⟨n, rfl⟩ := l
  have v : p.x (e p.h n) = q.x (e q.h n) := congrFun (congrArg Prod.snd same) n
  rwa [← h] at v

theorem joined {p q r : Node L c} (a : Ext r p) (b : Ext r q) (h : p.h ≤ q.h) :
    Ext q p := ⟨h, fun i l => (b.2 _ (l.trans_le h)).symm.trans (a.2 i l)⟩

theorem countable_height (o : OmegaOne K) (S : Set (Node L c))
    (line : ∀ p ∈ S, ∀ q ∈ S, Ext p q ∨ Ext q p)
    (d : K) (bounded : ∀ p ∈ S, p.h ≤ d) : S.Countable := by
  have short : (Node.h '' S).Countable :=
    (o.short d).mono (by rintro _ ⟨p, hp, rfl⟩; exact bounded p hp)
  let _ := short.to_subtype
  rw [← Set.countable_coe_iff]
  let r := fun p : S => (⟨p.val.h, p.val, p.property, rfl⟩ : Node.h '' S)
  apply Function.Injective.countable (f := r)
  intro p q e
  have eq : p.val.h = q.val.h := congrArg Subtype.val e
  apply Subtype.ext
  apply node_eq eq
  intro i hi
  rcases line _ p.property _ q.property with a|a
  · exact a.2 i (eq ▸ hi)
  · exact (a.2 i hi).symm

theorem union_chain (S : Set (Node L c))
    (line : ∀ p ∈ S, ∀ q ∈ S, Ext p q ∨ Ext q p) :
    ∃ x : K → RealCode, ∀ p ∈ S, ∀ i < p.h, x i = p.x i := by
  have h : ∀ i, ∃ a : RealCode, ∀ p ∈ S, i < p.h → a = p.x i := by
    intro i
    by_cases cover : ∃ p ∈ S, i < p.h
    · obtain ⟨p, hp, ip⟩ := cover
      refine ⟨p.x i, ?_⟩
      intro q hq iq
      rcases line _ hp _ hq with e|e
      · exact e.2 _ iq
      · exact (e.2 _ ip).symm
    · exact ⟨zeros, fun p hp l => False.elim (cover ⟨p,hp,l⟩)⟩
  choose x hx using h
  exact ⟨x, fun p hp i => hx i p hp⟩

theorem no_branch (o : OmegaOne K) (miss : Missed L c) : Branchless (tree L c) := by
  constructor
  · intro r p q a b
    rcases le_total q.h p.h with l|l
    · exact Or.inl (joined b a l)
    · exact Or.inr (joined a b l)
  intro S line
  by_contra big
  obtain ⟨x, hx⟩ := union_chain S line
  apply miss
  refine ⟨x, ?_⟩
  intro d hd
  have high : ∃ p ∈ S, d < p.h := by
    by_contra low
    exact big (countable_height o S line d fun p hp => le_of_not_gt fun l => low ⟨p,hp,l⟩)
  obtain ⟨p, hp, dp⟩ := high
  obtain ⟨i, id⟩ := hd.1
  exact tail_read hd id (fun j _ jd => (hx p hp j (jd.trans dp)).symm) (p.good d hd dp.le)

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]

variable {L : Ladders K} {c : K → RealCode}


open scoped Classical

/-- Splicing at an initial segment only affects a bounded part
of every ladder ending strictly above the splice. -/
noncomputable def paste (p q : Node L c) : Node L c where
  h := max p.h q.h
  x i := if i < p.h then p.x i else q.x i
  off i l := by
    rw [if_neg (not_lt.mpr ((le_max_left _ _).trans l))]
    exact q.off i ((le_max_right _ _).trans l)
  good b hb bh := by
    rcases le_or_gt b p.h with bp|pb
    · obtain ⟨j,jb⟩ := hb.1
      apply tail_read hb jb _ (p.good _ hb bp)
      exact fun i _ ib => (if_pos (ib.trans_le bp)).symm
    · have bq : b ≤ q.h := by
        rcases le_total p.h q.h with pq|qp
        · rwa [max_eq_right pq] at bh
        · rw [max_eq_left qp] at bh
          exact False.elim (pb.not_ge bh)
      apply tail_read hb pb _ (q.good _ hb bq)
      exact fun i pi _ => (if_neg (not_lt.mpr pi)).symm

theorem paste_ext (p q : Node L c) : Ext (paste p q) p :=
  ⟨le_max_left _ _, fun _ h => if_pos h⟩

noncomputable def edit (p : Node L c) (i : K) (a : RealCode) : Node L c where
  h := p.h
  x j := if j = i ∧ i < p.h then a else p.x j
  off j l := by
    rw [if_neg (fun h : j = i ∧ i < p.h => (h.1 ▸ l : p.h ≤ i).not_gt h.2)]
    exact p.off j l
  good d hd dh := by
    rcases lt_or_ge i d with id|di
    · obtain ⟨j,ij,jd⟩ := hd.2 _ id
      apply tail_read hd jd _ (p.good _ hd dh)
      exact fun k jk _ => (if_neg fun h => (ij.trans_le jk).ne' h.1).symm
    · obtain ⟨j,jd⟩ := hd.1
      apply tail_read hd jd _ (p.good _ hd dh)
      exact fun k _ kd => (if_neg fun h => (kd.trans_le di).ne h.1).symm

def readWord (w : List Bool) : RealCode := fun i => w[i]?.getD false

theorem approximate (a : RealCode) (n : ℕ) :
    ∃ w : List Bool, ∀ i, i < n → readWord w i = a i := by
  refine ⟨List.ofFn fun i : Fin n => a i, ?_⟩
  intro i hi
  have l : i < (List.ofFn fun j : Fin n => a j).length := by rwa [List.length_ofFn]
  unfold readWord
  rw [List.getElem?_eq_getElem l, List.getElem_ofFn]
  rfl

structure Patching (X : Set (Node L c)) : Prop where
  join : ∀ p ∈ X, ∀ q ∈ X, paste p q ∈ X
  change : ∀ p ∈ X, ∀ i < p.h, ∀ w, edit p i (readWord w) ∈ X

/-- The lagging node copies the tail up to the height of the
other node and corrects the finitely many relevant ladder entries.
Only finitely coded reals must be available inside X. -/
theorem catch_up {d : K} (hd : Limit d)
    {X : Set (Node L c)} (close : Patching X) (p : Node L c) (hp : p ∈ X)
    (q : Node L c) (hq : q ∈ X) (pq : p.h ≤ q.h) (qd : q.h < d) :
    ∃ r ∈ X, Ext r p ∧ r.h = q.h ∧
      ∀ j, p.h ≤ L.step d j → L.step d j < q.h →
        ∀ k < j, r.x (L.step d j) k = c d k := by
  have fin : ∀ N : ℕ, ∃ r ∈ X, Ext r p ∧ r.h = q.h ∧
      ∀ j < N, p.h ≤ L.step d j → L.step d j < q.h →
        ∀ k < j, r.x (L.step d j) k = c d k := by
    intro N
    induction N with
    | zero =>
      exact ⟨_, close.join _ hp _ hq, paste_ext p q, max_eq_right pq,
        fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ih =>
      obtain ⟨r, hr, rp, rh, ok⟩ := ih
      by_cases inside : p.h ≤ L.step d n ∧ L.step d n < q.h
      · obtain ⟨w, hw⟩ := approximate (c d) n
        have nr := inside.2.trans_eq rh.symm
        refine ⟨_, close.change _ hr _ nr w, ⟨rp.1, ?_⟩, rh, ?_⟩
        · intro i ip
          change (if i = L.step d n ∧ L.step d n < r.h then _ else _) = _
          rw [if_neg (fun h => (ip.trans_le inside.1).ne h.1)]
          exact rp.2 i ip
        · intro j jn a b k l
          change (if L.step d j = L.step d n ∧ L.step d n < r.h then readWord w else r.x (L.step d j)) k = _
          rcases (Nat.le_of_lt_succ jn).eq_or_lt with e|old
          · subst j
            rw [if_pos ⟨rfl,nr⟩]
            exact hw k l
          · rw [if_neg (fun h => ((L.rising d hd) old).ne h.1)]
            exact ok j old a b k l
      · refine ⟨_, hr, rp, rh, ?_⟩
        intro j jn a b
        exact ok _ ((Nat.le_of_lt_succ jn).lt_of_ne fun e => inside (e ▸ And.intro a b)) a b
  obtain ⟨N, hN⟩ := L.high _ hd _ qd
  obtain ⟨r, hr, rp, rh, ok⟩ := fin N
  exact ⟨r, hr, rp, rh, fun j a b => ok j (lt_of_not_ge fun e =>
    (b.trans hN).not_ge ((L.rising d hd).monotone e)) a b⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]

variable {L : Ladders K} {c : K → RealCode}

variable {d : K} {X : Set (Node L c)} {D : ℕ → Set (Node L c)}


structure Run (X : Set (Node L c)) (D : ℕ → Set (Node L c)) (d : K) : Prop where
  lim : Limit d
  below : ∀ p ∈ X, p.h < d
  high : ∀ i < d, ∃ p ∈ X, i < p.h
  close : Patching X
  meet : ∀ n, ∀ p ∈ X, ∃ q ∈ X, q ∈ D n ∧ Ext q p

structure Pair (X : Set (Node L c)) where
  a : Node L c
  b : Node L c
  left : a ∈ X
  right : b ∈ X
  same : a.h = b.h

def MatchBits (L : Ladders K) (c x : K → RealCode) (d : K) (j : ℕ) :=
  ∀ k < j, x (L.step d j) k = c d k

structure Step (D : ℕ → Set (Node L c)) (d : K) (n : ℕ) (p q : Pair X) : Prop where
  left : Ext q.a p.a
  right : Ext q.b p.b
  high : L.step d n < q.a.h
  meetA : ∃ r ∈ D n, r ∈ X ∧ Ext q.a r
  meetB : ∃ r ∈ D n, r ∈ X ∧ Ext q.b r
  good : ∀ j, p.a.h ≤ L.step d j → L.step d j < q.a.h →
    MatchBits L c q.a.x d j ∨ MatchBits L c q.b.x d j

theorem advance (h : Run X D d) (n : ℕ) (p : Pair X) :
    ∃ q : Pair X, Step D d n p q := by
  obtain ⟨t, ht, high⟩ := h.high _ (L.below _ h.lim n)
  obtain ⟨a, ha, da, ap⟩ := h.meet n _ (h.close.join _ p.left _ ht)
  have a0 := ext_trans ap (paste_ext p.a t)
  have gt := high.trans_le ((le_max_right p.a.h t.h).trans ap.1)
  obtain ⟨b, hb, bp, ba, ok⟩ := catch_up h.lim h.close _ p.right _ ha
    (p.same.symm.le.trans a0.1) (h.below _ ha)
  obtain ⟨u, hu, du, ub⟩ := h.meet n _ hb
  obtain ⟨v, hv, va, vu, fine⟩ := catch_up h.lim h.close _ ha _ hu
    (ba.symm.le.trans ub.1) (h.below _ hu)
  refine ⟨⟨v,u,hv,hu,vu⟩, ext_trans va a0, ext_trans ub bp, gt.trans_le va.1,
    ⟨a, da, ha, va⟩, ⟨u, du, hu, ext_refl _⟩, ?_⟩
  intro j low high'
  change p.a.h ≤ L.step d j at low
  change L.step d j < v.h at high'
  rcases lt_or_ge (L.step d j) a.h with lt|ge
  · right
    intro k kj
    rw [p.same] at low
    change u.x _ _ = _
    rw [ub.2 _ (lt.trans_eq ba.symm)]
    exact ok j low lt k kj
  · exact Or.inl (fine j ge (high'.trans_eq vu))

theorem paired (h : Run X D d) (p : Node L c) (hp : p ∈ X) :
    ∃ s : ℕ → Pair X, (s 0).a = p ∧ (s 0).b = p ∧
      ∀ n, Step D d n (s n) (s (n+1)) := by
  choose f hf using advance h
  let s : ℕ → Pair X := Nat.rec ⟨p,p,hp,hp,rfl⟩ f
  exact ⟨s,rfl,rfl,fun n => hf n (s n)⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]

variable {L : Ladders K} {c : K → RealCode}

variable {d : K} {X : Set (Node L c)} {D : ℕ → Set (Node L c)}


theorem combine_chain (u : ℕ → Node L c) (inc : ∀ n, Ext (u (n+1)) (u n)) :
    ∃ x : K → RealCode, ∀ n, ∀ i < (u n).h, x i = (u n).x i := by
  have mono : ∀ n m : ℕ, n ≤ m → Ext (u m) (u n) := by
    intro n m nm
    induction nm with
    | refl => exact ext_refl _
    | step _ ih => exact ext_trans (inc _) ih
  have line : ∀ p ∈ Set.range u, ∀ q ∈ Set.range u, Ext p q ∨ Ext q p := by
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    exact (le_total m n).imp (mono m n) (mono n m)
  obtain ⟨x, hx⟩ := union_chain _ line
  exact ⟨x, fun n => hx _ ⟨n,rfl⟩⟩

theorem enough {s : ℕ → Pair X} (h : Run X D d)
    (step : ∀ n, Step D d n (s n) (s (n+1)))
    (x y : K → RealCode)
    (hx : ∀ n, ∀ i < (s n).a.h, x i = (s n).a.x i)
    (hy : ∀ n, ∀ i < (s n).b.h, y i = (s n).b.x i) :
    Reads L d x (c d) ∨ Reads L d y (c d) := by
  obtain ⟨N, hN⟩ := L.high d h.lim _ (h.below _ (s 0).left)
  have both : ∀ᶠ j in (L.U : Filter ℕ), MatchBits L c x d j ∨ MatchBits L c y d j := by
    apply ((eventually_ge_atTop N).filter_mono L.free).mono
    intro j hj
    have low := hN.le.trans ((L.rising _ h.lim).monotone hj)
    suffices ∀ n, L.step d j < (s n).a.h → MatchBits L c x d j ∨ MatchBits L c y d j from
      this (j+1) (step j).high
    intro n
    induction n with
    | zero => exact fun lt => False.elim (lt.not_ge low)
    | succ n ih =>
      intro high
      rcases lt_or_ge (L.step d j) (s n).a.h with old|new
      · exact ih old
      rcases (step n).good j new high with a|b
      · exact Or.inl fun k l => (congrFun (hx _ _ high) k).trans (a k l)
      · exact Or.inr fun k l => (congrFun (hy _ _ (high.trans_eq (s (n+1)).same)) k).trans (b k l)
  have ok (z : K → RealCode) (hz : ∀ᶠ j in (L.U : Filter ℕ), MatchBits L c z d j) :
      Reads L d z (c d) :=
    fun k => (hz.and ((eventually_gt_atTop k).filter_mono L.free)).mono fun _ v => v.1 _ v.2
  by_cases good : ∀ᶠ j in (L.U : Filter ℕ), MatchBits L c x d j
  · exact Or.inl (ok x good)
  have no : ∀ᶠ j in (L.U : Filter ℕ), ¬ MatchBits L c x d j :=
    Ultrafilter.compl_mem_iff_notMem.mpr good
  exact Or.inr (ok y ((both.and no).mono fun _ h' => h'.1.resolve_left h'.2))

theorem close_path (h : Run X D d) (u : ℕ → Node L c) (inside : ∀ n, u n ∈ X)
    (high : ∀ n, L.step d n < (u (n+1)).h)
    (meet : ∀ n, ∃ r ∈ D n, r ∈ X ∧ Ext (u (n+1)) r)
    (x : K → RealCode) (hx : ∀ n, ∀ i < (u n).h, x i = (u n).x i)
    (last : Reads L d x (c d)) :
    ∃ q, q.h = d ∧ Ext q (u 0) ∧ Master (tree L c) X D q := by
  let y := fun i => if i < d then x i else zeros
  have he (n : ℕ) (i : K) (l : i < (u n).h) : y i = (u n).x i :=
    (if_pos (l.trans (h.below _ (inside n)))).trans (hx n i l)
  have good : Meets L c d y := by
    intro b hb bd
    obtain ⟨i, ib⟩ := hb.1
    rcases bd.eq_or_lt with eq|lt
    · subst b
      exact tail_read hb ib (fun j _ jd => (show y j = x j from if_pos jd).symm) last
    · obtain ⟨n, l⟩ := L.high _ h.lim _ lt
      have before := l.trans (high n)
      exact tail_read hb ib (fun j _ jb => (he _ _ (jb.trans before)).symm)
        ((u _).good b hb before.le)
  let q : Node L c := ⟨d, y, fun i di => if_neg di.not_gt, good⟩
  have ext (n : ℕ) : Ext q (u n) := ⟨(h.below _ (inside n)).le, he n⟩
  refine ⟨q, rfl, ext 0, ?_⟩
  intro n r rq
  obtain ⟨a, ha, ax, old⟩ := meet n
  exact ⟨a, ha, ax, r, ext_refl _, ext_trans rq (ext_trans (ext _) old)⟩

theorem fusion (h : Run X D d) (p : Node L c) (hp : p ∈ X) :
    ∃ q : Node L c, q.h = d ∧ Ext q p ∧ Master (tree L c) X D q := by
  obtain ⟨s, a, b, step⟩ := paired h p hp
  obtain ⟨x, hx⟩ := combine_chain (fun n => (s n).a) (fun n => (step n).left)
  obtain ⟨y, hy⟩ := combine_chain (fun n => (s n).b) (fun n => (step n).right)
  rcases enough h step x y hx hy with l|r
  · rw [← a]
    exact close_path h (fun n => (s n).a) (fun n => (s n).left) (fun n => (step n).high)
      (fun n => (step n).meetA) x hx l
  · rw [← b]
    exact close_path h (fun n => (s n).b) (fun n => (s n).right)
      (fun n => (step n).high.trans_eq (s (n+1)).same) (fun n => (step n).meetB) y hy r

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]

variable {L : Ladders K} {c : K → RealCode}

variable {d : K} {X : Set (Node L c)} {D : ℕ → Set (Node L c)}


theorem height (o : OmegaOne K) (L : Ladders K) (c : K → RealCode) (d : K) :
    ∃ p : Node L c, p.h = d := by
  apply o.wf.induction d
  intro a ih
  by_cases first : ∃ i, i < a
  · by_cases lim : Limit a
    · let S := {p : Node L c | p.h < a}
      have run : Run S (fun _ => Set.univ) a := by
        refine ⟨lim, fun _ h => h, ?_, ⟨?_, ?_⟩, ?_⟩
        · intro i hi
          obtain ⟨j, ij, ja⟩ := lim.2 _ hi
          obtain ⟨q, hq⟩ := ih j ja
          exact ⟨q, hq.trans_lt ja, ij.trans_eq hq.symm⟩
        · exact fun _ h _ k => max_lt h k
        · exact fun _ h _ _ _ => h
        · exact fun _ p h => ⟨p,h,trivial,ext_refl p⟩
      obtain ⟨i, ia⟩ := first
      obtain ⟨p, hp⟩ := ih i ia
      obtain ⟨q, hq, _⟩ := fusion run p (hp.trans_lt ia)
      exact ⟨q, hq⟩
    · have pred : ∃ i, i < a ∧ ∀ j, j < a → j ≤ i := by
        by_contra bad
        apply lim
        refine ⟨first, ?_⟩
        intro i l
        by_contra no
        exact bad ⟨i, l, fun j h => le_of_not_gt fun e => no ⟨j,e,h⟩⟩
      obtain ⟨i, ia, last⟩ := pred
      obtain ⟨p, hp⟩ := ih i ia
      refine ⟨⟨a, p.x, fun j aj => p.off j ((hp.trans_lt ia).le.trans aj), ?_⟩, rfl⟩
      intro b hb ba
      exact p.good _ hb ((last b (ba.lt_of_ne fun e => lim (e ▸ hb))).trans_eq hp.symm)
  · refine ⟨⟨a, fun _ => zeros, fun _ _ => rfl, ?_⟩, rfl⟩
    intro b hb ba
    obtain ⟨i, ib⟩ := hb.1
    exact False.elim (first ⟨i,ib.trans_le ba⟩)

theorem taller (o : OmegaOne K) (p : Node L c) (a : K) :
    ∃ q, Ext q p ∧ a < q.h := by
  obtain ⟨b, ab⟩ := next o a
  obtain ⟨q, hq⟩ := height o L c b
  exact ⟨paste p q, paste_ext p q, (ab.trans_eq hq.symm).trans_le (le_max_right _ _)⟩

theorem tall (o : OmegaOne K) (p : Node L c)
    (C : Set (Node L c)) (hc : C.Countable) : ∃ q, Ext q p ∧ q ∉ C := by
  obtain ⟨a, ha⟩ := o.bound _ (hc.image Node.h)
  obtain ⟨q, e, h⟩ := taller o p a
  exact ⟨q, e, fun hq => (ha _ (Set.mem_image_of_mem _ hq)).asymm h⟩

theorem cut (o : OmegaOne K) (hc : X.Countable) (existsP : X.Nonempty)
    (bigger : ∀ p ∈ X, ∃ q ∈ X, p.h < q.h) :
    ∃ a, Limit a ∧ (∀ p ∈ X, p.h < a) ∧ (∀ i < a, ∃ p ∈ X, i < p.h) := by
  let bounds := {a : K | ∀ p ∈ X, p.h ≤ a}
  obtain ⟨b, hb⟩ := o.bound _ (hc.image Node.h)
  have nb : bounds.Nonempty := ⟨b, fun _ hp => (hb _ (Set.mem_image_of_mem _ hp)).le⟩
  obtain ⟨a, ha, mini⟩ := o.wf.has_min _ nb
  have before (p) (hp : p ∈ X) : p.h < a := by
    obtain ⟨q, hq, pq⟩ := bigger p hp
    exact pq.trans_le (ha q hq)
  have after (i) (ia : i < a) : ∃ p ∈ X, i < p.h := by
    by_contra no
    exact mini i (fun p hp => le_of_not_gt fun h => no ⟨p,hp,h⟩) ia
  obtain ⟨p,hp⟩ := existsP
  refine ⟨a, ⟨⟨_, before _ hp⟩, ?_⟩, before, after⟩
  intro i ia
  obtain ⟨q, hq, iq⟩ := after _ ia
  exact ⟨_, iq, before _ hq⟩

end OMA.S_mo_444270

namespace OMA.S_mo_444270

open Filter

variable {K : Type} [LinearOrder K]

variable {L : Ladders K} {c : K → RealCode}


theorem tree_proper (o : OmegaOne K) (L : Ladders K) (c : K → RealCode) :
    Proper (tree L c) := by
  classical
  choose up _ gt using fun p : Node L c => taller o p p.h
  let choices := fun (p : Node L c) =>
    (fun r : K × List Bool => edit p r.1 (readWord r.2)) '' (Set.Iic p.h ×ˢ Set.univ)
  let F := fun p q => insert (up p) (insert (paste p q) (choices p))
  have count (p q) : (F p q).Countable :=
    ((((o.short p.h).prod Set.countable_univ).image _).insert _).insert _
  have pick (D : Set (Node L c)) (p : Node L c) :
      ∃ q, Dense (tree L c) D → q ∈ D ∧ Ext q p := by
    by_cases h : Dense (tree L c) D
    · obtain ⟨q, hq, e⟩ := h p
      exact ⟨q, fun _ => ⟨hq,e⟩⟩
    · exact ⟨p, fun hd => False.elim (h hd)⟩
  choose get hg using pick
  refine ⟨F, fun D p => {get D p}, count, fun _ _ => Set.countable_singleton _, ?_⟩
  intro X D small closed dense hits p hp
  have grows (q) (hq : q ∈ X) : ∃ r ∈ X, q.h < r.h :=
    ⟨_, closed _ hq _ hq (Set.mem_insert _ _), gt q⟩
  obtain ⟨d, lim, low, high⟩ := cut o small ⟨p,hp⟩ grows
  have run : Run X D d := by
    refine ⟨lim, low, high, ⟨?_, ?_⟩, ?_⟩
    · exact fun a ha b hb => closed _ ha _ hb (Or.inr (Or.inl rfl))
    · intro q hq i hi w
      exact closed _ hq _ hq (Or.inr (Or.inr ⟨(i,w), ⟨hi.le, trivial⟩, rfl⟩))
    · exact fun n q hq => ⟨_, hits n q hq rfl, hg _ q (dense n)⟩
  obtain ⟨q, _, e, m⟩ := fusion run _ hp
  exact ⟨q, e, m⟩

end OMA.S_mo_444270

open OMA.S_mo_444270

theorem OMA.solution : type_of% @OMA.S_mo_444270.main := by
  intro K _ o
  obtain ⟨L⟩ := ladders o
  obtain ⟨c, miss⟩ := diagonal o L
  obtain ⟨p, _⟩ := height o L c o.zero
  have : Nonempty (Node L c) := ⟨p⟩
  have : Nonempty (Paint (tree L c)) := ⟨no_paint _⟩
  have branchless := no_branch o miss
  have ccc := spec_ccc branchless
  have obstruction := product_bad branchless (tall o)
  exact ⟨_, _, spec (tree L c), tree L c, inferInstance, inferInstance, ccc, proper_of_ccc ccc,
    short_codes o L c, tree_proper o L c, obstruction, obstruction_not_proper obstruction⟩
