import OMAStatements.S_mo_389323
import Mathlib.Tactic.Choose

/-!
# Local splitting of plausibility degrees

Choose a bit of the constructible labels with both sides positive
for closure points. Use the two corresponding tests on countable
colourings. A colour with unbounded occurrences obstructs a solution
whenever the opposite side is positive. Conversely, a positive side
allows fusion at a suitable height of any countable sequence of
dense open requirements. The strategy, finite histories, choice of
height and common extension are constructed below.
-/

namespace OMA.S_mo_389323

variable {K : Type} [LinearOrder K]

theorem bound (h : Heights K) {S : Set K} (hs : S.Countable) :
    ∃ b, ∀ a ∈ S, a < b := by
  obtain ⟨f,hf⟩ := (hs.insert h.start).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨b,hb⟩ := h.above f
  refine ⟨b,?_⟩
  intro a ha
  have hm : a ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ ha
  obtain ⟨i,rfl⟩ := hm
  exact hb i

theorem higher (h : Heights K) (a : K) : ∃ b, a < b := by
  obtain ⟨b,hb⟩ := h.above (fun _ => a)
  exact ⟨b,hb 0⟩

def ClosedAt (g : K → K) (a : K) : Prop :=
  (∃ x, x < a) ∧ ∀ x, x < a → g x < a

def Positive (S : Set K) : Prop := ∀ g, ∃ a ∈ S, ClosedAt g a

/-- Simultaneous closure points exist arbitrarily high. -/
theorem manyClosed (h : Heights K) (g : ℕ → K → K) (b : K) :
    ∃ a, b < a ∧ ∀ n, ClosedAt (g n) a := by
  have step (x : K) : ∃ y, x < y ∧ ∀ u ≤ x, ∀ n, g n u < y := by
    have hc : (⋃ u ∈ Set.Iic x, Set.range (fun n => g n u)).Countable :=
      (h.short x).biUnion (fun _ _ => Set.countable_range _)
    obtain ⟨y,hy⟩ := bound h (hc.insert x)
    exact ⟨y,hy x (Set.mem_insert _ _),fun u hu n => hy _
      (Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨u,hu,n,rfl⟩))⟩
  choose next inc big using step
  let f : ℕ → K := Nat.rec b (fun _ x => next x)
  obtain ⟨a,ha,least⟩ := h.sup f
  have hb : b < a := (inc b).trans_le (ha 1)
  refine ⟨a,hb,fun n => ⟨⟨b,hb⟩,?_⟩⟩
  intro u hu
  have ex : ∃ i, u < f i := by
    by_contra! ht
    exact hu.not_ge (least u ht)
  obtain ⟨i,hi⟩ := ex
  exact (big (f i) u hi.le n).trans_le (ha (i+1))

theorem bothSides (h : Heights K) {r : K → Label} (hr : Function.Injective r) :
    ∃ i, ∀ b, Positive (side r i b) := by
  classical
  by_contra bad
  have ex (i) : ∃ (b : Bool) (g : K → K), ∀ a, ClosedAt g a → r a i ≠ b := by
    by_contra! hx
    apply bad
    refine ⟨i,fun b g => ?_⟩
    obtain ⟨a,ha,he⟩ := hx b g
    exact ⟨a,he,ha⟩
  choose b g hb using ex
  obtain ⟨a,_,ha⟩ := manyClosed h g h.start
  obtain ⟨c,hac,hc⟩ := manyClosed h g a
  apply hac.ne
  apply hr
  funext i
  have na := hb i a (ha i)
  have nc := hb i c (hc i)
  cases e : b i <;> cases u : r a i <;> cases v : r c i <;> simp_all only
    [ne_eq,not_true_eq_false]

theorem repeated (h : Heights K) (f : Colour K) :
    ∃ (n : ℕ) (g : K → K), ∀ x, x < g x ∧ f (g x) = n := by
  have ex : ∃ n, ∀ x, ∃ y, x < y ∧ f y = n := by
    by_contra! hx
    choose a ha using hx
    obtain ⟨b,hb⟩ := h.above a
    exact ha (f b) b (hb _) rfl
  obtain ⟨n,hn⟩ := ex
  choose g hg using hn
  exact ⟨n,g,hg⟩

theorem hit {f : Colour K} {n : ℕ} {g : K → K} (hg : ∀ x, x < g x ∧ f (g x) = n)
    {a} (ha : ClosedAt g a) : LimitHit f a n :=
  ⟨ha.1,fun x hx => ⟨g x,(hg x).1,ha.2 x hx,(hg x).2⟩⟩

theorem impossible (h : Heights K) {r : K → Label} {i} {b : Bool}
    (hs : Positive (side r i (!b))) : ¬ Solved (avoid (side r i b)) := by
  rintro ⟨f,hf⟩
  obtain ⟨n,g,hg⟩ := repeated h f
  obtain ⟨a,ha,hc⟩ := hs g
  have e : r a i = b := hf a n (hit hg hc)
  exact (Bool.not_eq_self _).mp ((ha : r a i = !b).symm.trans e)

theorem incompatible (h : Heights K) (r : K → Label) (i : ℕ) :
    ¬ (Solved (avoid (side r i false)) ∧ Solved (avoid (side r i true))) := by
  rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩
  obtain ⟨m,p,hp⟩ := repeated h f
  obtain ⟨n,q,hq⟩ := repeated h g
  obtain ⟨a,_,ha⟩ := manyClosed h (fun i => if i = 0 then p else q) h.start
  have e : r a i = false := hf a m (hit hp (ha 0))
  have e' : r a i = true := hg a n (hit hq (ha 1))
  exact Bool.false_ne_true (e.symm.trans e')

end OMA.S_mo_389323

namespace OMA.S_mo_389323

variable {K : Type} [LinearOrder K]

theorem Extends.self (p : Piece K) : Extends p p :=
  ⟨le_rfl,fun _ _ => rfl⟩

theorem Extends.trans {p q r : Piece K} (hp : Extends p q) (hq : Extends q r) :
    Extends p r :=
  ⟨hp.1.trans hq.1,fun x hx => (hq.2 x (hx.trans_le hp.1)).trans (hp.2 x hx)⟩

def snap (a : K) (f : Colour K) : Piece K where
  height := a
  val x := if x < a then f x else 0
  outside _ hx := if_neg hx.not_gt

theorem inside {a x : K} {f : Colour K} (hx : x < a) :
    (snap a f).val x = f x := if_pos hx

theorem injectBelow (h : Heights K) (a : K) :
    ∃ f : Colour K, ∀ x y, x < a → y < a → f x = f y → x = y := by
  obtain ⟨g,hg⟩ := Set.countable_iff_exists_injective.mp (h.short a)
  refine ⟨fun x => if hx : x ∈ Set.Iic a then g ⟨x,hx⟩ else 0,?_⟩
  intro x y hx hy e
  simp only [dif_pos (Set.mem_Iic.mpr hx.le),dif_pos (Set.mem_Iic.mpr hy.le)] at e
  exact congrArg Subtype.val (hg e)

theorem collision {a z : K} {f : Colour K} {n : ℕ} (ha : LimitHit f a n) (hz : z < a) :
    ∃ y w, z < y ∧ y < w ∧ w < a ∧ f y = f w := by
  obtain ⟨y,hy,hya,ey⟩ := ha.2 z hz
  obtain ⟨w,hw,hwa,ew⟩ := ha.2 y hya
  exact ⟨y,w,hy,hw,hwa,ey.trans ew.symm⟩

theorem smallTests (h : Heights K) (S : Set K) : Small (avoid S) := by
  intro J hJ
  obtain ⟨b,hb⟩ := bound h hJ
  obtain ⟨f,hf⟩ := injectBelow h b
  refine ⟨f,?_⟩
  intro a ha n hn
  obtain ⟨x,hx⟩ := hn.1
  obtain ⟨y,w,_,hw,hwa,e⟩ := collision hn hx
  have hw' := hwa.trans (hb a ha)
  exact (hw.ne (hf y w (hw.trans hw') hw' e)).elim

def pool (S : Set K) : Set (Piece K) := {p | Valid (avoid S) p}

theorem poolNonempty (h : Heights K) (S : Set K) : (pool S).Nonempty := by
  obtain ⟨g,hg⟩ := injectBelow h h.start
  refine ⟨snap h.start g,?_⟩
  intro a ha f hf n hn
  obtain ⟨x,hx⟩ := hn.1
  obtain ⟨y,w,_,hw,hwa,e⟩ := collision hn hx
  have hw' : w < h.start := hwa.trans_le ha
  have hy' := hw.trans hw'
  exact (hw.ne (hg y w hy' hw' (((hf y hy').trans (inside hy')).symm.trans
    (e.trans ((hf w hw').trans (inside hw')))))).elim

/-- To reach a higher bound, use an injective colouring on the new interval. -/
theorem tall (h : Heights K) (S : Set K) (a : K) :
    DenseOpen (pool S) {p | a < p.height} := by
  refine ⟨?_,fun _ _ _ _ he ha => lt_of_lt_of_le ha he.1⟩
  intro p hp
  obtain ⟨b,hb⟩ := higher h (max a p.height)
  have hab := lt_of_le_of_lt (le_max_left _ _) hb
  have hpb := lt_of_le_of_lt (le_max_right _ _) hb
  obtain ⟨g,hg⟩ := injectBelow h b
  let u : Colour K := fun x => if x < p.height then p.val x else g x
  have he : Extends p (snap b u) :=
    ⟨hpb.le,fun _ hx => (inside (hx.trans hpb)).trans (if_pos hx)⟩
  refine ⟨snap b u,?_,he,hab⟩
  intro c hc f hf
  rcases le_or_gt c p.height with hcp | hpc
  · exact hp c hcp f (fun x hx => (hf x (hx.trans hpb)).trans (he.2 x hx))
  intro n hn
  obtain ⟨y,w,hy,hw,hwc,e⟩ := collision hn hpc
  have tail (x) (hx : p.height < x) (hx' : x < b) : f x = g x :=
    (hf x hx').trans ((inside hx').trans (if_neg hx.not_gt))
  have hw' : w < b := hwc.trans_le hc
  have hy' := hw.trans hw'
  exact (hw.ne (hg y w hy' hw' ((tail y hy hy').symm.trans
    (e.trans (tail w (hy.trans hw) hw'))))).elim

end OMA.S_mo_389323

namespace OMA.S_mo_389323

variable {K : Type} [LinearOrder K]

/-- Equal values on overlaps give a common assignment,
even when the family is not cofinal in the heights. -/
theorem glue {ι : Type} (s : ι → Piece K)
    (agree : ∀ i j x, x < (s i).height → x < (s j).height → (s i).val x = (s j).val x) :
    ∃ f : Colour K, ∀ i x, x < (s i).height → f x = (s i).val x := by
  classical
  let E (x : K) := ∃ i, x < (s i).height
  refine ⟨fun x => if hx : E x then (s (Classical.choose hx)).val x else 0,?_⟩
  intro i x hx
  have he : E x := ⟨i,hx⟩
  simp only [dif_pos he]
  exact agree _ i x (Classical.choose_spec he) hx

theorem monoChain {s : ℕ → Piece K} (hs : ∀ n, Extends (s n) (s (n+1))) :
    ∀ i j, i ≤ j → Extends (s i) (s j) := by
  intro i j hij
  induction hij with
  | refl => exact Extends.self _
  | step _ ih => exact ih.trans (hs _)

theorem fuse {S : Set K} {a : K} (ha : a ∈ S) (s : ℕ → Piece K)
    (hs : ∀ n, s n ∈ pool S) (he : ∀ n, Extends (s n) (s (n+1)))
    (lo : ∀ n, (s n).height < a) (cof : ∀ x, x < a → ∃ n, x < (s n).height) :
    ∃ p ∈ pool S, ∀ n, Extends (s n) p := by
  have agree (i j x) (hi : x < (s i).height) (hj : x < (s j).height) :
      (s i).val x = (s j).val x := by
    rcases le_total i j with hij | hji
    · exact ((monoChain he i j hij).2 x hi).symm
    · exact (monoChain he j i hji).2 x hj
  obtain ⟨f,hf⟩ := glue s agree
  have ext (n) : Extends (s n) (snap a f) :=
    ⟨(lo n).le,fun x hx => (inside (hx.trans (lo n))).trans (hf n x hx)⟩
  refine ⟨snap a f,?_,ext⟩
  intro b hb g hg
  rcases (show b ≤ a from hb).eq_or_lt with rfl | hba
  · exact fun _ _ => ha
  obtain ⟨n,hn⟩ := cof b hba
  exact hs n b hn.le g (fun x hx => (hg x (hx.trans (lo n))).trans ((ext n).2 x hx))

/-- There are countably many finite runs with inputs from a fixed countable segment. -/
theorem finiteRuns (h : Heights K) (F : List K → K) (x : K) :
    ∃ y, ∀ l : List K, (∀ z ∈ l, z ≤ x) → F l < y := by
  let := (h.short x).to_subtype
  obtain ⟨y,hy⟩ := bound h (Set.countable_range
    (fun v : List (Set.Iic x) => F (v.map Subtype.val)))
  refine ⟨y,?_⟩
  intro l hl
  have ex : ∃ v : List (Set.Iic x), v.map Subtype.val = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons z l ih =>
      obtain ⟨v,hv⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      exact ⟨⟨z,hl z (by simp)⟩::v,by rw [List.map_cons,hv]⟩
  obtain ⟨v,rfl⟩ := ex
  exact hy _ ⟨v,rfl⟩

theorem runBound (h : Heights K) {S : Set K} (hs : Positive S) (F : List K → K) :
    ∃ a ∈ S, (∃ x, x < a) ∧ ∀ l : List K, (∀ z ∈ l, z < a) → F l < a := by
  choose g hg using finiteRuns h F
  obtain ⟨a,ha,hc⟩ := hs g
  refine ⟨a,ha,hc.1,?_⟩
  intro l hl
  have ex : ∃ x, x < a ∧ ∀ z ∈ l, z ≤ x := by
    induction l with
    | nil =>
      obtain ⟨x,hx⟩ := hc.1
      exact ⟨x,hx,by simp⟩
    | cons z l ih =>
      obtain ⟨x,hx,hb⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      refine ⟨max z x,max_lt (hl z (by simp)) hx,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_max_left _ _
      · exact (hb u hu).trans (le_max_right _ _)
  obtain ⟨x,hx,hb⟩ := ex
  exact (hg x l hb).trans (hc.2 x hx)

end OMA.S_mo_389323

namespace OMA.S_mo_389323

variable {K : Type} [LinearOrder K]

/-- Run the dense-set strategy on the list of requested bounds, newest first. -/
def play {B : Set (Piece K)} (p : B) (step : ℕ → K → B → B) : List K → B
  | [] => p
  | x::xs => step xs.length x (play p step xs)

def history (b : ℕ → K) : ℕ → List K
  | 0 => []
  | n+1 => b n :: history b n

omit [LinearOrder K] in
theorem lengthHistory (b : ℕ → K) (n) : (history b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,List.length_cons,ih]

/-- Meet a given sequence of dense opens, staying above an arbitrary condition.
The choice of fusion height is made *after* fixing the entire strategy. -/
theorem distribute (h : Heights K) {S : Set K} (hs : Positive S) :
    Distributive (pool S) := by
  intro D hD p hp
  have stepEx (n : ℕ) (x : K) (u : pool S) :
      ∃ v : pool S, Extends u.val v.val ∧ x < v.val.height ∧ v.val ∈ D n := by
    obtain ⟨q,hq,he,hx⟩ := (tall h S x).1 u.val u.property
    obtain ⟨r,hr,her,hdr⟩ := (hD n).1 q hq
    exact ⟨⟨r,hr⟩,he.trans her,lt_of_lt_of_le hx her.1,hdr⟩
  choose step hstep using stepEx
  let start : pool S := ⟨p,hp⟩
  obtain ⟨a,ha,ha0,closed⟩ :=
    runBound h hs (fun l => (play start step l).val.height)
  have count : (Set.Iio a).Countable := (h.short a).mono Set.Iio_subset_Iic_self
  obtain ⟨b,hb⟩ := count.exists_eq_range ha0
  have low (n) : b n < a := by
    change b n ∈ Set.Iio a
    rw [hb]
    exact Set.mem_range_self _
  have lowList (n) : ∀ z ∈ history b n, z < a := by
    induction n with
    | zero => simp [history]
    | succ n ih =>
      intro z hz
      rw [history] at hz
      rcases List.mem_cons.mp hz with rfl | hl
      · exact low n
      · exact ih _ hl
  let s := fun n => (play start step (history b n)).val
  have spec (n) : Extends (s n) (s (n+1)) ∧ b n < (s (n+1)).height ∧
      s (n+1) ∈ D n := by
    dsimp only [s]
    have hn : history b (n+1) = b n :: history b n := rfl
    rw [hn,play,lengthHistory]
    exact hstep _ _ _
  have mem (n) : s n ∈ pool S := (play start step (history b n)).property
  have cof (x) (hx : x < a) : ∃ n, x < (s n).height := by
    obtain ⟨n,rfl⟩ := (show x ∈ Set.range b from hb ▸ (show x ∈ Set.Iio a from hx))
    exact ⟨n+1,(spec n).2.1⟩
  obtain ⟨q,hq,he⟩ := fuse ha s mem (fun n => (spec n).1)
    (fun n => closed _ (lowList n)) cof
  exact ⟨q,hq,he 0,fun n => (hD n).2 _ (mem (n+1)) _ hq (he (n+1)) (spec n).2.2⟩

theorem certified (h : Heights K) {S : Set K} (hs : Positive S) :
    Certificate (avoid S) :=
  ⟨pool S,poolNonempty h S,fun _ hp => hp,tall h S,distribute h hs⟩

/-- Applied in the preserving extension to the generic family.
Every requirement is local to a single bounded segment. -/
theorem genericUnion {R : Test K} (G : Set (Piece K)) (good : ∀ p ∈ G, Valid R p)
    (directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Extends p r ∧ Extends q r)
    (unbounded : ∀ a, ∃ p ∈ G, a < p.height) : Solved R := by
  have agree (i j : G) (x) (hi : x < i.val.height) (hj : x < j.val.height) :
      i.val.val x = j.val.val x := by
    obtain ⟨r,_,hr,hr'⟩ := directed _ i.property _ j.property
    exact (hr.2 _ hi).symm.trans (hr'.2 _ hj)
  obtain ⟨f,hf⟩ := glue (fun i : G => i.val) agree
  refine ⟨f,?_⟩
  intro a
  obtain ⟨p,hp,ha⟩ := unbounded a
  exact good _ hp _ ha.le f (hf ⟨p,hp⟩)

end OMA.S_mo_389323

open OMA.S_mo_389323

theorem OMA.solution : type_of% @OMA.S_mo_389323.main := by
  intro K _ h r hr
  obtain ⟨i,both⟩ := bothSides h hr
  have split : Split r i := fun b =>
    ⟨smallTests h _,impossible h (both (!b)),certified h (both b)⟩
  refine ⟨⟨i,split⟩,incompatible h r,fun _ => genericUnion,?_⟩
  intro D _ _ V ground x hx
  obtain ⟨small,miss,cert⟩ := split true
  obtain ⟨y,here,later⟩ := V.interpret _ (ground i true) small
  have strict : x < x ⊔ y := by
    apply lt_of_le_not_ge le_sup_left
    intro le
    exact miss (here.mp (V.lower y x (le_sup_right.trans le) hx))
  have proper : x ⊔ y ≠ ⊤ := by
    intro e
    have joint := V.persist x y hx (later cert)
    rw [e] at joint
    exact V.preserves joint
  exact ⟨⟨x ⊔ y,strict,lt_top_iff_ne_top.mpr proper⟩,
    fun hc => strict.ne' ((hc.le_iff_eq proper).mp strict.le)⟩
