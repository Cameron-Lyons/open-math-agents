import OMAStatements.S_mo_409775
import Mathlib.Data.Set.Finite.Lattice

/-!
The cardinal estimates, the elementary hull argument and the small-set
lemma spread are adapted from my MO 486529 proof (PR 304092).

First take elementary unions of length omega omitting a countable
subset. A counting argument gives incomparable pairs, which are put
at successive levels in array_exists. Layout uses two arrays with
their intervening union node. The earlier-set test at that node is
middle_test and gives precisely the finiteness clause in exact_shape.

Finally, small_front reduces each cone to countably many possible
initial choices below some extension. In keep, decide each name at
every one of those choices while increasing only the tail. The union
tail witnesses predensity with countably many labels.
-/

namespace OMA.S_mo_409775

open Cardinal

variable {W : World} {I A : Type} {k : Cardinal}

theorem unionSize (inf : ℵ₀ ≤ k) {S T : Set A} (h : #S ≤ k) (g : #T ≤ k) :
    #(S ∪ T : Set A) ≤ k :=
  (mk_union_le _ _).trans ((add_le_add h g).trans (add_eq_self inf).le)

theorem insertSize (inf : ℵ₀ ≤ k) {S : Set A} (h : #S ≤ k) (x : A) :
    #(insert x S : Set A) ≤ k :=
  mk_insert_le.trans ((add_le_add h (one_le_aleph0.trans inf)).trans (add_eq_self inf).le)

theorem manySize [Nonempty I] (inf : ℵ₀ ≤ k) (hi : #I ≤ k)
    (f : I → Set A) (h : ∀ i, #(f i) ≤ k) : #(⋃ i, f i) ≤ k :=
  (mk_iUnion_le f).trans ((mul_le_mul' hi (ciSup_le h)).trans (mul_eq_self inf).le)

theorem prodSize (inf : ℵ₀ ≤ k) (hi : #I ≤ k) (ha : #A ≤ k) : #(I × A) ≤ k := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hi ha).trans (mul_eq_self inf).le

theorem space (W : World) : ∃ B : Set W.U, #B = W.k :=
  (Cardinal.le_mk_iff_exists_set (α := W.U) (c := W.k)).mp
    ((Order.le_succ W.k).trans W.large.le)

theorem fitList {l : List A} {S : Set A} (h : ∀ x ∈ l, x ∈ S) :
    ∃ v : List S, v.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨w,rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨⟨x,h x List.mem_cons_self⟩::w,rfl⟩

theorem gather [Nonempty I] (f : I → Set A)
    (dir : ∀ i j, ∃ k, f i ⊆ f k ∧ f j ⊆ f k)
    (l : List A) (h : ∀ x ∈ l, x ∈ ⋃ i, f i) : ∃ i, ∀ x ∈ l, x ∈ f i := by
  induction l with
  | nil =>
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨i,by simp⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h x List.mem_cons_self)
    obtain ⟨j,hj⟩ := ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy))
    obtain ⟨k,ik,jk⟩ := dir i j
    refine ⟨k,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hl
    · exact ik hi
    exact jk (hj y hl)

theorem elementaryUnion [Nonempty I] (f : I → Set W.U) (h : ∀ i, f i ∈ X W)
    (hi : #I ≤ W.k) (dir : ∀ i j, ∃ k, f i ⊆ f k ∧ f j ⊆ f k) : (⋃ i, f i) ∈ X W := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  refine ⟨le_antisymm (manySize W.inf hi f (fun j => (h j).1.le))
    ((h i).1.ge.trans (mk_le_mk_of_subset (Set.subset_iUnion f i))),?_⟩
  intro q l hl ex
  obtain ⟨j,hj⟩ := gather f dir l hl
  obtain ⟨y,hy,ey⟩ := (h j).2 q l hj ex
  exact ⟨y,Set.mem_iUnion.mpr ⟨j,hy⟩,ey⟩

/-- One pass through all tests on the current finite tuples. -/
theorem addWitnesses (S : Set W.U) (hs : #S ≤ W.k) :
    ∃ T : Set W.U, S ⊆ T ∧ #T ≤ W.k ∧
      ∀ q l, (∀ x ∈ l, x ∈ S) → (∃ x, Test W q l x) → ∃ x ∈ T, Test W q l x := by
  classical
  let pick := fun p : Query × List S =>
    if h : ∃ x, Test W p.1 (p.2.map Subtype.val) x then h.choose else W.pack ∅
  have hr : #(Set.range pick) ≤ W.k :=
    mk_range_le.trans (prodSize W.inf (mk_le_aleph0.trans W.inf)
      ((mk_list_le_max S).trans (max_le W.inf hs)))
  refine ⟨S ∪ Set.range pick,Set.subset_union_left,unionSize W.inf hs hr,?_⟩
  intro q l hl ex
  obtain ⟨v,rfl⟩ := fitList hl
  refine ⟨pick (q,v),Or.inr (Set.mem_range_self _),?_⟩
  simpa only [pick,dif_pos ex] using ex.choose_spec

/-- Downward Löwenheim–Skolem including any prescribed small set. -/
theorem extend (S : Set W.U) (hs : #S ≤ W.k) : ∃ M ∈ X W, S ⊆ M := by
  obtain ⟨B,hb⟩ := space W
  let T := {A : Set W.U // #A ≤ W.k}
  have ex : ∀ a : T, ∃ b : T, a.val ⊆ b.val ∧
      ∀ q l, (∀ x ∈ l, x ∈ a.val) → (∃ x, Test W q l x) → ∃ x ∈ b.val, Test W q l x := by
    intro a
    obtain ⟨b,hb,h,k⟩ := addWitnesses a.val a.property
    exact ⟨⟨b,h⟩,hb,k⟩
  choose g hg hk using ex
  let start : T := ⟨B ∪ S,unionSize W.inf hb.le hs⟩
  let F : ℕ → T := Nat.rec start (fun _ => g)
  let f := fun n => (F n).val
  have inc : Monotone f := monotone_nat_of_le_succ fun n => hg (F n)
  have h0 : B ∪ S ⊆ ⋃ n, f n := Set.subset_iUnion f 0
  refine ⟨⋃ n, f n,⟨le_antisymm
    (manySize W.inf (mk_le_aleph0.trans W.inf) f (fun n => (F n).property))
    (hb.ge.trans (mk_le_mk_of_subset (Set.subset_union_left.trans h0))),?_⟩,
    Set.subset_union_right.trans h0⟩
  intro q l hl e
  obtain ⟨n,hn⟩ := gather f
    (fun i j => ⟨max i j,inc (le_max_left _ _),inc (le_max_right _ _)⟩) l hl
  obtain ⟨x,hx,t⟩ := hk (F n) q l hn e
  exact ⟨x,Set.mem_iUnion.mpr ⟨n+1,hx⟩,t⟩

end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal

variable {W : World} {M N A B : Set W.U} {x y : W.U}

theorem oneSmall (W : World) (x : W.U) : #({x} : Set W.U) ≤ W.k :=
  (mk_singleton _).le.trans (one_le_aleph0.trans W.inf)

theorem zeroSmall (W : World) : #(∅ : Set W.U) ≤ W.k :=
  mk_le_aleph0.trans W.inf

theorem modelsCover (W : World) (x : W.U) : ∃ M ∈ X W, x ∈ M := by
  obtain ⟨M,hm,h⟩ := extend (W := W) {x} (oneSmall W x)
  exact ⟨M,hm,h rfl⟩

theorem Elem.zero (h : Elem W M) : W.pack ∅ ∈ M := by
  obtain ⟨x,hx,e⟩ := h .empty [] (by simp) ⟨_,W.sets ∅ (zeroSmall W)⟩
  rw [show W.pack ∅ = x from W.ext ((W.sets _ (zeroSmall W)).trans (Eq.symm e))]
  exact hx

theorem Elem.adjoin (h : Elem W M) (hx : x ∈ M) (ha : W.pack A ∈ M) (sa : #A ≤ W.k) :
    W.pack (insert x A) ∈ M := by
  have key : W.el (W.pack (insert x A)) = insert x (W.el (W.pack A)) := by
    rw [W.sets _ sa,W.sets _ (insertSize W.inf sa x)]
  obtain ⟨b,hb,e⟩ := h .add [x,W.pack A] (by simp [hx,ha]) ⟨_,key⟩
  rw [show W.pack (insert x A) = b from W.ext (key.trans (Eq.symm e))]
  exact hb

theorem existsMap (sb : #B = W.k) (sa : #A ≤ W.k) :
    ∃ g, Maps W g (W.pack B) (W.pack A) := by
  obtain ⟨e⟩ := (le_def A B).mp (sa.trans sb.ge)
  let F := fun i : A => W.pair ((e i).val,i.val)
  let G := Set.range F
  have sg : #G ≤ W.k := mk_range_le.trans sa
  refine ⟨W.pack G,?_⟩
  unfold Maps
  rw [W.sets _ sg,W.sets _ sb.le,W.sets _ sa]
  constructor
  · intro x hx
    exact ⟨_,(e ⟨x,hx⟩).property,⟨⟨x,hx⟩,rfl⟩⟩
  rintro y x z ⟨i,hi⟩ ⟨j,hj⟩
  have ax : (e i).val = y ∧ i.val = x := Prod.mk.inj (W.pair.injective hi)
  have az : (e j).val = y ∧ j.val = z := Prod.mk.inj (W.pair.injective hj)
  have eq : i = j := e.injective (Subtype.ext (ax.1.trans az.1.symm))
  exact ax.2.symm.trans ((congrArg Subtype.val eq).trans az.2)

/-- When B and all its elements belong to M, every small set in M
is a subset of M. The covering function itself is found in M. -/
theorem spread (m : Elem W M) (sb : #B = W.k) (hb : W.pack B ∈ M)
    (inc : B ⊆ M) (sa : #A ≤ W.k) (ha : W.pack A ∈ M) : A ⊆ M := by
  obtain ⟨g,hg,cov,funct⟩ := m .cover [W.pack B,W.pack A] (by simp [hb,ha])
    (existsMap (W := W) sb sa)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := cov x (by rw [W.sets _ sa]; exact hx)
  have yin : y ∈ M := inc (by rw [W.sets _ sb.le] at hy; exact hy)
  obtain ⟨z,hz,t⟩ := m .lookup [g,y] (by simp [hg,yin]) ⟨x,hxy⟩
  exact (funct y z x t hxy) ▸ hz

end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal Set

variable {W : World} {M N A B : Set W.U}

def Strong (K : World) (D : Set K.U) :=
  D ∈ X K ∧ ∀ E : Set K.U, #E ≤ K.k → K.pack E ∈ D → E ⊆ D

theorem no_self (h : #M ≤ W.k) : W.pack M ∉ M := by
  have irr := W.wf.irrefl.irrefl (W.pack M)
  change W.pack M ∉ W.el (W.pack M) at irr
  rwa [W.sets M h] at irr

theorem code_inj (h : #M ≤ W.k) (g : #N ≤ W.k) (e : W.pack M = W.pack N) : M = N := by
  have z := congrArg W.el e
  rwa [W.sets M h,W.sets N g] at z

theorem strong_extend (ha : #A ≤ W.k) : ∃ M, Strong W M ∧ A ⊆ M := by
  obtain ⟨B,hb⟩ := space W
  obtain ⟨M,hm,sub⟩ := extend (W := W) (insert (W.pack B) (B ∪ A))
    (insertSize W.inf (unionSize W.inf hb.le ha) _)
  have e : W.pack B ∈ M := sub (mem_insert _ _)
  have u : B ∪ A ⊆ M := (subset_insert _ _).trans sub
  exact ⟨M,⟨hm,fun _ => spread hm.2 hb e (subset_union_left.trans u)⟩,subset_union_right.trans u⟩

theorem goes_down (m : Strong W M) (n : Strong W N) (h : W.pack M ∈ N) :
    M ⊆ N ∧ W.pack N ∉ M := by
  have sub := n.2 _ m.1.1.le h
  exact ⟨sub,fun e => no_self n.1.1.le (sub e)⟩

theorem strong_union (f : ℕ → Set W.U) (h : ∀ n, Strong W (f n)) (inc : Monotone f) :
    Strong W (⋃ n, f n) := by
  refine ⟨elementaryUnion f (fun n => (h n).1) (mk_le_aleph0.trans W.inf)
    (fun i j => ⟨max i j,inc (le_max_left i j),inc (le_max_right i j)⟩),?_⟩
  intro E he hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact ((h j).2 E he hj).trans (subset_iUnion f j)

theorem missed_in_union (f : ℕ → Set W.U) (h : ∀ n, Strong W (f n))
    (next : ∀ n, W.pack (f n) ∈ f (n+1)) : Misses W (⋃ n, f n) := by
  let g (n : ℕ) := W.pack (f n)
  refine ⟨range g,range_subset_iff.mpr (fun n => mem_iUnion.mpr ⟨n+1,next n⟩),
    countable_range _,?_⟩
  intro e
  obtain ⟨n,hn⟩ := mem_iUnion.mp e
  have sub := (h n).2 _ ((countable_range g).le_aleph0.trans W.inf) hn
  exact no_self (h n).1.1.le (sub (mem_range_self n))

theorem missing_extend (ha : #A ≤ W.k) :
    ∃ M, Strong W M ∧ A ⊆ M ∧ Misses W M := by
  let T := {S : Set W.U // Strong W S}
  obtain ⟨S,hs,sub⟩ := strong_extend ha
  have ex (s : T) : ∃ t : T, W.pack s.val ∈ t.val := by
    obtain ⟨t,m,u⟩ := strong_extend (W := W) (oneSmall W (W.pack s.val))
    exact ⟨⟨t,m⟩,u rfl⟩
  choose g hg using ex
  let b : ℕ → T := Nat.rec ⟨S,hs⟩ (fun _ => g)
  let f (n : ℕ) := (b n).val
  have h (n) : Strong W (f n) := (b n).property
  have step (n) : W.pack (f n) ∈ f (n+1) := hg (b n)
  have inc : Monotone f := monotone_nat_of_le_succ fun n =>
    (goes_down (h n) (h (n+1)) (step n)).1
  exact ⟨_,strong_union f h inc,sub.trans (subset_iUnion f 0),missed_in_union f h step⟩


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal Set

variable {W : World} {A : Set W.U}

structure Two (K : World) (R : Bool → Set K.U) : Prop where
  good : ∀ b, Strong K (R b)
  omitSeq : ∀ b, Misses K (R b)
  apart : ∀ b c, b ≠ c → ¬ R b ⊆ R c

theorem Two.distinct {R : Bool → Set W.U} (t : Two W R) : Function.Injective R := by
  intro b c e
  exact by_contra fun ne => t.apart b c ne (le_of_eq e)

theorem Two.side {R : Bool → Set W.U} (t : Two W R) (b c : Bool) :
    W.pack (R b) ∉ R c := by
  by_cases e : b = c
  · subst c
    exact no_self (t.good b).1.1.le
  exact fun h => t.apart b c e ((t.good c).2 _ (t.good b).1.1.le h)

theorem twins (ha : #A ≤ W.k) : ∃ R, Two W R ∧ ∀ b, A ⊆ R b := by
  classical
  choose f good sub miss using fun x => missing_extend (W := W) (insertSize W.inf ha x)
  obtain ⟨s,sz⟩ := (le_mk_iff_exists_set (α := W.U)).mp W.large.le
  have : Nonempty s := by
    by_contra! no
    have z : #s = 0 := mk_eq_zero_iff.mpr no
    exact (succ_pos W.k).ne' (sz.symm.trans z)
  have small := manySize (W.inf.trans (Order.le_succ _)) sz.le (fun x : s => f x.val)
    (fun x => (good x.val).1.1.le.trans (Order.le_succ _))
  obtain ⟨a,ha⟩ : ∃ a, a ∉ ⋃ x : s, f x.val := by
    by_contra! bad
    rw [eq_univ_of_forall bad,mk_univ] at small
    exact W.large.not_ge small
  obtain ⟨b,hb,hn⟩ := not_subset.mp (show ¬ s ⊆ f a from fun k => by
    have j := mk_le_mk_of_subset k
    rw [sz,(good a).1.1] at j
    exact (Order.lt_succ _).not_ge j)
  let g : Bool → W.U := fun i => if i then a else b
  refine ⟨fun i => f (g i),⟨fun i => good _,fun i => miss _,?_⟩,
    fun i => (subset_insert _ _).trans (sub (g i))⟩
  rintro (_|_) (_|_) ne h
  · exact ne rfl
  · exact hn (h (sub b (mem_insert _ _)))
  · exact ha (mem_iUnion.mpr ⟨⟨b,hb⟩,h (sub a (mem_insert _ _))⟩)
  · exact ne rfl


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal Set

variable {W : World} {A B : Set W.U}

theorem add_past (card : 𝔠 ≤ W.k) (ha : #A ≤ W.k) (hb : B.Countable) :
    ∃ R, Two W R ∧ ∀ b, A ⊆ R b ∧ B ⊆ R b ∧ ∀ s ⊆ B, W.pack s ∈ R b := by
  have sz : #(𝒫 B) ≤ W.k := by
    rw [mk_powerset]
    exact (power_le_power_left (two_ne_zero : (2 : Cardinal) ≠ 0) hb.le_aleph0).trans card
  obtain ⟨R,t,h⟩ := twins (W := W) (A := (A ∪ B) ∪ W.pack '' 𝒫 B)
    (unionSize W.inf (unionSize W.inf ha (hb.le_aleph0.trans W.inf)) (mk_image_le.trans sz))
  exact ⟨R,t,fun b => ⟨fun _ e => h b (Or.inl (Or.inl e)),fun _ e => h b (Or.inl (Or.inr e)),
    fun s hs => h b (Or.inr ⟨s,hs,rfl⟩)⟩⟩

variable {J : Type} [LinearOrder J]

abbrev Levels (K : World) (D : Type) := D → Bool → Set K.U

def prior (K : World) (old : Set K.U) (f : Levels K J) (i : J) :=
  old ∪ range (fun p : Iio i × Bool => K.pack (f p.1.val p.2))

structure ArrayOf (K : World) (params old : Set K.U) (f : Levels K J) : Prop where
  two : ∀ i, Two K (f i)
  paramsIn : ∀ i b, params ⊆ f i b
  past : ∀ i b, prior K old f i ⊆ f i b
  subsets : ∀ i b, ∀ s ⊆ prior K old f i, K.pack s ∈ f i b

theorem array_exists [WellFoundedLT J] (count : ∀ i : J, Countable (Iio i))
    (card : 𝔠 ≤ W.k) (ha : #A ≤ W.k) (hb : B.Countable) :
    ∃ f : Levels W J, ArrayOf W A B f := by
  have ex (i : J) (r : ∀ j, j < i → Bool → Set W.U) :
      ∃ R, Two W R ∧ ∀ b, A ⊆ R b ∧
        (B ∪ range (fun p : Iio i × Bool =>
          W.pack (r p.1.val p.1.2 p.2))) ⊆ R b ∧
        ∀ s ⊆ (B ∪ range (fun p : Iio i × Bool =>
          W.pack (r p.1.val p.1.2 p.2))), W.pack s ∈ R b := by
    let := count i
    exact add_past card ha (hb.union (countable_range _))
  choose g two incl using ex
  let f : Levels W J := wellFounded_lt.fix (C := fun _ => Bool → Set W.U) g
  have eq (i : J) : f i = g i (fun j _ => f j) :=
    wellFounded_lt.fix_eq (C := fun _ => Bool → Set W.U) g i
  refine ⟨f,⟨fun i => ?_,fun i b => ?_,fun i b => ?_,fun i b => ?_⟩⟩
  · rw [eq i]
    exact two i _
  · rw [eq i]
    exact (incl i (fun j _ => f j) b).1
  · rw [eq i]
    exact (incl i (fun j _ => f j) b).2.1
  · rw [eq i]
    exact (incl i (fun j _ => f j) b).2.2


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal Set

variable {W : World} {A B : Set W.U}
variable {J : Type} [LinearOrder J] {f : Levels W J}

theorem ArrayOf.earlier_mem (h : ArrayOf W A B f) {i j : J} (ij : i < j) (b c : Bool) :
    W.pack (f i b) ∈ f j c :=
  h.past j c (Or.inr ⟨(⟨i,ij⟩,b),rfl⟩)

theorem ArrayOf.before (h : ArrayOf W A B f) (i j : J) (b c : Bool) :
    W.pack (f i b) ∈ f j c ↔ i < j := by
  refine ⟨fun e => ?_,fun ij => h.earlier_mem ij _ _⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact l
  · exact ((h.two i).side b c e).elim
  · exact ((goes_down ((h.two i).good b) ((h.two j).good c) e).2
      (h.earlier_mem l c b)).elim

theorem ArrayOf.unique (h : ArrayOf W A B f) :
    Function.Injective (fun u : J × Bool => f u.1 u.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ (e : f i b = f j c)
  rcases lt_trichotomy i j with l|rfl|l
  · have k := h.earlier_mem l b c
    rw [e] at k
    exact (no_self ((h.two j).good c).1.1.le k).elim
  · exact Prod.ext rfl ((h.two i).distinct e)
  · have k := h.earlier_mem l c b
    rw [e] at k
    exact (no_self ((h.two j).good c).1.1.le k).elim

def cap (K : World) (r : Levels K ℕ) := ⋃ i, r i false

def low (K : World) (r : Levels K ℕ) :=
  insert (K.pack (cap K r)) (range (fun u : ℕ × Bool => K.pack (r u.1 u.2)))

variable {r : Levels W ℕ}

theorem cap_info (h : ArrayOf W A ∅ r) :
    Strong W (cap W r) ∧ A ⊆ cap W r ∧ Misses W (cap W r) := by
  let v (n : ℕ) := r n false
  have good (n) : Strong W (v n) := (h.two n).good false
  have step (n) : W.pack (v n) ∈ v (n+1) := h.earlier_mem (Nat.lt_succ_self _) _ _
  have inc : Monotone v := monotone_nat_of_le_succ fun n =>
    (goes_down (good n) (good (n+1)) (step n)).1
  exact ⟨strong_union v good inc,(h.paramsIn 0 false).trans (subset_iUnion v 0),
    missed_in_union v good step⟩

theorem in_cap (h : ArrayOf W A ∅ r) (u : ℕ × Bool) :
    W.pack (r u.1 u.2) ∈ cap W r :=
  mem_iUnion.mpr ⟨u.1+1,h.earlier_mem (Nat.lt_succ_self _) _ _⟩

theorem slice_count (i : I) : Countable (Iio i) := by
  apply countable_coe_iff.mpr
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  have : IsRegularCardinalOrder I :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, isRegular_aleph_one.cof_ord]⟩
  exact (mk_Iio_lt i ord_cardinalMk).trans_eq (mk_ord_toType _)

theorem low_count (s : Levels W ℕ) : (low W s).Countable :=
  countable_insert.mpr (countable_range _)


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal Set

structure Layout (K : World) (P : Set K.U) where
  r : Levels K ℕ
  z : Levels K I
  e : ArrayOf K P ∅ r
  l : ArrayOf K P (low K r) z

def Lower : Node → Node → Prop
  | .early i, .early j => i.1 < j.1
  | .early _, _ => True
  | .middle, .late _ => True
  | .late i, .late j => i.1 < j.1
  | _, _ => False

variable {W : World} {A : Set W.U}

theorem exists_layout (card : 𝔠 ≤ W.k) (ha : #A ≤ W.k) : Nonempty (Layout W A) := by
  obtain ⟨r,e⟩ := array_exists (J := ℕ) (fun _ => inferInstance) card ha countable_empty
  obtain ⟨z,l⟩ := array_exists slice_count card ha (low_count r)
  exact ⟨⟨r,z,e,l⟩⟩

namespace Layout

variable (L : Layout W A)

def node : Node → Set W.U
  | .early u => L.r u.1 u.2
  | .middle => cap W L.r
  | .late v => L.z v.1 v.2

theorem info (i : Node) : Strong W (L.node i) ∧ A ⊆ L.node i ∧ Misses W (L.node i) := by
  cases i with
  | early u => exact ⟨(L.e.two u.1).good u.2,L.e.paramsIn _ _,(L.e.two _).omitSeq _⟩
  | middle => exact cap_info L.e
  | late u => exact ⟨(L.l.two u.1).good u.2,L.l.paramsIn _ _,(L.l.two _).omitSeq _⟩

theorem prior_mem (i j : Node) (ij : Lower i j) : W.pack (L.node i) ∈ L.node j := by
  cases i with
  | early u =>
    cases j with
    | early v => exact L.e.earlier_mem (show u.1 < v.1 from ij) _ _
    | middle => exact in_cap L.e u
    | late v => exact L.l.past v.1 v.2 (Or.inl (Or.inr ⟨u,rfl⟩))
  | middle =>
    cases j with
    | late v => exact L.l.past v.1 v.2 (Or.inl (Or.inl rfl))
    | _ => exact False.elim ij
  | late u =>
    cases j with
    | late v => exact L.l.earlier_mem (show u.1 < v.1 from ij) _ _
    | _ => exact False.elim ij

theorem ordered (i j : Node) : W.pack (L.node i) ∈ L.node j ↔ Lower i j := by
  refine ⟨fun e => ?_,L.prior_mem i j⟩
  have no : ¬ Lower j i := fun h =>
    (goes_down (L.info i).1 (L.info j).1 e).2 (L.prior_mem j i h)
  cases i <;> cases j <;> try exact True.intro
  · exact (L.e.before _ _ _ _).mp e
  · exact (no trivial).elim
  · exact (no_self (L.info .middle).1.1.1.le e).elim
  · exact (no trivial).elim
  · exact (no trivial).elim
  · exact (L.l.before _ _ _ _).mp e

theorem appropriate : Appropriate W A L.node := by
  refine ⟨?_,fun i => ⟨(L.info i).1.1,(L.info i).2⟩,
    fun i j e => (goes_down (L.info i).1 (L.info j).1 e).1⟩
  intro i j e
  have no : ¬ Lower i j := fun h =>
    no_self (L.info j).1.1.1.le (e ▸ L.prior_mem i j h)
  have no' : ¬ Lower j i := fun h =>
    no_self (L.info i).1.1.1.le (e.symm ▸ L.prior_mem j i h)
  cases i <;> cases j <;> try exact (no trivial).elim
  all_goals try exact (no' trivial).elim
  · exact congrArg Node.early (L.e.unique e)
  · rfl
  · exact congrArg Node.late (L.l.unique e)

end Layout


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Cardinal Set

variable {W : World} {A : Set W.U}

theorem nat_bounded (u : Set (ℕ × Bool)) : u.Finite ↔ ∃ n, ∀ x ∈ u, x.1 < n := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (h.image Prod.fst).bddAbove
    exact ⟨m+1,fun x hx => Nat.lt_succ_of_le (hm ⟨x,hx,rfl⟩)⟩
  · rintro ⟨m,hm⟩
    exact ((finite_lt_nat m).prod (finite_univ (α := Bool))).subset fun x hx => ⟨hm x hx,trivial⟩

namespace Layout

variable (L : Layout W A) (p : Job)

theorem middle_test :
    W.pack (earlier W L.node p .middle) ∈ L.node .middle ↔ p.1.bits.Finite := by
  have full : earlier W L.node p .middle =
      (fun u : ℕ × Bool => W.pack (L.r u.1 u.2)) '' p.1.bits := by
    apply Subset.antisymm
    · rintro _ ⟨i,⟨hi,h⟩,rfl⟩
      have l := (L.ordered _ _).mp h
      cases i with
      | early u => exact ⟨u,hi,rfl⟩
      | _ => exact False.elim l
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨.early u,⟨hu,L.prior_mem _ _ trivial⟩,rfl⟩
  rw [full,nat_bounded]
  let g (u : ℕ × Bool) := W.pack (L.r u.1 u.2)
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    have bound := ((L.e.two n).good false).2 (g '' p.1.bits)
      (mk_image_le.trans (mk_le_aleph0.trans W.inf)) hn
    exact ⟨n,fun u hu => (L.e.before _ _ _ _).mp (bound ⟨u,hu,rfl⟩)⟩
  · rintro ⟨n,hn⟩
    refine mem_iUnion.mpr ⟨n,L.e.subsets n false _ ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact Or.inr ⟨(⟨u.1,hn u hu⟩,u.2),rfl⟩

theorem early_test (u : ℕ × Bool) :
    W.pack (earlier W L.node p (.early u)) ∈ L.node (.early u) := by
  apply L.e.subsets u.1 u.2
  rintro _ ⟨i,⟨_,e⟩,rfl⟩
  have l := (L.ordered _ _).mp e
  cases i with
  | early v => exact Or.inr ⟨(⟨v.1,l⟩,v.2),rfl⟩
  | _ => exact False.elim l

theorem late_test (u : I × Bool) :
    W.pack (earlier W L.node p (.late u)) ∈ L.node (.late u) := by
  apply L.l.subsets u.1 u.2
  rintro _ ⟨i,⟨_,e⟩,rfl⟩
  have l := (L.ordered _ _).mp e
  cases i with
  | early v => exact Or.inl (Or.inr ⟨v,rfl⟩)
  | middle => exact Or.inl (Or.inl rfl)
  | late v => exact Or.inr ⟨(⟨v.1,l⟩,v.2),rfl⟩

end Layout


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Set

theorem used_count (p : Job) : (used p).Countable ↔ p.2.Countable := by
  constructor
  · intro h
    exact h.preimage (show Function.Injective Node.late from fun _ _ e => Node.late.inj e)
  · intro h
    apply (((countable_range Node.early).insert Node.middle).union (h.image Node.late)).mono
    rintro (u|_|v) e
    · exact Or.inl (Or.inr ⟨u,rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨v,e,rfl⟩

theorem split_graph {D : Type} [LinearOrder D] {s : Set (D × Bool)} (hs : graphs s)
    {u v : D × Bool} (hu : u ∈ s) (hv : v ∈ s) (ne : u ≠ v) :
    u.1 < v.1 ∨ v.1 < u.1 := by
  rcases u with ⟨i,b⟩
  rcases v with ⟨j,c⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact Or.inl l
  · exact (ne (Prod.ext rfl (hs i b c hu hv))).elim
  · exact Or.inr l

theorem chain_iff (p : Job) :
    (∀ i ∈ used p, ∀ j ∈ used p, i ≠ j → Lower i j ∨ Lower j i) ↔
      graphs p.1.bits ∧ graphs p.2 := by
  constructor
  · intro h
    constructor
    · intro i b c hb hc
      by_contra ne
      have l := h (.early (i,b)) hb (.early (i,c)) hc (by simp [ne])
      exact l.elim (lt_irrefl i) (lt_irrefl i)
    · intro i b c hb hc
      by_contra ne
      have l := h (.late (i,b)) hb (.late (i,c)) hc (by simp [ne])
      exact l.elim (lt_irrefl i) (lt_irrefl i)
  · rintro ⟨a,b⟩ i hi j hj ne
    cases i <;> cases j
    · exact split_graph a hi hj (fun e => ne (congrArg Node.early e))
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact (ne rfl).elim
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact split_graph b hi hj (fun e => ne (congrArg Node.late e))

theorem Layout.exact_shape {W : World} {A : Set W.U} (L : Layout W A) :
    Legal W L.node = Shape := by
  funext p
  apply propext
  unfold Legal
  simp only [L.ordered,used_count,chain_iff]
  constructor
  · rintro ⟨c,⟨a,b⟩,h⟩
    exact ⟨⟨a,fun m => (L.middle_test p).mp (h .middle m)⟩,b,c⟩
  · rintro ⟨⟨a,h⟩,b,c⟩
    refine ⟨c,⟨a,b⟩,?_⟩
    intro j hj
    cases j with
    | early u => exact L.early_test p u
    | middle => exact (L.middle_test p).mpr (h hj)
    | late v => exact L.late_test p v


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Set Cardinal

theorem more_refl (f : Front) : More f f := ⟨Subset.rfl,id⟩

theorem more_trans {f g h : Front} (a : More f g) (b : More g h) :
    More f h := ⟨b.1.trans a.1,fun t => a.2 (b.2 t)⟩

theorem spare (r : Tail) (c : r.Countable) : ∃ i, ∀ b, (i,b) ∉ r := by
  by_contra! h
  have top : Prod.fst '' r = (univ : Set I) := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨b,hb⟩ := h i
    exact ⟨(i,b),hb,rfl⟩
  have low := (c.image Prod.fst).le_aleph0
  rw [top,mk_univ,show #I = ℵ₁ from mk_ord_toType _] at low
  exact aleph0_lt_aleph_one.not_ge low

theorem put_bit {r : Tail} (hr : TailOK r) {i : I} (hi : ∀ b, (i,b) ∉ r)
    (d : Bool) : TailOK (insert (i,d) r) := by
  refine ⟨?_,hr.2.insert _⟩
  rintro j b c (e|h) (f|g)
  · exact (Prod.mk.inj (e.trans f.symm)).2
  · have eq := (Prod.mk.inj e).1
    subst j
    exact (hi c g).elim
  · have eq := (Prod.mk.inj f).1
    subst j
    exact (hi b h).elim
  · exact hr.1 j b c h g

theorem split_tail : Atomless Shape := by
  rintro ⟨s,r⟩ ⟨hs,hr⟩
  obtain ⟨i,hi⟩ := spare r hr.2
  refine ⟨(s,insert (i,false) r),(s,insert (i,true) r),⟨hs,put_bit hr hi false⟩,
    ⟨hs,put_bit hr hi true⟩,⟨more_refl _,subset_insert _ _⟩,⟨more_refl _,subset_insert _ _⟩,?_⟩
  rintro ⟨t,ht,g,h⟩
  exact Bool.false_ne_true (ht.2.1 i false true (g.2 (mem_insert _ _)) (h.2 (mem_insert _ _)))

def upto (n : ℕ) : Set (ℕ × Bool) := {p | p.1 < n ∧ p.2 = false}

theorem open_cone : NonClosed Shape := by
  let p : ℕ → Job := fun n => (⟨upto n, True⟩,∅)
  refine ⟨p,fun n => ?_,?_⟩
  · refine ⟨⟨⟨?_,fun _ => (nat_bounded _).mpr ⟨n,fun _ h => h.1⟩⟩,
      (fun _ _ _ e => e.elim),countable_empty⟩,⟨?_,id⟩,Subset.rfl⟩
    · intro j b c h k
      exact h.2.trans k.2.symm
    · exact fun _ h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩
  · rintro ⟨q,hq,e⟩
    obtain ⟨n,hn⟩ := (nat_bounded _).mp (hq.1.2 ((e 0).1.2 trivial))
    exact lt_irrefl n (hn (n,false) ((e (n+1)).1.1 ⟨Nat.lt_succ_self n,rfl⟩))


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Set

def cone (s : Front) := {t : Front | FrontOK t ∧ More t s}

def putMark (r : Set (ℕ × Bool)) : Front := ⟨r,True⟩

theorem marked_cone (s : Front) (m : s.mark) : (cone s).Countable := by
  apply (Set.Countable.ofPred_finite.image putMark).mono
  rintro ⟨b,e⟩ ⟨h,k⟩
  have mm : e := k.2 m
  refine ⟨b,h.2 mm,?_⟩
  exact congrArg (fun p => Front.mk b p) (propext (iff_true_intro mm).symm)

theorem small_front (s : Front) (hs : FrontOK s) :
    ∃ t, FrontOK t ∧ More t s ∧ (cone t).Countable := by
  classical
  by_cases u : s.bits.Finite
  · exact ⟨putMark s.bits,⟨hs.1,fun _ => u⟩,⟨Subset.rfl,fun _ => trivial⟩,
      marked_cone _ trivial⟩
  let f (n : ℕ) : Bool := if (n,true) ∈ s.bits then true else false
  let r : Set (ℕ × Bool) := {p | p.2 = f p.1}
  have sr : s.bits ⊆ r := by
    rintro ⟨n,b⟩ e
    change b = f n
    dsimp only [f]
    split
    next h => exact hs.1 _ _ _ e h
    next h =>
      cases b
      · rfl
      · exact (h e).elim
  let t : Front := ⟨r,False⟩
  refine ⟨t,⟨fun _ _ _ x y => x.trans y.symm,False.elim⟩,
    ⟨sr,fun m => u (hs.2 m)⟩,?_⟩
  apply (countable_singleton t).mono
  rintro ⟨b,e⟩ ⟨h,k⟩
  have sub : r ⊆ b := k.1
  have ne : ¬ e := fun v => u ((h.2 v).subset (sr.trans sub))
  have br : b = r := by
    refine Subset.antisymm ?_ sub
    rintro ⟨n,d⟩ hd
    exact h.1 n d (f n) hd (sub (show (n,f n) ∈ r from rfl))
  change Front.mk b e = Front.mk r False
  rw [br,propext (iff_false_intro ne)]


end OMA.S_mo_409775

namespace OMA.S_mo_409775

open Set

theorem tail_union (g : ℕ → Tail) (ok : ∀ n, TailOK (g n)) (inc : Monotone g) :
    TailOK (⋃ n, g n) := by
  refine ⟨?_,countable_iUnion (fun n => (ok n).2)⟩
  intro i a b h l
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  obtain ⟨m,hm⟩ := mem_iUnion.mp l
  exact (ok (max n m)).1 i a b (inc (le_max_left _ _) hn) (inc (le_max_right _ _) hm)

theorem keep : Preserves Shape := by
  intro d dense
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  obtain ⟨h,good,hu',ct⟩ := small_front u hu
  let T := {s : Tail // TailOK s}
  let J := ℕ × ↥(cone h)
  have : Countable (cone h) := ct.to_subtype
  have : Nonempty (cone h) := ⟨⟨h,good,more_refl _⟩⟩
  obtain ⟨list,onto⟩ := exists_surjective_nat J
  have step (n : ℕ) (s : T) : ∃ t : T, s.val ⊆ t.val ∧ ∃ b : Front, FrontOK b ∧
      More b (list n).2.val ∧ ∃ i, d (list n).1 i (b,t.val) := by
    obtain ⟨⟨b,t⟩,⟨k,l⟩,⟨m,r⟩,i,e⟩ :=
      dense (list n).1 ((list n).2.val,s.val) ⟨(list n).2.property.1,s.property⟩
    exact ⟨⟨t,l⟩,r,b,k,m,i,e⟩
  choose extendTail sub b valid more val spec using step
  let chain : ℕ → T := Nat.rec ⟨v,hv⟩ extendTail
  let g (n : ℕ) := (chain n).val
  have inc : Monotone g := monotone_nat_of_le_succ (fun n => sub n (chain n))
  let t := ⋃ n, g n
  have ok := tail_union g (fun n => (chain n).property) inc
  let label (n : ℕ) := val n (chain n)
  refine ⟨(h,t),⟨good,ok⟩,⟨hu',subset_iUnion g 0⟩,range label,countable_range _,?_⟩
  rintro m ⟨y,z⟩ ⟨hy,hz⟩ ⟨moreY,moreZ⟩
  obtain ⟨n,hn⟩ := onto (m,⟨y,hy,moreY⟩)
  have a : (list n).1 = m := congrArg Prod.fst hn
  have c : (list n).2.val = y := congrArg (fun j : J => j.2.val) hn
  let b' := b n (chain n)
  have mb : More b' y := c ▸ more n (chain n)
  have mt : g (n+1) ⊆ z := (subset_iUnion g (n+1)).trans moreZ
  refine ⟨(b',z),⟨valid _ _,hz⟩,⟨mb,Subset.rfl⟩,label n,mem_range_self n,
    (b',g (n+1)),⟨valid _ _,(chain (n+1)).property⟩,⟨more_refl _,mt⟩,?_⟩
  rw [← a]
  exact spec n (chain n)


end OMA.S_mo_409775

open OMA.S_mo_409775

theorem OMA.solution : type_of% @OMA.S_mo_409775.main := by
  intro K card A ha
  obtain ⟨L⟩ := exists_layout card ha
  refine ⟨L.node,L.appropriate,L.exact_shape,?_⟩
  rw [L.exact_shape]
  exact ⟨split_tail,open_cone,keep⟩
