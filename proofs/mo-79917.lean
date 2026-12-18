import OMAStatements.S_mo_79917

/-!
The counterexample uses ordinary finite binary strings. Irrelevant
padding gives equivalent conditions. All claims about the iteration
are proved from its order, including the density and preservation
facts used for the auxiliary order. The proof is organized as follows.

* The first part works with any presentation satisfying FullCohen.
  Find a bit position that remains available, then avoid a list of
  omega one conditions by assigning conflicting choices on intervals.
  Antichains and a coloring yield contradictory bounds.
* Code and actual construct a nonempty presentation by recursion.
* The countable model argument uses just the closure operations listed
  in Model. A Plan at i is a name for the condition to extend, decided
  densely via histories in the model. At a limit, run_stages repeatedly
  strengthens that name before extending to the next height. The limit
  keeps the earlier restrictions. This proves tail_bound.
* The same construction records decisions on countably many histories.
  Under CH it gives small dense families in the countable prefixes.
  Recording all the coordinates on these families gives full_density.
* misses_part combines the results. The stationary partition is
  constructed explicitly to obtain the requested counterexample.
-/

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P]

def Tail (C : FullCohen P) (p : P) : Set P :=
  {q | q ≤ p ∧ ∃ a, ∀ i ≥ a, ∀ h s t, C.val q i h s → C.val p i h t → s = t}

def Bounding (S : Set P) :=
  ∀ D : ℕ → W → Set P, (∀ n i, IsLowerSet (D n i)) →
    (∀ n, ∀ p ∈ S, ∃ q ∈ S, q ≤ p ∧ ∃ i, q ∈ D n i) →
    ∀ p ∈ S, ∃ q ∈ S, q ≤ p ∧ ∃ b, ∀ n, ∀ r ∈ S, r ≤ q →
      ∃ t ∈ S, t ≤ r ∧ ∃ i < b, t ∈ D n i

theorem sizeW : #W = ℵ₁ := mk_ord_toType _

scoped instance : IsRegularCardinalOrder W :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, isRegular_aleph_one.cof_ord]⟩

scoped instance : Nonempty W :=
  Cardinal.mk_ne_zero_iff.mp (aleph0_pos.trans (aleph0_lt_aleph_one.trans_eq sizeW.symm)).ne'

theorem noLast {A : Type} [LinearOrder A] (h : 1 < Order.cof A) : NoMaxOrder A := by
  constructor
  intro a
  by_contra! last
  exact h.ne' (cof_eq_one_iff.mpr ⟨a,last⟩)

scoped instance : NoMaxOrder W := noLast (by
  rw [cof_eq_cardinalMk, sizeW]; exact one_lt_aleph0.trans aleph0_lt_aleph_one)

theorem count_past (i : W) : (Iio i).Countable := by
  rw [← le_aleph0_iff_set_countable,← lt_aleph_one_iff]
  exact (mk_Iio_lt i ord_cardinalMk).trans_eq sizeW

theorem count_closed (i : W) : (Iic i).Countable := by
  apply (count_past (succ i)).mono
  exact fun _ hx => lt_of_le_of_lt hx (lt_succ i)

theorem boundW {s : Set W} (h : s.Countable) : ∃ a, ∀ x ∈ s, x < a := by
  apply not_isCofinal_iff.mp
  intro hc
  have l := cof_le hc
  rw [cof_eq_cardinalMk,sizeW] at l
  exact aleph0_lt_aleph_one.not_ge (l.trans h.le_aleph0)

theorem prod_bound {X Y : Type} {c : Cardinal.{0}} (inf : ℵ₀ ≤ c)
    (h : #X ≤ c) (k : #Y ≤ c) : #(X × Y) ≤ c := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le inf h k


theorem closed_point (a : W) (f : W → W) :
    ∃ i, a < i ∧ ∀ j < i, f j < i := by
  have step (j : W) : ∃ k, ∀ l ≤ j, f l < k := by
    obtain ⟨k,hk⟩ := boundW ((count_closed j).image f)
    exact ⟨k,fun l hl => hk _ ⟨l,hl,rfl⟩⟩
  choose g hg using step
  let t : ℕ → W := Nat.rec a (fun _ j => g j)
  let A : Set W := {i | ∀ n, t n < i}
  obtain ⟨b,hb⟩ := boundW (countable_range t)
  obtain ⟨i,hi,mi⟩ := wellFounded_lt.has_min A ⟨b,fun n => hb _ (mem_range_self n)⟩
  refine ⟨i,hi 0,?_⟩
  intro j hj
  have aux : ¬ ∀ n, t n < j := fun h => mi j h hj
  obtain ⟨n,hn⟩ := not_forall.mp aux
  exact (hg (t n) j (le_of_not_gt hn)).trans (hi (n+1))

theorem stat_univ : Stationary univ := by
  intro a f
  obtain ⟨i,h⟩ := closed_point a f
  exact ⟨i,mem_univ _,h⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set


theorem stationary_piece (S : ℕ → Set W) (x : W)
    (cover : ∀ i > x, ∃ n, i ∈ S n) : ∃ n, Stationary (S n) := by
  classical
  by_contra bad
  have bad' (n : ℕ) : ∃ a : W, ∃ f : W → W,
      ∀ i ∈ S n, a < i → ¬ ∀ j < i, f j < i := by
    have b : ¬ Stationary (S n) := fun h => bad ⟨n,h⟩
    unfold Stationary at b
    obtain ⟨a,ha⟩ := not_forall.mp b
    obtain ⟨f,hf⟩ := not_forall.mp ha
    exact ⟨a,f,fun i hi ai good => hf ⟨i,hi,ai,good⟩⟩
  choose a f hf using bad'
  obtain ⟨b,hb⟩ := boundW (countable_range a)
  have aux (j : W) : ∃ k, ∀ n, f n j < k := by
    obtain ⟨k,hk⟩ := boundW (countable_range (fun n => f n j))
    exact ⟨k,fun n => hk _ ⟨n,rfl⟩⟩
  choose g hg using aux
  obtain ⟨i,h,cl⟩ := closed_point (max x b) g
  obtain ⟨n,hn⟩ := cover i (max_lt_iff.mp h).1
  exact hf n i hn ((hb _ (mem_range_self n)).trans (max_lt_iff.mp h).2)
    (fun j hj => (hg j n).trans (cl j hj))

theorem large_fiber (f : W → ℕ) : ∃ n, #W ≤ #({i | f i = n} : Set W) := by
  by_contra! h
  have aux (n : ℕ) : Set.Countable {i | f i = n} := by
    rw [← le_aleph0_iff_set_countable,← lt_aleph_one_iff]
    exact (h n).trans_eq sizeW
  have u : (univ : Set W).Countable :=
    (countable_iUnion aux).mono (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha⟩ := boundW u
  exact lt_irrefl a (ha _ (mem_univ a))

theorem partition : ∃ c : W → W, ∀ y, Stationary {i | c i = y} := by
  classical
  choose e he using fun i => Set.countable_iff_exists_injective.mp (count_past i)
  let S (x : W) (n : ℕ) : Set W := {i | ∃ h : x < i, e i ⟨x,h⟩ = n}
  choose f hf using fun x => stationary_piece (S x) x
    (fun i hi => ⟨e i ⟨x,hi⟩,hi,rfl⟩)
  obtain ⟨n,hn⟩ := large_fiber f
  obtain ⟨t⟩ := (Cardinal.le_def _ _).mp hn
  let u (y : W) := (t y).val
  let c (i : W) := if h : ∃ y, i ∈ S (u y) n then h.choose else i
  refine ⟨c,?_⟩
  intro y a g
  obtain ⟨i,hi,b⟩ := hf (u y) a g
  have eq : f (u y) = n := (t y).property
  rw [eq] at hi
  refine ⟨i,?_,b⟩
  change c i = y
  have hx : ∃ y, i ∈ S (u y) n := ⟨y,hi⟩
  simp only [c,dif_pos hx]
  obtain ⟨l,hl⟩ := hx.choose_spec
  obtain ⟨r,hr⟩ := hi
  exact t.injective (Subtype.ext (congrArg (fun z : Iio i => z.val) (he i (hl.trans hr.symm))))

theorem bounded {P : Type} [Preorder P] {S : Set W} (ss : Survives P S) :
    Bounding (univ : Set P) := by
  obtain ⟨e⟩ := (Cardinal.le_def ℕ W).mp (by rw [mk_nat,sizeW]; exact aleph0_lt_aleph_one.le)
  obtain ⟨a,ha⟩ := boundW (countable_range e)
  intro D low dense p _
  let g := Function.invFun e
  obtain ⟨q,qp,i,_,big,cl⟩ := ss (fun j => D (g j))
    (fun j => low _) (by
      intro j r
      obtain ⟨s,_,sr,h⟩ := dense (g j) r (mem_univ r)
      exact ⟨s,sr,h⟩) p a
  refine ⟨q,mem_univ _,qp,i,?_⟩
  intro n r _ rq
  obtain ⟨t,tr,k,hk,d⟩ := cl (e n) ((ha _ (mem_range_self n)).trans big) r rq
  have eq : g (e n) = n := Function.leftInverse_invFun e.injective n
  exact ⟨t,mem_univ _,tr,k,hk,eq ▸ d⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


theorem shrink (l : i ≤ j) (h : C.pre j q p) : C.pre i q p := by
  rw [C.compare]
  exact fun k hk => (C.compare _ _ _).mp h k (hk.trans_le l)

theorem toPre (C : FullCohen P) (i : W) (l : q ≤ p) : C.pre i q p :=
  (C.limit _ _).mp l i

theorem ord_iff (C : FullCohen P) (q p : P) :
    q ≤ p ↔ ∀ i h, C.pre i h q → ∀ s t, C.val q i h s → C.val p i h t → Longer s t := by
  constructor
  · intro l i
    exact (C.compare (succ i) q p).mp (toPre C _ l) i (lt_succ _)
  · intro g
    rw [C.limit]
    exact fun i => (C.compare _ _ _).mpr fun j _ => g j

theorem downward (l : C.pre i k h) (v : C.val p i h s) : C.val p i k s :=
  (C.name p i).2.1 h k s l v

theorem same (u : C.val p i h s) (v : C.val p i h t) : s = t :=
  (C.name p i).2.2 h s t u v

theorem readName (C : FullCohen P) (i : W) (p h : P) :
    ∃ k, C.pre i k h ∧ ∃ s, C.val p i k s := (C.name p i).1 h

theorem readTwo (C : FullCohen P) (i : W) (p q h : P) :
    ∃ k, C.pre i k h ∧ ∃ s t, C.val p i k s ∧ C.val q i k t := by
  obtain ⟨k,kh,s,hs⟩ := readName C i p h
  obtain ⟨l,lk,t,ht⟩ := readName C i q k
  exact ⟨l,C.trans _ lk kh,s,t,downward lk hs,ht⟩

theorem matchName (d : ∀ k, C.pre i k h → ∀ s, C.val p i k s → C.val q i k s)
    (v : C.val p i h s) (w : C.val q i h t) : s = t :=
  same (d _ (C.refl i h) _ v) w

theorem tail_self (C : FullCohen P) (p : P) : p ∈ Tail C p :=
  ⟨le_rfl,Classical.arbitrary W,fun _ _ _ _ _ => same⟩

theorem tail_trans (hq : q ∈ Tail C p) (hr : r ∈ Tail C q) : r ∈ Tail C p := by
  obtain ⟨a,ha⟩ := hq.2
  obtain ⟨b,hb⟩ := hr.2
  refine ⟨hr.1.trans hq.1,max a b,?_⟩
  intro i hi h s t v w
  obtain ⟨k,kh,u,vu⟩ := readName C i q h
  obtain ⟨ai,bi⟩ := max_le_iff.mp hi
  exact (hb i bi k _ _ (downward kh v) vu).trans (ha i ai k _ _ vu (downward kh w))

theorem splice (l : C.pre i h p) :
    ∃ r ∈ Tail C p, C.pre i r h := by
  classical
  let F (j : W) := C.val (if j < i then h else p) j
  obtain ⟨r,hr⟩ := C.realize F (fun j => C.name _ j)
  have left (j : W) (hj : j < i) (k : P) (s : Word) (v : C.val h j k s) :
      C.val r j k s := hr j k s (by simp only [F,if_pos hj]; exact v)
  have right (j : W) (hj : i ≤ j) (k : P) (s : Word) (v : C.val p j k s) :
      C.val r j k s := hr j k s (by simp only [F,if_neg (not_lt.mpr hj)]; exact v)
  have rh : C.pre i r h := by
    rw [C.compare]
    intro j hj k _ s t v w
    rw [same v (left j hj k t w)]
    exact ⟨le_rfl,fun _ _ => rfl⟩
  refine ⟨r,⟨?_,i,fun j hj k s t v w => same v (right j hj k t w)⟩,rh⟩
  rw [ord_iff C]
  intro j k kr s t v w
  rcases lt_or_ge j i with ji|ji
  · exact (C.compare _ _ _).mp (C.trans _ rh l) j ji k kr s t v w
  · rw [same v (right j ji k t w)]
    exact ⟨le_rfl,fun _ _ => rfl⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


/-- Below r the string of p has already decided bit n at every stage from i on. -/
def Blocked (C : FullCohen P) (p : P) (n : ℕ) (i : W) : Set P :=
  {r | ∀ j ≥ i, ∀ h, C.pre j h r → ∀ s, C.val p j h s → n < s.1}

theorem block_lower (C : FullCohen P) (p : P) (n : ℕ) (i : W) :
    IsLowerSet (Blocked C p n i) := by
  intro q r qr hr j ji h hq
  exact hr j ji h (C.trans _ hq (toPre C _ qr))

theorem open_row (p : P) (b : Bounding (Tail C p)) :
    ∃ n, ∃ u ∈ Tail C p, ∀ r ∈ Tail C p, r ≤ u → ∀ i, r ∉ Blocked C p n i := by
  classical
  by_contra! bad
  obtain ⟨q,hq,_,a,bd⟩ := b (Blocked C p) (block_lower C p) bad p (tail_self C p)
  obtain ⟨h,hq',s,v⟩ := readName C a p q
  obtain ⟨r,hr,rh⟩ := splice hq'
  obtain ⟨t,_,tr,i,ia,ht⟩ := bd s.1 r (tail_trans hq hr) hr.1
  have l := C.trans _ (toPre C _ tr) rh
  exact (ht a ia.le t (C.refl _ _) s (downward l v)).false

def Available (C : FullCohen P) (n : ℕ) (u : P) (a : W) : Prop :=
  ∀ i ≥ a, ∀ h, C.pre i h u →
    ∃ j ≥ i, ∃ k, C.pre i k h ∧ C.pre j k u ∧ ∃ s, C.val u j k s ∧ s.1 ≤ n

theorem available_bit (p : P) (b : Bounding (Tail C p)) :
    ∃ n, ∃ u ≤ p, ∃ a, Available C n u a := by
  obtain ⟨n,u,hu,good⟩ := open_row p b
  obtain ⟨a,eq⟩ := hu.2
  refine ⟨n,u,hu.1,a,?_⟩
  intro i ia h l
  obtain ⟨r,hr,rh⟩ := splice l
  have fail := good r (tail_trans hu hr) hr.1 i
  change ¬ ∀ j ≥ i, ∀ k, C.pre j k r → ∀ s, C.val p j k s → n < s.1 at fail
  push Not at fail
  obtain ⟨j,ij,k,kr,s,v,len⟩ := fail
  obtain ⟨t,tk,w,wv⟩ := readName C j u k
  have tr := C.trans _ tk kr
  refine ⟨j,ij,t,C.trans _ (shrink ij tr) rh,C.trans _ tr (toPre _ _ hr.1),w,wv,?_⟩
  rw [eq j (ia.trans ij) t _ _ wv (downward tk v)]
  exact len

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


def Wide (C : FullCohen P) (n : ℕ) (p : P) :=
  ∀ i h s, C.val p i h s → n < s.1

def widen (n : ℕ) (s : Word) : Word := (max (n+1) s.1, s.2)

theorem wide_dense (C : FullCohen P) (n : ℕ) (p : P) :
    ∃ q ≤ p, Wide C n q := by
  let F (i : W) (h : P) (s : Word) := ∃ t, C.val p i h t ∧ s = widen n t
  have ok (i : W) : Table (C.pre i) (F i) := by
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨k,kh,t,v⟩ := readName C i p h
      exact ⟨k,kh,_,t,v,rfl⟩
    · rintro h k s kh ⟨t,v,rfl⟩
      exact ⟨t,downward kh v,rfl⟩
    · rintro h s t ⟨x,v,rfl⟩ ⟨y,w,rfl⟩
      rw [same v w]
  obtain ⟨q,hq⟩ := C.realize F ok
  refine ⟨q,(ord_iff C q p).mpr ?_,?_⟩
  · intro i h _ s t v w
    rw [same v (hq _ _ _ ⟨t,w,rfl⟩)]
    exact ⟨le_max_right _ _,fun _ _ => rfl⟩
  · intro i h s v
    obtain ⟨k,kh,t,w⟩ := readName C i p h
    rw [same (downward kh v) (hq _ _ _ ⟨t,w,rfl⟩)]
    exact Nat.lt_of_succ_le (le_max_left _ _)

/-- Follow h up to i, put the constant w at i and use p afterwards. -/
theorem overwrite (l : C.pre i h p) (v : C.val p i h s)
    {w : Word} (long : Longer w s) :
    ∃ r ≤ p, C.pre i r h ∧ ∀ k, C.val r i k w := by
  classical
  let F (j : W) := if j = i then (fun (_ : P) (z : Word) => z = w)
    else C.val (if j < i then h else p) j
  have ok (j : W) : Table (C.pre j) (F j) := by
    dsimp only [F]
    split
    · exact ⟨fun x => ⟨x,C.refl _ _,w,rfl⟩,fun _ _ _ _ a => a,fun _ _ _ a b => a.trans b.symm⟩
    · apply C.name
  obtain ⟨r,hr⟩ := C.realize F ok
  have left (j : W) (hj : j < i) (k : P) (s : Word) (v : C.val h j k s) :
      C.val r j k s := hr j k s (by simp only [F,if_neg hj.ne,if_pos hj]; exact v)
  have atI (k : P) : C.val r i k w := hr i k w (by simp [F])
  have rh : C.pre i r h := by
    rw [C.compare]
    intro j hj k _ s t v w
    rw [same v (left j hj k t w)]
    exact ⟨le_rfl,fun _ _ => rfl⟩
  refine ⟨r,(ord_iff C r p).mpr ?_,rh,atI⟩
  intro j k kr a b va vb
  rcases lt_trichotomy j i with ji|rfl|ij
  · exact (C.compare _ _ _).mp (C.trans _ rh l) j ji k kr a b va vb
  · rw [same va (atI k),same vb (downward (C.trans _ kr rh) v)]
    exact long
  · have right : C.val r j k b :=
      hr j k b (by simp only [F,if_neg ij.ne',if_neg ij.not_gt]; exact vb)
    rw [same va right]
    exact ⟨le_rfl,fun _ _ => rfl⟩

def Excludes (C : FullCohen P) (j : W) (r p : P) :=
  ∀ z, C.pre (succ j) z r → ¬ z ≤ p

theorem conflict {u x : P} {a : W} {n : ℕ}
    (avail : Available C n u a) (wx : Wide C n x)
    (ia : a ≤ i) (l : C.pre i h u) :
    ∃ r ≤ u, C.pre i r h ∧ ∃ j ≥ i, Excludes C j r x := by
  obtain ⟨j,ij,k,kh,ku,s,vs,len⟩ := avail i ia h l
  obtain ⟨y,yk,t,vt⟩ := readName C j x k
  let w : Word := (n+1,fun m => if m = n then !(t.2 n) else s.2 m)
  have long : Longer w s := by
    refine ⟨len.trans (Nat.le_succ n),?_⟩
    intro m hm
    exact if_neg (hm.trans_le len).ne
  obtain ⟨r,ru,ry,atJ⟩ := overwrite (C.trans _ yk ku) (downward yk vs) long
  refine ⟨r,ru,C.trans _ (shrink ij (C.trans _ ry yk)) kh,j,ij,?_⟩
  intro z zr zx
  obtain ⟨b,bz,v,vv⟩ := readName C j z z
  have by' := C.trans _ bz (C.trans _ (shrink (lt_succ _).le zr) ry)
  have vw := (C.compare _ _ _).mp zr j (lt_succ j) b bz _ _ vv (atJ b)
  have vt' := (ord_iff C z x).mp zx j b bz _ _ vv (downward by' vt)
  have e := (vw.2 n (Nat.lt_succ_self _)).symm.trans (vt'.2 n (wx j y t vt))
  simp [w] at e

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set


def Anti {X : Type} (R : X → X → Prop) (A : Set X) :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ R p q

theorem maximal_family {P : Type} (R : P → P → Prop)
    (refl : ∀ p, R p p) (symm : ∀ p q, R p q → R q p) (B : P → Prop) :
    ∃ A : Set P, (∀ p ∈ A, B p) ∧ Anti R A ∧ ∀ p, B p → ∃ q ∈ A, R p q := by
  classical
  let S := {A : Set P | (∀ p ∈ A, B p) ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ R p q}
  have chains : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ m ∈ S, ∀ s ∈ c, s ⊆ m := by
    intro c sub h
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ hc => subset_sUnion_of_mem hc⟩
    · intro p hp
      obtain ⟨a,ha,pa⟩ := mem_sUnion.mp hp
      exact (sub ha).1 p pa
    · intro p hp q hq
      obtain ⟨a,ha,pa⟩ := mem_sUnion.mp hp
      obtain ⟨b,hb,qb⟩ := mem_sUnion.mp hq
      rcases h.total ha hb with e|e
      · exact (sub hb).2 p (e pa) q qb
      · exact (sub ha).2 p pa q (e qb)
  obtain ⟨A,h⟩ := zorn_subset S chains
  have good : A ∈ S := h.1
  have max (p : P) (hp : B p) : ∃ q ∈ A, R p q := by
    by_contra! bad
    have mem : insert p A ∈ S := by
      constructor
      · rintro q (rfl|hq)
        · exact hp
        · exact good.1 _ hq
      · rintro u (rfl|hu) v (rfl|hv) ne k
        · exact ne rfl
        · exact bad _ hv k
        · exact bad _ hu (symm _ _ k)
        · exact good.2 u hu v hv ne k
    have m : p ∈ A := h.2 mem (subset_insert p A) (mem_insert _ _)
    exact bad p m (refl p)
  exact ⟨A,good.1,good.2,max⟩

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


def Together (C : FullCohen P) (i : W) (p q : P) :=
  ∃ h, C.pre i h p ∧ C.pre i h q

theorem select_value {X : Type} (C : FullCohen P) (i : W) (B : P → X → Prop)
    (dense : ∀ h, ∃ k, C.pre i k h ∧ ∃ x, B k x)
    (stable : ∀ h k x, C.pre i k h → B h x → B k x) :
    ∃ F : P → X → Prop, (∀ h, ∃ k, C.pre i k h ∧ ∃ x, F k x) ∧
      (∀ h k x, C.pre i k h → F h x → F k x) ∧
      (∀ h x y, F h x → F h y → x = y) ∧ ∀ h x, F h x → B h x := by
  classical
  obtain ⟨A,good,anti,mx⟩ := maximal_family (Together C i)
    (fun p => ⟨p,C.refl _ _,C.refl _ _⟩)
    (fun _ _ h => let ⟨k,hk,hl⟩ := h; ⟨k,hl,hk⟩) (fun k => ∃ x, B k x)
  choose g hg using good
  let F (h : P) (x : X) := ∃ p, ∃ hp : p ∈ A, C.pre i h p ∧ g p hp = x
  refine ⟨F,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨k,kh,b⟩ := dense h
    obtain ⟨p,hp,z,zk,zp⟩ := mx k b
    exact ⟨z,C.trans _ zk kh,_,p,hp,zp,rfl⟩
  · rintro h k x l ⟨p,hp,hp',rfl⟩
    exact ⟨p,hp,C.trans _ l hp',rfl⟩
  · rintro h x y ⟨p,hp,hp',rfl⟩ ⟨q,hq,hq',rfl⟩
    have eq : p = q := by_contra fun ne => anti _ hp _ hq ne ⟨h,hp',hq'⟩
    subst q
    rfl
  · rintro h x ⟨p,hp,l,rfl⟩
    exact stable _ _ _ l (hg p hp)

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


/-- A decision at i names a condition and an inclusive endpoint. -/
structure Requests (C : FullCohen P) (u : P) (a : W) (x : W → P) where
  dec : W → P → P × W → Prop
  dense : ∀ i h, ∃ k, C.pre i k h ∧ ∃ v, dec i k v
  stable : ∀ i {h k v}, C.pre i k h → dec i h v → dec i k v
  unique : ∀ i h {v w}, dec i h v → dec i h w → v = w
  good : ∀ i h v, dec i h v → C.pre i h u →
    i ≤ v.2 ∧ v.1 ≤ u ∧ C.pre i h v.1 ∧ (a ≤ i → Excludes C v.2 v.1 (x i))

theorem request_family {u : P} {a : W} {n : ℕ} (x : W → P)
    (avail : Available C n u a) (wx : ∀ i, Wide C n (x i)) :
    Nonempty (Requests C u a x) := by
  classical
  let B (i : W) (h : P) (v : P × W) := ∀ k, C.pre i k h → C.pre i k u →
    i ≤ v.2 ∧ v.1 ≤ u ∧ C.pre i k v.1 ∧ (a ≤ i → Excludes C v.2 v.1 (x i))
  have dense (i : W) (h : P) : ∃ k, C.pre i k h ∧ ∃ v, B i k v := by
    by_cases ia : a ≤ i
    · by_cases co : Together C i h u
      · obtain ⟨k,kh,ku⟩ := co
        obtain ⟨r,ru,rk,j,ij,ex⟩ := conflict avail (wx i) ia ku
        exact ⟨r,C.trans _ rk kh,(r,j),fun _ l _ => ⟨ij,ru,l,fun _ => ex⟩⟩
      · exact ⟨h,C.refl _ _,(u,i),fun k kh ku => (co ⟨k,kh,ku⟩).elim⟩
    · exact ⟨h,C.refl _ _,(u,i),fun _ _ l => ⟨le_rfl,le_rfl,l,fun e => (ia e).elim⟩⟩
  choose R d s t g using fun i => select_value C i (B i) (dense i)
    (fun h k v kh bh l lk => bh l (C.trans _ lk kh))
  exact ⟨⟨R,d,fun i {_ _ _} => s i _ _ _,fun i h {_ _} => t i h _ _,
    fun i h v z => g i h v z _ (C.refl _ _)⟩⟩

variable {u : P} {a : W} {x : W → P} {v w : P × W}

/-- A request starts only if all earlier requests have ended.
This includes earlier requests that were themselves skipped. -/
def Starts (R : Requests C u a x) (i : W) (h : P) (v : P × W) :=
  R.dec i h v ∧ ∀ j < i, ∀ k, C.pre i k h → ∀ w, R.dec j k w → w.2 < i

def Active (R : Requests C u a x) (j : W) (h : P) (v : P × W) :=
  ∃ i ≤ j, Starts R i h v ∧ j ≤ v.2

variable {R : Requests C u a x}

theorem Starts.mono (start : Starts R i h v) (kh : C.pre i k h) :
    Starts R i k v :=
  ⟨R.stable i kh start.1,fun j ji b bk => start.2 j ji b (C.trans _ bk kh)⟩

theorem Active.mono (act : Active R j h v) (kh : C.pre j k h) :
    Active R j k v := by
  obtain ⟨i,ij,b,e⟩ := act
  exact ⟨i,ij,b.mono (shrink ij kh),e⟩

theorem Active.unique (av : Active R j h v) (aw : Active R j h w) : v = w := by
  obtain ⟨i,ij,b,e⟩ := av
  obtain ⟨l,lj,d,f⟩ := aw
  rcases lt_trichotomy i l with il|rfl|li
  · exact ((lj.trans e).not_gt (d.2 i il h (C.refl _ _) v b.1)).elim
  · exact R.unique i h b.1 d.1
  · exact ((ij.trans f).not_gt (b.2 l li h (C.refl _ _) w d.1)).elim

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {u : P} {a : W} {x : W → P} {v w : P × W} {R : Requests C u a x}


def Idle (R : Requests C u a x) (j : W) (h : P) :=
  ∀ k, C.pre j k h → ∀ v, ¬ Active R j k v

def Schedule (R : Requests C u a x) (j : W) (h : P) (s : Word) :=
  (∃ v, Active R j h v ∧ C.val v.1 j h s) ∨ (Idle R j h ∧ C.val u j h s)

theorem schedule_table (R : Requests C u a x) (j : W) :
    Table (C.pre j) (Schedule R j) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro h
    by_cases av : ∃ k, C.pre j k h ∧ ∃ v, Active R j k v
    · obtain ⟨k,kh,v,act⟩ := av
      obtain ⟨l,lk,t,vt⟩ := readName C j v.1 k
      exact ⟨l,C.trans _ lk kh,t,Or.inl ⟨v,act.mono lk,vt⟩⟩
    · obtain ⟨k,kh,t,vt⟩ := readName C j u h
      exact ⟨k,kh,t,Or.inr ⟨fun l lk v act => av ⟨l,C.trans _ lk kh,v,act⟩,vt⟩⟩
  · rintro h k s kh (⟨v,act,z⟩|⟨idle,z⟩)
    · exact Or.inl ⟨v,act.mono kh,downward kh z⟩
    · exact Or.inr ⟨fun l lk => idle l (C.trans _ lk kh),downward kh z⟩
  · rintro h s t (⟨v,act,z⟩|⟨idle,z⟩) (⟨w,act',z'⟩|⟨idle',z'⟩)
    · obtain rfl := act.unique act'
      exact same z z'
    · exact (idle' h (C.refl _ _) v act).elim
    · exact (idle h (C.refl _ _) w act').elim
    · exact same z z'

def Follows (q : P) (R : Requests C u a x) :=
  ∀ j h s, Schedule R j h s → C.val q j h s

/-- Intermediate comparisons inside a single interval. -/
theorem follows_pre (f : Follows q R) (start : Starts R i h v)
    (le : j ≤ succ v.2) (hq : C.pre j h q) (hv : C.pre i h v.1) :
    C.pre j h v.1 := by
  rw [C.compare]
  intro l lj k kh s t vs vt
  rcases lt_or_ge l i with li|il
  · exact (C.compare _ _ _).mp hv l li k kh _ _ vs vt
  · have act : Active R l k v :=
      ⟨i,il,start.mono (shrink il kh),le_of_lt_succ (lj.trans_le le)⟩
    exact (C.compare _ _ _).mp hq l lj k kh _ _ vs (f _ _ _ (Or.inl ⟨v,act,vt⟩))

theorem follows_le (f : Follows q R) : q ≤ u := by
  rw [C.limit]
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [C.compare]
    intro j ji h hq s t vs vt
    have hu := C.trans _ hq (ih j ji)
    obtain ⟨k,kh,z,hz⟩ := (schedule_table R j).1 h
    have eq := same (downward kh vs) (f _ _ _ hz)
    rw [eq]
    rcases hz with ⟨v,⟨l,lj,start,jv⟩,vZ⟩ | ⟨_,vu⟩
    · obtain ⟨_,vu,kv,_⟩ := R.good _ _ _ start.1 (shrink lj (C.trans _ kh hu))
      have kv' := follows_pre f start (jv.trans (le_succ _)) (C.trans _ kh hq) kv
      exact (ord_iff C _ _).mp vu j k kv' _ _ vZ (downward kh vt)
    · rw [same vu (downward kh vt)]
      exact ⟨le_rfl,fun _ _ => rfl⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {u : P} {a : W} {x : W → P} {v w : P × W} {R : Requests C u a x}


/-- Preservation gives a fresh start in each stationary set of indices. -/
theorem fresh_start {S : Set W} (ss : Survives P S) (R : Requests C u a x)
    (p : P) :
    ∃ z ≤ p, ∃ i ∈ S, a < i ∧ ∃ v, Starts R i z v := by
  let D (j b : W) := {h | ∃ v, R.dec j h v ∧ v.2 = b}
  have low (j b : W) : IsLowerSet (D j b) := by
    rintro h k hk ⟨v,hv,rfl⟩
    exact ⟨v,R.stable j (toPre _ _ hk) hv,rfl⟩
  have dense (j : W) (h : P) : ∃ k ≤ h, ∃ b, k ∈ D j b := by
    obtain ⟨r,rh,v,hv⟩ := R.dense j h
    obtain ⟨k,hk,kr⟩ := splice rh
    exact ⟨k,hk.1,_,v,R.stable j kr hv,rfl⟩
  obtain ⟨q,qp,i,hi,ia,cl⟩ := ss D low dense p a
  obtain ⟨z,zq,b,v,hv,_⟩ := dense i q
  refine ⟨z,zq.trans qp,i,hi,ia,v,hv,?_⟩
  intro j ji k kz w hw
  obtain ⟨r,hr,rk⟩ := splice kz
  obtain ⟨t,tr,l,li,w',h',e⟩ := cl j ji r (hr.1.trans zq)
  have eq := R.unique j t (R.stable j
    (C.trans _ (toPre _ _ tr) (shrink ji.le rk)) hw) h'
  rw [eq,e]
  exact li

def Compatible (q p : P) := ∃ r, r ≤ q ∧ r ≤ p

theorem avoid_list {c : W → W} (ss : ∀ l, Survives P {i | c i = l}) {n : ℕ} (av : Available C n u a)
    (y : W → P) (wy : ∀ i, Wide C n (y i)) :
    ∃ q ≤ u, ∀ i, ¬ Compatible q (y i) := by
  obtain ⟨R⟩ := request_family (fun i => y (c i)) av (fun i => wy _)
  obtain ⟨q,hq⟩ := C.realize (Schedule R) (schedule_table R)
  have f : Follows q R := hq
  have qu := follows_le f
  refine ⟨q,qu,?_⟩
  rintro l ⟨p,pq,pl⟩
  obtain ⟨z,zp,i,hi,ai,v,start⟩ := fresh_start (ss l) R p
  have zq := zp.trans pq
  obtain ⟨_,_,zv,ex⟩ := R.good _ _ _ start.1 (toPre _ _ (zq.trans qu))
  have bad := ex ai.le z (follows_pre f start le_rfl (toPre _ _ zq) zv)
  change c i = l at hi
  rw [hi] at bad
  exact bad (zp.trans pl)

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set


abbrev J : Type := (succ (ℵ₁ : Cardinal.{0})).ord.ToType

theorem past (i : J) : #(Iio i) ≤ ℵ₁ := by
  apply le_of_lt_succ
  have sz : #J = succ ℵ₁ := mk_ord_toType _
  exact (mk_Iio_lt i (by rw [sz,Ordinal.type_toType])).trans_eq sz

theorem transversal {X : Type} (S : J → Set X) (sz : ∀ i, ℵ₁ < #(S i)) :
    ∃ f : J → X, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  have fresh (i : J) (g : ∀ j : J, j < i → X) :
      ∃ x ∈ S i, ∀ j (l : j < i), x ≠ g j l := by
    let T := range (fun u : Iio i => g u.val u.property)
    have small : #T ≤ ℵ₁ := mk_range_le.trans (past i)
    by_contra! bad
    have sub : S i ⊆ T := by
      intro x hx
      obtain ⟨j,l,e⟩ := bad x hx
      exact ⟨⟨j,l⟩,e.symm⟩
    exact (sz i).not_ge ((mk_le_mk_of_subset sub).trans small)
  choose F hF using fresh
  let f : J → X := wellFounded_lt.fix (C := fun _ => X) F
  have spec (i : J) : f i ∈ S i ∧ ∀ j < i, f i ≠ f j := by
    have h := hF i (fun j _ => f j)
    have e : f i = F i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    rw [e]
    exact h
  refine ⟨f,?_,fun i => (spec i).1⟩
  intro i j e
  exact le_antisymm (le_of_not_gt (fun h => (spec i).2 j h e))
    (le_of_not_gt (fun h => (spec j).2 i h e.symm))

/-- Simultaneously put all colors on every large set in the given family. -/
theorem rainbow {X Y : Type} [Nonempty X] (sz : #X ≤ succ ℵ₁) (S : X → Set Y)
    (large : ∀ x, ℵ₁ < #(S x)) :
    ∃ c : Y → W, ∀ x i, ∃ y ∈ S x, c y = i := by
  classical
  have l : #(X × W) ≤ #J := by
    have k : #J = succ ℵ₁ := mk_ord_toType _
    rw [k]
    exact prod_bound (aleph0_lt_aleph_one.le.trans (le_succ _)) sz
      (sizeW.le.trans (le_succ _))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp l
  have : Nonempty J := ⟨e (Classical.arbitrary _)⟩
  let a := Function.invFun e
  obtain ⟨f,hf,g⟩ := transversal (fun j => S (a j).1) (fun _ => large _)
  let c (y : Y) := (a (Function.invFun f y)).2
  refine ⟨c,?_⟩
  intro x i
  obtain ⟨j,eq⟩ := Function.invFun_surjective e.injective (x,i)
  change a j = (x,i) at eq
  have h : f j ∈ S (a j).1 := g j
  rw [eq] at h
  refine ⟨f j,h,?_⟩
  dsimp only [c]
  rw [Function.leftInverse_invFun hf j,eq]

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


def Meets (A : Set P) (p : P) := {r ∈ A | Compatible p r}

theorem wide_antichain (C : FullCohen P) (n : ℕ) :
    ∃ A : Set P, (∀ p ∈ A, Wide C n p) ∧ Anti Compatible A ∧
    ∀ p, (Meets A p).Nonempty := by
  obtain ⟨A,hA,anti,mx⟩ := maximal_family Compatible
    (fun p : P => ⟨p,le_rfl,le_rfl⟩)
    (fun _ _ h => let ⟨k,hk,hl⟩ := h; ⟨k,hl,hk⟩) (Wide C n)
  refine ⟨A,hA,anti,?_⟩
  intro p
  obtain ⟨q,qp,wq⟩ := wide_dense C n p
  obtain ⟨r,hr,t,tq,tr⟩ := mx q wq
  exact ⟨r,hr,t,tq.trans qp,tr⟩

theorem many {c : W → W} (ss : ∀ l, Survives P {i | c i = l}) (b : ∀ p, Bounding (Tail C p))
    (A : ℕ → Set P) (wide : ∀ n, ∀ p ∈ A n, Wide C n p)
    (mx : ∀ n p, (Meets (A n) p).Nonempty) (p : P) :
    ∃ n, ℵ₁ < #(Meets (A n) p) := by
  obtain ⟨n,u,up,a,av⟩ := available_bit p (b p)
  refine ⟨n,?_⟩
  by_contra! small
  let T := Meets (A n) p
  have : Nonempty T := (mx n p).to_subtype
  obtain ⟨e⟩ := (Cardinal.le_def T W).mp (small.trans sizeW.ge)
  let y (i : W) := (Function.invFun e i).val
  obtain ⟨q,qu,bad⟩ := avoid_list ss av y
    (fun i => wide n _ (Function.invFun e i).property.1)
  obtain ⟨r,hr,t,tq,tr⟩ := mx n q
  let v : T := ⟨r,hr,t,tq.trans (qu.trans up),tr⟩
  apply bad (e v)
  dsimp only [y]
  rw [Function.leftInverse_invFun e.injective v]
  exact ⟨t,tq,tr⟩

/-- Under the size bound, the antichains would give a countable
sequence of decisions unbounded in omega one below every condition. -/
theorem collapse [Nonempty P] {R : Set P} (sz : #R ≤ succ ℵ₁)
    (cover : ∀ p, ∃ q ∈ R, q ≤ p) (A : ℕ → Set P)
    (anti : ∀ n, Anti Compatible (A n)) (mx : ∀ n p, (Meets (A n) p).Nonempty)
    (large : ∀ p, ∃ n, ℵ₁ < #(Meets (A n) p)) : ¬ Bounding (univ : Set P) := by
  classical
  choose m hm using large
  obtain ⟨p₀,hp₀,_⟩ := cover (Classical.arbitrary P)
  have : Nonempty R := ⟨⟨p₀,hp₀⟩⟩
  obtain ⟨c,hc⟩ := rainbow sz (fun p : R => Meets (A (m p.val)) p.val) (fun p => hm p.val)
  let D (n : ℕ) (i : W) := {p | ∃ r ∈ A n, p ≤ r ∧ c r = i}
  have low (n : ℕ) (i : W) : IsLowerSet (D n i) := by
    rintro q p qp ⟨r,hr,pr,e⟩
    exact ⟨r,hr,qp.trans pr,e⟩
  have dense (n : ℕ) (p : P) (_ : p ∈ (univ : Set P)) :
      ∃ q ∈ (univ : Set P), q ≤ p ∧ ∃ i, q ∈ D n i := by
    obtain ⟨r,hr,t,tp,tr⟩ := mx n p
    exact ⟨t,mem_univ _,tp,_,r,hr,tr,rfl⟩
  intro b
  obtain ⟨q,_,_,i,hi⟩ := b D low dense (Classical.arbitrary P) (mem_univ _)
  obtain ⟨p,hp,pq⟩ := cover q
  obtain ⟨r,⟨hr,t,tp,tr⟩,e⟩ := hc ⟨p,hp⟩ i
  obtain ⟨z,_,zt,k,ki,s,hs,zs,es⟩ := hi (m p) t (mem_univ _) (tp.trans pq)
  have eq : r = s := by_contra fun ne =>
    anti (m p) _ hr _ hs ne ⟨z,zt.trans tr,zs⟩
  exact ki.ne (es.symm.trans (eq ▸ e))

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set


/-- Raw codes for stage i give predicates on the earlier codes and a word. -/
def alphabet (i : W) (A : ∀ j, j < i → Type) : Type :=
  (∀ j : Iio i, A j.val j.property) → Word → Prop

def Code : W → Type := wellFounded_lt.fix (C := fun _ => Type) alphabet

abbrev Raw := ∀ i : W, Code i
abbrev Hist (i : W) := ∀ j : Iio i, Code j.val

theorem code_eq (i : W) : Code i = (Hist i → Word → Prop) :=
  WellFounded.fix_eq (C := fun _ => Type) wellFounded_lt alphabet i

def decode (i : W) : Code i ≃ (Hist i → Word → Prop) :=
  Equiv.cast (code_eq i)

def restrict (i : W) (p : Raw) : Hist i := fun j => p j.val

def emptyWord : Word := (0,fun _ => false)

def emptyCode (i : W) : Code i := (decode i).symm (fun _ s => s = emptyWord)

def readCode (i : W) (a : Code i) (h : Raw) : Word → Prop :=
  decode i a (restrict i h)

def interpret (i : W) (R : Raw → Raw → Prop) (a : Code i) : Raw → Word → Prop :=
  open Classical in
  if Table R (readCode i a) then readCode i a else fun _ s => s = emptyWord

theorem interpret_table (i : W) (R : Raw → Raw → Prop) (refl : ∀ h, R h h)
    (a : Code i) : Table R (interpret i R a) := by
  unfold interpret
  split
  · assumption
  · exact ⟨fun h => ⟨h,refl h,_,rfl⟩,fun _ _ _ _ v => v,fun _ _ _ u v => u.trans v.symm⟩

def prefixOrder (i : W) (R : ∀ j, j < i → Raw → Raw → Prop) (q p : Raw) :=
  ∀ j, ∀ l : j < i, ∀ h, R j l h q → ∀ s t,
    interpret j (R j l) (q j) h s → interpret j (R j l) (p j) h t → Longer s t

def before : W → Raw → Raw → Prop :=
  wellFounded_lt.fix (C := fun _ => Raw → Raw → Prop) prefixOrder

def value (p : Raw) (i : W) := interpret i (before i) (p i)

theorem before_iff (i : W) (q p : Raw) :
    before i q p ↔ ∀ j < i, ∀ h, before j h q →
      ∀ s t, value q j h s → value p j h t → Longer s t := by
  have e : before i = prefixOrder i (fun j _ => before j) :=
    WellFounded.fix_eq wellFounded_lt prefixOrder i
  rw [e]
  rfl

theorem before_same {i : W} {q p : Raw} (e : restrict i q = restrict i p) :
    before i q p := by
  induction i using WellFoundedLT.induction generalizing q p with
  | ind i ih =>
    rw [before_iff]
    intro j ji h _ s t v w
    have eq : q j = p j := congrFun e ⟨j,ji⟩
    have z : ∀ r, before j r r := fun _ => ih j ji rfl
    change interpret j (before j) (q j) h s at v
    rw [eq] at v
    rw [(interpret_table _ _ z (p j)).2.2 _ _ _ v w]
    exact ⟨le_rfl,fun _ _ => rfl⟩

theorem before_refl (i : W) (p : Raw) : before i p p := before_same rfl

theorem value_table (p : Raw) (i : W) : Table (before i) (value p i) :=
  interpret_table _ _ (before_refl i) _

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set


theorem Longer.trans {s t v : Word} (h : Longer s t) (k : Longer t v) :
    Longer s v :=
  ⟨k.1.trans h.1,fun n hn => (h.2 n (hn.trans_le k.1)).trans (k.2 n hn)⟩

theorem before_trans (i : W) {p q r : Raw} (l : before i p q) (m : before i q r) :
    before i p r := by
  induction i using WellFoundedLT.induction generalizing p q r with
  | ind i ih =>
    rw [before_iff] at l m ⊢
    intro j ji h hp s t v w
    have pq : before j p q := (before_iff _ _ _).mpr (fun a aj => l a (aj.trans ji))
    have hq := ih j ji hp pq
    obtain ⟨k,kh,z,u⟩ := (value_table q j).1 h
    have vs := (value_table p j).2.1 h k _ kh v
    have wt := (value_table r j).2.1 h k _ kh w
    exact (l j ji k (ih j ji kh hp) s z vs u).trans (m j ji k (ih j ji kh hq) z t u wt)

def fill (i : W) (x : Hist i) : Raw :=
  fun j => if h : j < i then x ⟨j,h⟩ else emptyCode j

theorem filled (i : W) (x : Hist i) : restrict i (fill i x) = x := by
  funext j
  have l : j.val < i := j.property
  simp [restrict,fill,l]

theorem all_names (F : W → Raw → Word → Prop) (hf : ∀ i, Table (before i) (F i)) :
    ∃ p : Raw, ∀ i h s, F i h s → value p i h s := by
  classical
  let p : Raw := fun i => (decode i).symm (fun x => F i (fill i x))
  have eq (i : W) : readCode i (p i) = F i := by
    funext h s
    simp only [readCode,p,Equiv.apply_symm_apply]
    exact propext ⟨(hf i).2.1 _ _ s (before_same (filled i _).symm),
      (hf i).2.1 _ _ s (before_same (filled i _))⟩
  refine ⟨p,?_⟩
  intro i h s v
  simp only [value,interpret,eq,if_pos (hf i)]
  exact v

scoped instance rawOrder : Preorder Raw where
  le q p := ∀ i, before i q p
  le_refl p i := before_refl i p
  le_trans _ _ _ l m i := before_trans i (l i) (m i)

def actual : FullCohen Raw where
  pre := before
  val := value
  refl := before_refl
  trans := fun i {_ _ _} => before_trans i
  name := value_table
  compare := before_iff
  limit := fun _ _ => Iff.rfl
  realize := all_names

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set


/-- Close three countable sets simultaneously under a countable
family of operations on finite tuples. -/
theorem hull {X Y Z : Type} (x₀ : X) (y₀ : Y) (z₀ : Z)
    (F : X → Y → Z → Z → Set X) (G : X → Y → Z → Z → Set Y)
    (H : X → Y → Z → Z → Set Z)
    (f : ∀ x y z w, (F x y z w).Countable)
    (g : ∀ x y z w, (G x y z w).Countable)
    (h : ∀ x y z w, (H x y z w).Countable) :
    ∃ I : Set X, ∃ E : Set Y, ∃ L : Set Z,
      I.Countable ∧ E.Countable ∧ L.Countable ∧ x₀ ∈ I ∧ y₀ ∈ E ∧ z₀ ∈ L ∧
      ∀ x ∈ I, ∀ y ∈ E, ∀ z ∈ L, ∀ w ∈ L,
        F x y z w ⊆ I ∧ G x y z w ⊆ E ∧ H x y z w ⊆ L := by
  classical
  let U (S : Set (X × Y × Z)) := ((Prod.fst '' S) ×ˢ
    ((fun a => a.2.1) '' S) ×ˢ ((fun a => a.2.2) '' S) ×ˢ ((fun a => a.2.2) '' S))
  let steps (v : X × Y × Z × Z) := (insert x₀ (F v.1 v.2.1 v.2.2.1 v.2.2.2)) ×ˢ
    (insert y₀ (G v.1 v.2.1 v.2.2.1 v.2.2.2)) ×ˢ (insert z₀ (H v.1 v.2.1 v.2.2.1 v.2.2.2))
  let grow (S : Set (X × Y × Z)) := S ∪ ⋃ v ∈ U S, steps v
  let S : ℕ → Set (X × Y × Z) := Nat.rec {(x₀,y₀,z₀)} (fun _ => grow)
  have mono : Monotone S := monotone_nat_of_le_succ fun _ => subset_union_left
  have sz (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih =>
      have u : (U (S n)).Countable := (ih.image _).prod ((ih.image _).prod
        ((ih.image _).prod (ih.image _)))
      exact ih.union (u.biUnion fun v _ => (Set.Countable.insert _ (f _ _ _ _)).prod
        ((Set.Countable.insert _ (g _ _ _ _)).prod (Set.Countable.insert _ (h _ _ _ _))))
  let T := ⋃ n, S n
  have st : T.Countable := countable_iUnion sz
  have seed : (x₀,y₀,z₀) ∈ T := mem_iUnion.mpr ⟨0,mem_singleton _⟩
  refine ⟨_,_,_,st.image Prod.fst,st.image (fun a => a.2.1),st.image (fun a => a.2.2),
    ⟨_,seed,rfl⟩,⟨_,seed,rfl⟩,⟨_,seed,rfl⟩,?_⟩
  rintro x ⟨p,hp,rfl⟩ y ⟨q,hq,rfl⟩ z ⟨r,hr,rfl⟩ w ⟨s,hs,rfl⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hp
  obtain ⟨b,hb⟩ := mem_iUnion.mp hq
  obtain ⟨c,hc⟩ := mem_iUnion.mp hr
  obtain ⟨d,hd⟩ := mem_iUnion.mp hs
  let n := max (max a b) (max c d)
  let v := (p.1,q.2.1,r.2.2,s.2.2)
  have hv : v ∈ U (S n) :=
    ⟨⟨p,mono ((le_max_left a b).trans (le_max_left _ _)) ha,rfl⟩,
     ⟨q,mono ((le_max_right a b).trans (le_max_left _ _)) hb,rfl⟩,
     ⟨r,mono ((le_max_left c d).trans (le_max_right _ _)) hc,rfl⟩,
     ⟨s,mono ((le_max_right c d).trans (le_max_right _ _)) hd,rfl⟩⟩
  have sub : steps v ⊆ T := fun t ht => mem_iUnion.mpr
    ⟨n+1,Or.inr (mem_iUnion₂.mpr ⟨v,hv,ht⟩)⟩
  exact ⟨fun x hx => ⟨(x,y₀,z₀),sub ⟨Or.inr hx,Or.inl rfl,Or.inl rfl⟩,rfl⟩,
    fun y hy => ⟨(x₀,y,z₀),sub ⟨Or.inl rfl,Or.inr hy,Or.inl rfl⟩,rfl⟩,
    fun z hz => ⟨(x₀,y₀,z),sub ⟨Or.inl rfl,Or.inl rfl,Or.inr hz⟩,rfl⟩⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


abbrev Short := (n : ℕ) × (Fin n → Bool)

def shorten (s : Word) : Short := ⟨s.1,fun i => s.2 i.val⟩

def expand (v : Short) : Word := (v.1,fun i => if h : i < v.1 then v.2 ⟨i,h⟩ else false)

theorem Longer.change {z : Word} (l : Longer s t) (e : shorten t = shorten z) :
    Longer s z := by
  have lengths : t.1 = z.1 := congrArg Sigma.fst e
  refine ⟨lengths ▸ l.1,?_⟩
  intro n hn
  have m : n < t.1 := hn.trans_eq lengths.symm
  have eq := congrArg (fun v => (expand v).2 n) e
  have aux (w : Word) (nw : n < w.1) : (expand (shorten w)).2 n = w.2 n :=
    dif_pos (show n < (shorten w).1 from nw)
  exact (l.2 n m).trans ((aux t m).symm.trans (eq.trans (aux z hn)))

theorem short_countable : Countable Short := by infer_instance

def Projection (C : FullCohen P) (i : W) (B : Set P) (h : P) :=
  ∃ p ∈ B, C.pre i h p

structure Selector (C : FullCohen P) (i : W) (B : Set P) where
  atHist : P → P → Prop
  stable : ∀ {h k p}, C.pre i k h → atHist h p → atHist k p
  unique : ∀ {h p q}, atHist h p → atHist h q → p = q
  good : ∀ {h p}, atHist h p → p ∈ B ∧ C.pre i h p
  dense : ∀ h, Projection C i B h → ∃ k, C.pre i k h ∧ ∃ p, atHist k p

theorem selector_exists (C : FullCohen P) (i : W) (B : Set P) :
    Nonempty (Selector C i B) := by
  classical
  let R (h p : P) := (p ∈ B ∧ C.pre i h p) ∨
    ∀ k, C.pre i k h → ¬ Projection C i B k
  have dense (h : P) : ∃ k, C.pre i k h ∧ ∃ p, R k p := by
    by_cases v : ∃ k, C.pre i k h ∧ Projection C i B k
    · obtain ⟨k,kh,p,hp,l⟩ := v
      exact ⟨k,kh,p,Or.inl ⟨hp,l⟩⟩
    · exact ⟨h,C.refl _ _,h,Or.inr (fun k kh t => v ⟨k,kh,t⟩)⟩
  have stable (h k p : P) (kh : C.pre i k h) (hp : R h p) : R k p := by
    rcases hp with ⟨m,n⟩|bad
    · exact Or.inl ⟨m,C.trans _ kh n⟩
    · exact Or.inr fun s sk => bad s (C.trans _ sk kh)
  obtain ⟨F,d,s,t,g⟩ := select_value C i R dense stable
  refine ⟨⟨fun h p => F h p ∧ p ∈ B ∧ C.pre i h p,
    fun {_ _ _} l z => ⟨s _ _ _ l z.1,z.2.1,C.trans _ l z.2.2⟩,
    fun {_ _ _} a b => t _ _ _ a.1 b.1,fun {_ _} v => v.2,?_⟩⟩
  rintro h ⟨q,hq,hq'⟩
  obtain ⟨k,kh,p,hp⟩ := d h
  refine ⟨k,kh,p,hp,?_⟩
  exact (g k p hp).resolve_right (fun bad => bad k (C.refl _ _) ⟨q,hq,C.trans _ kh hq'⟩)

def pickAt (C : FullCohen P) (i : W) (B : Set P) :=
  Classical.choice (selector_exists C i B)

def domAt (C : FullCohen P) (i : W) (B : Set P) := {h | ∃ p, (pickAt C i B).atHist h p}

def cone (C : FullCohen P) (i : W) (p : P) := {h | C.pre i h p}

def traceAt (C : FullCohen P) (i : W) (B : Set P) (h : P) (v : Short) :=
  {p ∈ B | C.pre i h p ∧ ∃ s, C.val p i h s ∧ shorten s = v}

def traces (C : FullCohen P) (i : W) (B : Set P) (v : Short) :=
  {h | (traceAt C i B h v).Nonempty}

def decideAt (C : FullCohen P) (i : W) (B : Set P) :=
  {p | Projection C i B p ∨ ∀ q ∈ B, ¬ Together C i p q}

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


theorem has_first : ∃ o : W, ∀ i, o ≤ i := by
  obtain ⟨o,_,m⟩ := wellFounded_lt.has_min (univ : Set W) univ_nonempty
  exact ⟨o,fun i => le_of_not_gt (m i (mem_univ _))⟩

def first : W := has_first.choose

theorem first_le (i : W) : first ≤ i := has_first.choose_spec i

def lowImage (C : FullCohen P) (i : W) (B : Set P) (p : P) := {q ∈ B | C.pre i p q}

/-- Only the indicated closure operations are needed from a countable model. -/
structure Model (C : FullCohen P) where
  cut : W
  pts : Set P
  sets : Set (Set P)
  small : pts.Countable
  few : sets.Countable
  init : first < cut
  next : ∀ i < cut, succ i < cut
  witness : ∀ {B}, B ∈ sets → B.Nonempty → ∃ p ∈ pts, p ∈ B
  inter : ∀ {B D}, B ∈ sets → D ∈ sets → B ∩ D ∈ sets
  lower : ∀ {p}, p ∈ pts → Iic p ∈ sets
  one : ∀ {p}, p ∈ pts → {p} ∈ sets
  proj : ∀ {i p}, i < cut → p ∈ pts → cone C i p ∈ sets
  domain : ∀ {i B}, i < cut → B ∈ sets → domAt C i B ∈ sets
  chosen : ∀ {i B p}, i < cut → B ∈ sets → p ∈ pts →
    {q | (pickAt C i B).atHist p q} ∈ sets
  preimage : ∀ {i B p}, i < cut → B ∈ sets → p ∈ pts → lowImage C i B p ∈ sets
  decisions : ∀ {i B}, i < cut → B ∈ sets → decideAt C i B ∈ sets
  traces_in : ∀ {i B}, i < cut → B ∈ sets → ∀ v, traces C i B v ∈ sets
  trace_in : ∀ {i B p}, i < cut → B ∈ sets → p ∈ pts → ∀ v, traceAt C i B p v ∈ sets

def tests (C : FullCohen P) (H : W → Set P) (D : ℕ → Set P)
    (i : W) (p : P) (B A : Set P) : Set (Set P) :=
  {B ∩ A,Iic p,{p},cone C i p,domAt C i B,{q | (pickAt C i B).atHist p q},
    lowImage C i B p,decideAt C i B,H i} ∪
  range D ∪ range (traces C i B) ∪ range (traceAt C i B p)

theorem tests_small (C : FullCohen P) (H : W → Set P) (D : ℕ → Set P)
    (i : W) (p : P) (B A : Set P) : (tests C H D i p B A).Countable := by
  unfold tests
  refine (((Set.Countable.union ?_ (countable_range _)).union
    (countable_range _)).union (countable_range _))
  repeat' first | apply Set.Countable.insert | apply countable_singleton

theorem cutoff {I : Set W} (h : I.Countable) (down : ∀ i ∈ I, Iic i ⊆ I) :
    ∃ b, ∀ i, i ∈ I ↔ i < b := by
  obtain ⟨w,hw⟩ := boundW h
  obtain ⟨b,bh,min⟩ := wellFounded_lt.has_min {b | ∀ i ∈ I, i < b} ⟨w,hw⟩
  refine ⟨b,fun i => ⟨bh i,fun l => ?_⟩⟩
  by_contra bad
  exact min i (fun j hj => lt_of_not_ge (fun ij => bad (down j hj ij))) l

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}


theorem make_model (C : FullCohen P) (H : W → Set P) (D : ℕ → Set P)
    (x : P) (a : W) (u : P → W) :
    ∃ M : Model C, x ∈ M.pts ∧ a < M.cut ∧ (∀ p ∈ M.pts, u p < M.cut) ∧
      (∀ i < M.cut, H i ∈ M.sets) ∧ (∀ n, D n ∈ M.sets) := by
  classical
  let w (B : Set P) := if h : B.Nonempty then h.choose else x
  obtain ⟨I,E,L,si,se,sl,ha,hx,all,h⟩ := hull a x univ
    (fun i p _ _ => insert (u p) (Iic (succ i)))
    (fun _ _ B _ => {w B}) (tests C H D)
    (fun i p _ _ => Set.Countable.insert _ (count_closed _))
    (fun _ _ _ _ => countable_singleton _) (tests_small _ _ _)
  have down (i : W) (hi : i ∈ I) : Iic (succ i) ⊆ I :=
    fun _ ht => (h i hi x hx _ all _ all).1 (Or.inr ht)
  obtain ⟨b,hb⟩ := cutoff si (fun i hi j l => down i hi (show j ≤ succ i from (show j ≤ i from l).trans (le_succ i)))
  have init : first < b := (first_le a).trans_lt ((hb a).mp ha)
  have next (i : W) (hi : i < b) : succ i < b :=
    (hb _).mp (down i ((hb _).mpr hi) (mem_Iic.mpr le_rfl))
  have small (p : P) (hp : p ∈ E) : u p < b :=
    (hb _).mp ((h _ ha p hp _ all _ all).1 (Or.inl rfl))
  have wit {B : Set P} (m : B ∈ L) (n : B.Nonempty) : ∃ p ∈ E, p ∈ B := by
    refine ⟨w B,(h _ ha _ hx B m _ all).2.1 (mem_singleton _),?_⟩
    simp only [w,dif_pos n]
    exact n.choose_spec
  have rules (i : W) (hi : i < b) (p : P) (hp : p ∈ E) (B : Set P) (m : B ∈ L)
      (A : Set P) (l : A ∈ L) := (h i ((hb _).mpr hi) p hp B m A l).2.2
  simp only [tests,union_subset_iff,insert_subset_iff,singleton_subset_iff,
    range_subset_iff] at rules
  let M : Model C :=
    { cut := b, pts := E, sets := L, small := se, few := sl, init := init, next := next,
      witness := wit
      inter := fun {_ _} m n => (rules _ init _ hx _ m _ n).1.1.1.1
      lower := fun {_} p => (rules _ init _ p _ all _ all).1.1.1.2.1
      one := fun {_} p => (rules _ init _ p _ all _ all).1.1.1.2.2.1
      proj := fun {_ _} i p => (rules _ i _ p _ all _ all).1.1.1.2.2.2.1
      domain := fun {_ _} i m => (rules _ i _ hx _ m _ all).1.1.1.2.2.2.2.1
      chosen := fun {_ _ _} i m p => (rules _ i _ p _ m _ all).1.1.1.2.2.2.2.2.1
      preimage := fun {_ _ _} i m p => (rules _ i _ p _ m _ all).1.1.1.2.2.2.2.2.2.1
      decisions := fun {_ _} i m => (rules _ i _ hx _ m _ all).1.1.1.2.2.2.2.2.2.2.1
      traces_in := fun {_ _} i m => (rules _ i _ hx _ m _ all).1.2
      trace_in := fun {_ _ _} i m p => (rules _ i _ p _ m _ all).2 }
  exact ⟨M,hx,(hb _).mp ha,small,
    fun i hi => (rules i hi _ hx _ all _ all).1.1.1.2.2.2.2.2.2.2.2,
    (rules _ init _ hx _ all _ all).1.1.2⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}


/-- Below q every accessible projection from the model has a dense set
of witnesses inside the model. -/
def Master (M : Model C) (i : W) (q : P) :=
  ∀ B ∈ M.sets, ∀ h, C.pre i h q → Projection C i B h →
    ∃ k, C.pre i k h ∧ ∃ p ∈ M.pts, p ∈ B ∧ C.pre i k p

theorem Master.mono (m : Master M i q) (pq : C.pre i p q) :
    Master M i p := fun B hb h hp => m B hb h (C.trans _ hp pq)

theorem pre_first (C : FullCohen P) (q p : P) : C.pre first q p := by
  rw [C.compare]
  exact fun j hj => ((first_le j).not_gt hj).elim

theorem master_first (M : Model C) (p : P) : Master M first p := by
  rintro B b h _ ⟨z,hz,_⟩
  obtain ⟨x,hx,k⟩ := M.witness b ⟨z,hz⟩
  exact ⟨h,C.refl _ _,x,hx,k,pre_first _ _ _⟩

theorem step_pre (d : C.pre i q p)
    (f : ∀ h, C.pre i h q → ∀ s t, C.val q i h s → C.val p i h t → Longer s t) :
    C.pre (succ i) q p := by
  rw [C.compare]
  intro j l
  rcases (le_of_lt_succ l).eq_or_lt with rfl|lt
  · exact f
  · exact (C.compare _ _ _).mp d j lt

theorem Longer.refl (s : Word) : Longer s s := ⟨le_rfl,fun _ _ => rfl⟩

theorem Master.step (m : Master M i q) (small : i < M.cut) : Master M (succ i) q := by
  rintro B b h hq ⟨z,hz,l⟩
  obtain ⟨k,kh,s,t,vs,vt⟩ := readTwo C i h z h
  have len := (C.compare _ _ _).mp l i (lt_succ i) k kh _ _ vs vt
  have kz := C.trans _ kh (shrink (le_succ _) l)
  have hk : k ∈ traces C i B (shorten t) := ⟨z,hz,kz,t,vt,rfl⟩
  obtain ⟨y,yk,d,hd,td,yd⟩ := m _ (M.traces_in small b (shorten t)) k
    (C.trans _ kh (shrink (le_succ _) hq)) ⟨k,hk,C.refl _ _⟩
  obtain ⟨r,hr,br,dr,w,vw,eq⟩ := M.witness (M.trace_in small b hd (shorten t)) td
  obtain ⟨u,uh,uy,atI⟩ := overwrite (C.trans _ yk kh) (downward yk vs) (Longer.refl _)
  refine ⟨u,toPre _ _ uh,r,hr,br,step_pre (C.trans _ uy (C.trans _ yd dr)) ?_⟩
  intro x xu v a vv va
  rw [same vv (atI x),same va (downward (C.trans _ xu (C.trans _ uy yd)) vw)]
  exact len.change eq.symm

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}


theorem Longer.of_compatible
    (d : ∀ w, Longer w s → ∃ z, Longer z w ∧ Longer z t) : Longer s t := by
  have len : t.1 ≤ s.1 := by
    by_contra! e
    let w : Word := (s.1+1,fun n => if n = s.1 then !(t.2 n) else s.2 n)
    obtain ⟨z,l,r⟩ := d w ⟨Nat.le_succ _,fun n h => if_neg h.ne⟩
    have bad := (l.2 _ (Nat.lt_succ_self s.1)).symm.trans (r.2 _ e)
    simp [w] at bad
  obtain ⟨z,l,r⟩ := d _ (Longer.refl s)
  exact ⟨len,fun n h => (l.2 _ (h.trans_le len)).symm.trans (r.2 _ h)⟩

theorem pre_of_dense (d : ∀ x, C.pre i x p → ∃ y, C.pre i y x ∧ C.pre i y q) :
    C.pre i p q := by
  rw [C.compare]
  intro j ji h hp s t vs vt
  apply Longer.of_compatible
  intro w long
  obtain ⟨r,rp,rh,atJ⟩ := overwrite hp vs long
  obtain ⟨y,yr,yq⟩ := d r (toPre _ _ rp)
  obtain ⟨k,ky,z,vz⟩ := readName C j y y
  have kh := C.trans _ ky (C.trans _ (shrink ji.le yr) rh)
  exact ⟨z,(C.compare _ _ _).mp yr j ji _ ky _ _ vz (atJ k),
    (C.compare _ _ _).mp yq j ji _ ky _ _ vz (downward kh vt)⟩

def Along (C : FullCohen P) (i : W) (q : P) (A : P → P → Prop) :=
  ∀ h r, C.pre i h q → A h r → C.pre i h r

/-- A name at i for a condition, decided on a dense set of histories
below q by witnesses in the model. Each choice agrees with the history. -/
structure Plan (M : Model C) (i : W) (q : P) (A : P → P → Prop) : Prop where
  stable : ∀ {h k r}, C.pre i k h → A h r → A k r
  unique : ∀ {h p r}, A h p → A h r → p = r
  dense : ∀ h, C.pre i h q → ∃ k, C.pre i k h ∧
    ∃ z ∈ M.pts, C.pre i k z ∧ ∃ r ∈ M.pts, A z r
  along : Along C i q A

def Refines (A B : P → P → Prop) :=
  ∀ h r, B h r → ∃ p, A h p ∧ r ≤ p

theorem Refines.refl (A : P → P → Prop) : Refines A A :=
  fun _ _ h => ⟨_,h,le_rfl⟩

theorem Refines.trans {A B D : P → P → Prop} (ab : Refines A B) (bd : Refines B D) :
    Refines A D := by
  intro h r dr
  obtain ⟨s,bs,rs⟩ := bd _ _ dr
  obtain ⟨p,ap,sp⟩ := ab _ _ bs
  exact ⟨p,ap,rs.trans sp⟩

variable {A F : P → P → Prop}

theorem Plan.earlier {z : P} (old : Plan M i p A) (new : Plan M j q F) (ij : i ≤ j)
    (ref : Refines A F) (hq : C.pre j h q) (az : A h z) : C.pre j h z := by
  apply pre_of_dense
  intro x xh
  obtain ⟨y,yx,d,_,yd,r,_,fr⟩ := new.dense x (C.trans _ xh hq)
  have f := new.stable yd fr
  obtain ⟨u,au,ru⟩ := ref _ _ f
  have e := old.unique au (old.stable (shrink ij (C.trans _ yx xh)) az)
  subst u
  exact ⟨y,yx,C.trans _ (new.along _ _ (C.trans _ yx (C.trans _ xh hq)) f)
    (toPre _ _ ru)⟩

theorem Plan.lift (old : Plan M i p A) (ij : i ≤ j) (hi : i < M.cut)
    (qp : C.pre i q p) (master : Master M j q) (along : Along C j q A) :
    Plan M j q A := by
  refine ⟨fun {_ _ _} l => old.stable (shrink ij l),old.unique,?_,along⟩
  intro h hq
  obtain ⟨k,kh,z,hz,kz,r,hr,a⟩ := old.dense h (C.trans _ (shrink ij hq) qp)
  obtain ⟨y,hy,yk⟩ := splice kh
  have yz := C.trans _ yk kz
  obtain ⟨t,ty,d,hd,dz,td⟩ := master _ (M.proj hi hz) y
    (C.trans _ (toPre _ _ hy.1) hq) ⟨y,yz,C.refl _ _⟩
  exact ⟨t,C.trans _ ty (toPre _ _ hy.1),d,hd,td,r,hr,old.stable dz a⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}


def Possible (C : FullCohen P) (i : W) (A : P → P → Prop) (B : Set P) :=
  ∀ h p, A h p → C.pre i h p → ∃ r ∈ B, r ≤ p ∧ C.pre i r h

def InSet (A : P → P → Prop) (B : Set P) := ∀ h p, A h p → p ∈ B

theorem Plan.refine (d : Plan M i q A) (hi : i < M.cut) (m : Master M i q)
    (b : B ∈ M.sets) (poss : Possible C i A B) :
    ∃ F, Plan M i q F ∧ Refines A F ∧ InSet F B := by
  let G (r : P) := pickAt C i (B ∩ Iic r)
  let F (h p : P) := ∃ r, A h r ∧ (G r).atHist h p
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rintro h k p l ⟨r,ar,g⟩
    exact ⟨r,d.stable l ar,(G r).stable l g⟩
  · rintro h p t ⟨r,ar,g⟩ ⟨z,az,g'⟩
    obtain rfl := d.unique ar az
    exact (G r).unique g g'
  · intro h hq
    obtain ⟨k,kh,z,hz,kz,r,hr,ar⟩ := d.dense h hq
    have a := d.stable kz ar
    obtain ⟨t,bt,tr,tk⟩ := poss k r a (d.along _ _ (C.trans _ kh hq) a)
    obtain ⟨y,yt,p,gp⟩ := (G r).dense t ⟨t,⟨bt,tr⟩,C.refl _ _⟩
    have yk := C.trans _ yt tk
    have yh := C.trans _ yk kh
    have b' := M.inter b (M.lower hr)
    have cls := M.inter (M.proj hi hz) (M.domain hi b')
    obtain ⟨w,wy,l,hl,⟨lz,⟨v,hv⟩⟩,wl⟩ := m _ cls y (C.trans _ yh hq)
      ⟨y,⟨C.trans _ yk kz,⟨p,gp⟩⟩,C.refl _ _⟩
    obtain ⟨s,hs,gs⟩ := M.witness (M.chosen hi b' hl) ⟨v,hv⟩
    exact ⟨w,C.trans _ wy yh,l,hl,wl,s,hs,r,d.stable lz ar,gs⟩
  · rintro h p _ ⟨r,_,g⟩
    exact ((G r).good g).2
  · rintro h p ⟨r,ar,g⟩
    exact ⟨r,ar,((G r).good g).1.2⟩
  · rintro h p ⟨r,_,g⟩
    exact ((G r).good g).1.1

theorem possible_dense (C : FullCohen P) (i : W) (A : P → P → Prop)
    (dense : ∀ p, ∃ r ∈ B, r ≤ p) : Possible C i A B := by
  intro h p _ hp
  obtain ⟨q,hq,qh⟩ := splice hp
  obtain ⟨r,hr,rq⟩ := dense q
  exact ⟨r,hr,rq.trans hq.1,C.trans _ (toPre _ _ rq) qh⟩

theorem decision_dense (C : FullCohen P) (i : W) (B : Set P) (p : P) :
    ∃ r ∈ decideAt C i B, r ≤ p := by
  by_cases b : ∀ q ∈ B, ¬ Together C i p q
  · exact ⟨p,Or.inr b,le_rfl⟩
  push Not at b
  obtain ⟨q,bq,h,hp,hq⟩ := b
  obtain ⟨r,hr,rh⟩ := splice hp
  exact ⟨r,Or.inl ⟨q,bq,C.trans _ rh hq⟩,hr.1⟩

def fixedChoice (p : P) (_ z : P) := z = p

theorem init_plan (h : p ∈ M.pts) : Plan M first p (fixedChoice p) :=
  ⟨fun {_ _ _} _ e => e,fun {_ _ _} u v => Eq.trans u (Eq.symm v),
    fun k _ => ⟨k,C.refl _ _,p,h,pre_first _ _ _,p,h,rfl⟩,fun _ _ _ _ => pre_first _ _ _⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}


def Basis (C : FullCohen P) (H : W → Set P) :=
  ∀ i h, ∃ k ∈ H i, C.pre i k h

def Recorded (C : FullCohen P) (H : W → Set P) (E : Set P) (i : W) (q : P) :=
  ∀ j < i, ∀ h, C.pre j h q → ∃ k, C.pre j k h ∧
    ∃ z ∈ E, z ∈ H j ∧ C.pre j k z ∧ ∃ s, C.val q j z s

def Good (M : Model C) (H : W → Set P) (i : W) (q : P) :=
  Master M i q ∧ Recorded C H M.pts i q

def EquivAt (C : FullCohen P) (i : W) (p q : P) :=
  C.pre i p q ∧ C.pre i q p

theorem EquivAt.refl (C : FullCohen P) (i : W) (p : P) : EquivAt C i p p :=
  ⟨C.refl _ _,C.refl _ _⟩

theorem EquivAt.trans (l : EquivAt C i p q) (r : EquivAt C i q h) : EquivAt C i p h :=
  ⟨C.trans _ l.1 r.1,C.trans _ r.2 l.2⟩

theorem EquivAt.down (e : EquivAt C j p q) (l : i ≤ j) : EquivAt C i p q :=
  ⟨shrink l e.1,shrink l e.2⟩

theorem equiv_of_names (e : ∀ j < i, ∀ h s, C.val p j h s → C.val q j h s) :
    EquivAt C i p q := by
  constructor
  · rw [C.compare]
    intro j ji h _ s t vs vt
    rw [same vt (e j ji h s vs)]
    exact Longer.refl _
  · rw [C.compare]
    intro j ji h _ s t vs vt
    rw [same vs (e j ji h t vt)]
    exact Longer.refl _

theorem first_good (M : Model C) (H : W → Set P) (p : P) : Good M H first p :=
  ⟨master_first _ _,fun j hj => ((first_le j).not_gt hj).elim⟩

/-- Install the string of the chosen condition at the next coordinate. -/
theorem install (d : Plan M i p A) :
    ∃ q, (∀ j < i, ∀ h s, C.val p j h s → C.val q j h s) ∧
      ∀ h r, A h r → ∀ s, C.val r i h s → C.val q i h s := by
  classical
  let F (h : P) (s : Word) := (∃ r, A h r ∧ C.val r i h s) ∨
    ((∀ k, C.pre i k h → ∀ r, ¬ A k r) ∧ s = emptyWord)
  have table : Table (C.pre i) F := by
    refine ⟨?_,?_,?_⟩
    · intro h
      by_cases b : ∃ k, C.pre i k h ∧ ∃ r, A k r
      · obtain ⟨k,kh,r,ar⟩ := b
        obtain ⟨l,lk,s,v⟩ := readName C i r k
        exact ⟨l,C.trans _ lk kh,s,Or.inl ⟨r,d.stable lk ar,v⟩⟩
      · exact ⟨h,C.refl _ _,_,Or.inr ⟨fun k kh r ar => b ⟨k,kh,r,ar⟩,rfl⟩⟩
    · rintro h k s kh (⟨r,ar,v⟩|⟨bad,rfl⟩)
      · exact Or.inl ⟨r,d.stable kh ar,downward kh v⟩
      · exact Or.inr ⟨fun l lk => bad _ (C.trans _ lk kh),rfl⟩
    · rintro h s t (⟨r,ar,v⟩|⟨bad,rfl⟩) (⟨q,aq,w⟩|⟨bad',rfl⟩)
      · obtain rfl := d.unique ar aq
        exact same v w
      · exact (bad' _ (C.refl _ _) _ ar).elim
      · exact (bad _ (C.refl _ _) _ aq).elim
      · rfl
  let G (j : W) := if j = i then F else C.val p j
  have ok (j : W) : Table (C.pre j) (G j) := by
    by_cases b : j = i
    · subst j
      simp only [G,if_pos rfl]
      exact table
    · simp only [G,if_neg b]
      exact C.name _ _
  obtain ⟨q,hq⟩ := C.realize G ok
  refine ⟨q,?_,?_⟩
  · intro j ji h s v
    apply hq
    simp only [G,if_neg ji.ne]
    exact v
  · intro h r ar s v
    apply hq
    simp only [G,if_pos rfl]
    exact Or.inl ⟨r,ar,v⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}


def CanExtend (M : Model C) (H : W → Set P) (j : W) :=
  ∀ i ≤ j, ∀ p A, Good M H i p → Plan M i p A →
    ∃ q, EquivAt C i p q ∧ Good M H j q ∧ Plan M j q A

theorem copy_step (m : Master M i p) (d : Plan M i p A)
    (hi : i < M.cut) (basis : Basis C H) (book : H i ∈ M.sets)
    (e : C.pre i h p) (atI : ∀ h r, A h r → ∀ s, C.val r i h s → C.val q i h s) :
    ∃ k, C.pre i k h ∧ ∃ z ∈ M.pts, z ∈ H i ∧ C.pre i k z ∧ ∃ s, C.val q i z s := by
  obtain ⟨k,kh,z,hz,kz,r,hr,ar⟩ := d.dense h e
  have kr := d.along k r (C.trans _ kh e) (d.stable kz ar)
  obtain ⟨l,lk,t,v⟩ := readName C i r k
  obtain ⟨b,hb,bl⟩ := basis i l
  have bk := C.trans _ bl lk
  have bh := C.trans _ bk kh
  have test := M.inter book (M.inter (M.proj hi hz) (M.traces_in hi (M.one hr) (shorten t)))
  have tr : b ∈ traces C i {r} (shorten t) :=
    ⟨r,mem_singleton _,C.trans _ bk kr,t,downward bl v,rfl⟩
  obtain ⟨w,wb,y,hy,⟨by',yz,r',er,_,s,vy,_⟩,wy⟩ :=
    m _ test b (C.trans _ bh e) ⟨b,⟨hb,C.trans _ bk kz,tr⟩,C.refl _ _⟩
  have eq : r' = r := er
  subst r'
  exact ⟨w,C.trans _ wb bh,y,hy,by',wy,s,atI _ _ (d.stable yz ar) _ vy⟩

theorem step_extend (hi : i < M.cut) (basis : Basis C H) (book : H i ∈ M.sets)
    (good : Good M H i p) (d : Plan M i p A) :
    ∃ q, EquivAt C i p q ∧ Good M H (succ i) q ∧ Plan M (succ i) q A := by
  obtain ⟨q,early,atI⟩ := install d
  have eq := equiv_of_names early
  have master := (good.1.mono eq.2).step hi
  refine ⟨q,eq,⟨master,?_⟩,d.lift (le_succ _) hi eq.2 master ?_⟩
  · intro j l h hq
    rcases (le_of_lt_succ l).eq_or_lt with rfl|ji
    · exact copy_step good.1 d hi basis book (C.trans _ hq eq.2) atI
    · obtain ⟨k,kh,z,hz,b,kz,s,v⟩ := good.2 j ji h (C.trans _ hq (shrink ji.le eq.2))
      exact ⟨k,kh,z,hz,b,kz,s,early _ ji _ _ v⟩
  · intro h r hq ar
    have hp := C.trans _ (shrink (le_succ _) hq) eq.2
    apply step_pre (d.along _ _ hp ar)
    intro k kh s t v w
    exact (C.compare _ _ _).mp hq _ (lt_succ _) _ kh _ _ v (atI _ _ (d.stable kh ar) _ w)

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}

variable {T : Set P} {a : W} {D : ℕ → Set P}


def Supply (M : Model C) (T : Set P) (a : W) (D : ℕ → Set P) :=
  ∀ n, D n ∈ M.sets ∧ D n ⊆ T ∧
    ∀ i < a, ∀ h p, p ∈ T → C.pre i h p → ∃ r ∈ D n, r ≤ p ∧ C.pre i r h

structure Stage (M : Model C) (H : W → Set P) (T : Set P) (a : W) where
  height : W
  pt : P
  choice : P → P → Prop
  lt : height < a
  good : Good M H height pt
  plan : Plan M height pt choice
  inside : InSet choice T

def Continues (v w : Stage M H T a) :=
  v.height ≤ w.height ∧ EquivAt C v.height v.pt w.pt ∧ Refines v.choice w.choice

theorem Continues.refl (v : Stage M H T a) : Continues v v :=
  ⟨le_rfl,EquivAt.refl _ _ _,Refines.refl _⟩

theorem Continues.trans {v w z : Stage M H T a} (h : Continues v w) (k : Continues w z) :
    Continues v z :=
  ⟨h.1.trans k.1,h.2.1.trans (k.2.1.down h.1),h.2.2.trans k.2.2⟩

theorem run_stages (lim : ∀ j < a, succ j < a) (cut : a ≤ M.cut)
    (extend : ∀ j < a, CanExtend M H j) (supply : Supply M T a D)
    (v : Stage M H T a) :
    ∃ f : ℕ → Stage M H T a, f 0 = v ∧
      (∀ n m, n ≤ m → Continues (f n) (f m)) ∧
      (∀ j < a, ∃ n, j < (f n).height) ∧ ∀ n, InSet (f (n+1)).choice (D n) := by
  classical
  obtain ⟨u,hu⟩ := (count_past a).exists_eq_range ⟨v.height,v.lt⟩
  have step (n : ℕ) (s : Stage M H T a) :
      ∃ t, Continues s t ∧ u n < t.height ∧ InSet t.choice (D n) := by
    have un : u n ∈ Iio a := hu.symm ▸ mem_range_self n
    let j := max s.height (succ (u n))
    have ja : j < a := max_lt s.lt (lim _ un)
    obtain ⟨b,sub,sup⟩ := supply n
    obtain ⟨F,d,ref,inD⟩ := s.plan.refine (s.lt.trans_le cut) s.good.1 b
      (fun h p hp => sup s.height s.lt h p (s.inside _ _ hp))
    obtain ⟨q,eq,good,d'⟩ := extend _ ja _ (le_max_left _ _) s.pt F s.good d
    exact ⟨⟨j,q,F,ja,good,d',fun h p l => sub (inD h p l)⟩,
      ⟨le_max_left _ _,eq,ref⟩,(lt_succ _).trans_le (le_max_right _ _),inD⟩
  choose next hn using step
  let f : ℕ → Stage M H T a := Nat.rec v next
  refine ⟨f,rfl,?_,?_,fun n => (hn n (f n)).2.2⟩
  · intro n m l
    induction m,l using Nat.le_induction with
    | base => exact Continues.refl _
    | succ m _ ih => exact ih.trans (hn m (f m)).1
  · intro j ja
    have h : j ∈ range u := hu ▸ (show j ∈ Iio a from ja)
    obtain ⟨n,rfl⟩ := h
    exact ⟨n+1,(hn n (f n)).2.1⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}

variable {T : Set P} {a : W} {D : ℕ → Set P}


theorem EquivAt.symm (e : EquivAt C i p q) : EquivAt C i q p := ⟨e.2,e.1⟩

theorem from_chain (f : ℕ → Stage M H T a) (ch : ∀ n m, n ≤ m → Continues (f n) (f m))
    (cof : ∀ j < a, ∃ n, j < (f n).height) :
    ∃ q, (∀ n, EquivAt C (f n).height (f n).pt q) ∧ Recorded C H M.pts a q := by
  classical
  choose g hg using cof
  let u (j : W) := if h : j < a then g j h else 0
  have hi (j : W) (ja : j < a) : j < (f (u j)).height := by
    simp only [u,dif_pos ja]
    exact hg _ _
  obtain ⟨q,hq⟩ := C.realize (fun j => C.val (f (u j)).pt j)
    (fun _ => C.name _ _)
  have link (n m : ℕ) (j : W) (jn : j < (f n).height) (jm : j < (f m).height) :
      EquivAt C (succ j) (f n).pt (f m).pt := by
    rcases le_total n m with nm|mn
    · exact (ch n m nm).2.1.down (succ_le_of_lt jn)
    · exact ((ch m n mn).2.1.down (succ_le_of_lt jm)).symm
  have agree (i : W) (n : ℕ) (l : i ≤ (f n).height) : EquivAt C i (f n).pt q := by
    induction i using WellFoundedLT.induction generalizing n with
    | ind i ih =>
      constructor
      · rw [C.compare]
        intro j ji h hn s t vs vt
        have jn := ji.trans_le l
        have jm := hi j (jn.trans (f n).lt)
        obtain ⟨k,kh,w,v⟩ := readName C j (f (u j)).pt h
        rw [same (downward kh vt) (hq j k w v)]
        exact (C.compare _ _ _).mp (link n (u j) j jn jm).1 j (lt_succ _)
          k (C.trans _ kh hn) _ _ (downward kh vs) v
      · rw [C.compare]
        intro j ji h he s t vs vt
        have jn := ji.trans_le l
        have jm := hi j (jn.trans (f n).lt)
        have hm := C.trans _ he (ih j ji (u j) jm.le).2
        obtain ⟨k,kh,w,v⟩ := readName C j (f (u j)).pt h
        rw [same (downward kh vs) (hq j k w v)]
        exact (C.compare _ _ _).mp (link n (u j) j jn jm).2 j (lt_succ _)
          k (C.trans _ kh hm) _ _ v (downward kh vt)
  refine ⟨q,fun n => agree _ n le_rfl,?_⟩
  intro j ja h l
  have jm := hi j ja
  have hm := C.trans _ l (agree j (u j) jm.le).2
  obtain ⟨k,kh,z,hz,y,kz,w,v⟩ := (f (u j)).good.2 j jm h hm
  exact ⟨k,kh,z,hz,y,kz,w,hq _ _ _ v⟩

theorem along_chain (f : ℕ → Stage M H T a) (ch : ∀ n m, n ≤ m → Continues (f n) (f m))
    (cof : ∀ j < a, ∃ n, j < (f n).height) (eq : ∀ n, EquivAt C (f n).height (f n).pt q)
    (n : ℕ) : Along C a q (f n).choice := by
  intro h r hq hr
  rw [C.compare]
  intro j ja
  obtain ⟨l,jl⟩ := cof j ja
  let m := max n l
  have nm := ch n m (le_max_left n l)
  have jm := jl.trans_le (ch l m (le_max_right n l)).1
  have hm := C.trans _ (shrink (f m).lt.le hq) (eq m).2
  have hmr := (f n).plan.earlier (f m).plan nm.1 nm.2.2 hm hr
  exact (C.compare _ _ _).mp hmr j jm

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}

variable {T : Set P} {a : W} {D : ℕ → Set P}


def MeetsAll (M : Model C) (a : W) (q : P) (D : ℕ → Set P) :=
  ∀ n h, C.pre a h q → ∃ k, C.pre a k h ∧ ∃ r ∈ M.pts, r ∈ D n ∧ C.pre a k r

theorem fusion (lim : ∀ j < a, succ j < a) (cut : a ≤ M.cut)
    (extend : ∀ j < a, CanExtend M H j) (supply : Supply M T a D)
    (ia : i < a) (good : Good M H i p) (plan : Plan M i p A) (inside : InSet A T) :
    ∃ q, EquivAt C i p q ∧ Recorded C H M.pts a q ∧ Along C a q A ∧ MeetsAll M a q D := by
  let v : Stage M H T a := ⟨i,p,A,ia,good,plan,inside⟩
  obtain ⟨f,zero,ch,cof,hd⟩ := run_stages lim cut extend supply v
  obtain ⟨q,eq,recq⟩ := from_chain f ch cof
  have along := along_chain f ch cof eq
  have e0 := eq 0
  have a0 := along 0
  rw [zero] at e0 a0
  refine ⟨q,e0,recq,a0,?_⟩
  intro n h hq
  let s := f (n+1)
  have hs := C.trans _ (shrink s.lt.le hq) (eq (n+1)).2
  obtain ⟨k,kh,z,_,kz,r,hr,b⟩ := s.plan.dense h hs
  obtain ⟨l,hl,lk⟩ := splice kh
  have bl := s.plan.stable (C.trans _ lk kz) b
  have lh := toPre C a hl.1
  exact ⟨l,lh,r,hr,hd _ _ _ bl,along _ _ _ (C.trans _ lh hq) bl⟩

theorem limit_extension (lim : ∀ j < a, succ j < a) (cut : a < M.cut)
    (extend : ∀ j < a, CanExtend M H j) : CanExtend M H a := by
  intro i ia p A good plan
  rcases ia.eq_or_lt with rfl|lt
  · exact ⟨p,EquivAt.refl _ _ _,good,plan⟩
  obtain ⟨_,_,z,hz,_⟩ := plan.dense p (C.refl _ _)
  obtain ⟨B,hB⟩ := M.few.exists_eq_range ⟨_,M.one hz⟩
  let D (n : ℕ) := decideAt C a (B n)
  have supply : Supply M univ a D := by
    intro n
    have hn : B n ∈ M.sets := hB.symm ▸ mem_range_self n
    refine ⟨M.decisions cut hn,subset_univ _,?_⟩
    intro j _ h r _ l
    exact possible_dense C j (fixedChoice r) (decision_dense _ _ _) h r rfl l
  obtain ⟨q,eq,recq,along,meets⟩ := fusion lim cut.le extend supply lt good plan
    (fun _ _ _ => mem_univ _)
  have m : Master M a q := by
    rintro S s h hq ⟨r,hr,l⟩
    obtain ⟨n,rfl⟩ := (show S ∈ range B by rw [← hB]; exact s)
    obtain ⟨k,kh,z,hz,d,kz⟩ := meets n h hq
    have pr : Projection C a (B n) z :=
      Or.resolve_right d (fun bad => bad r hr ⟨k,kz,C.trans _ kh l⟩)
    obtain ⟨p',hp',b',zp'⟩ := M.witness (M.preimage cut s hz) pr
    exact ⟨k,kh,p',hp',b',C.trans _ kz zp'⟩
  exact ⟨q,eq,⟨m,recq⟩,plan.lift lt.le (lt.trans cut) eq.2 m along⟩

theorem can_extend (M : Model C) (H : W → Set P) (basis : Basis C H)
    (book : ∀ i < M.cut, H i ∈ M.sets) (a : W) (cut : a < M.cut) : CanExtend M H a := by
  induction a using SuccOrder.limitRecOn with
  | isMin a m =>
    intro i l p A good plan
    obtain rfl := le_antisymm l (m l)
    exact ⟨p,EquivAt.refl _ _ _,good,plan⟩
  | succ a _ ih =>
    intro i l p A good plan
    rcases l.eq_or_lt with rfl|lt
    · exact ⟨p,EquivAt.refl _ _ _,good,plan⟩
    have ac := (lt_succ a).trans cut
    have ia := le_of_lt_succ lt
    obtain ⟨q,e,g,d⟩ := ih ac i ia p A good plan
    obtain ⟨r,f,h,t⟩ := step_extend ac basis (book a ac) g d
    exact ⟨r,e.trans (f.down ia),h,t⟩
  | isSuccLimit a ha ih =>
    exact limit_extension (fun _ hj => ha.succ_lt hj) cut
      (fun _ hj => ih _ hj (hj.trans cut))

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}

variable {T : Set P} {a : W} {D : ℕ → Set P}


theorem eventually_same (C : FullCohen P) (p : P) :
    ∃ u : P → W, ∀ q ∈ Tail C p, ∀ r ≤ p, ∀ a, u q ≤ a → C.pre a r q → r ≤ q := by
  classical
  let u (q : P) := if h : q ∈ Tail C p then h.2.choose else first
  refine ⟨u,?_⟩
  intro q hq r rp a l rq
  simp only [u,dif_pos hq] at l
  rw [ord_iff C]
  intro j k kr s t v w
  rcases lt_or_ge j a with ja|ja
  · exact (C.compare _ _ _).mp rq j ja k kr s t v w
  · obtain ⟨z,zk,b,vb⟩ := readName C j p k
    rw [hq.2.choose_spec j (l.trans ja) z t b (downward zk w) vb]
    exact (ord_iff C _ _).mp rp j z (C.trans _ zk kr) _ _ (downward zk v) vb

/-- Countably many open requirements in the bounded-change forcing can
be met below a common countable ordinal. No preservation theorem is assumed. -/
theorem tail_bound (C : FullCohen P) (p : P) : Bounding (Tail C p) := by
  classical
  intro D low dense x hx
  let B (n : ℕ) := {r ∈ Tail C p | ∃ i, r ∈ D n i}
  let H (_ : W) := (univ : Set P)
  have basis : Basis C H := fun j h => ⟨h,mem_univ _,C.refl _ _⟩
  obtain ⟨u,stable⟩ := eventually_same C p
  obtain ⟨M,hx',i0,cut,book,tests⟩ := make_model C H B x first u
  have supply : Supply M (Tail C p) M.cut B := by
    intro n
    refine ⟨tests n,fun _ e => e.1,?_⟩
    intro i _ h r hr l
    obtain ⟨y,hy,yh⟩ := splice l
    obtain ⟨z,hz,zy,e⟩ := dense n y (tail_trans hr hy)
    exact ⟨z,⟨hz,e⟩,zy.trans hy.1,C.trans _ (toPre _ _ zy) yh⟩
  have start : InSet (fixedChoice x) (Tail C p) := by
    rintro _ r (rfl : r = x)
    exact hx
  obtain ⟨y,_,_,along,meets⟩ := fusion M.next le_rfl (can_extend M H basis book)
    supply i0 (first_good M H x) (init_plan hx') start
  have yx := along y x (C.refl _ _) rfl
  obtain ⟨q,hq,qy⟩ := splice yx
  let f (t : ↥M.pts × ℕ) :=
    if h : t.1.val ∈ B t.2 then h.2.choose else first
  have : Countable M.pts := M.small.to_subtype
  obtain ⟨b,hb⟩ := boundW (countable_range f)
  refine ⟨q,tail_trans hx hq,hq.1,b,?_⟩
  intro n r hr rq
  obtain ⟨k,kr,d,hd,bd,kd⟩ := meets n r (C.trans _ (toPre _ _ rq) qy)
  obtain ⟨t,ht,tk⟩ := splice kr
  have tp := tail_trans hr ht
  have td := stable d bd.1 t tp.1 M.cut (cut d hd).le (C.trans _ tk kd)
  have bound := hb _ (mem_range_self (f := f) (⟨d,hd⟩,n))
  dsimp only [f] at bound
  rw [dif_pos bd] at bound
  exact ⟨t,tp,ht.1,bd.2.choose,bound,low n _ td bd.2.choose_spec⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}


theorem word_size (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : #Word ≤ ℵ₁ := by
  apply prod_bound aleph0_lt_aleph_one.le (mk_nat.le.trans aleph0_lt_aleph_one.le)
  rw [mk_arrow,lift_id,lift_id,mk_bool,mk_nat,two_power_aleph0,ch]

theorem count_families {X : Type} (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (sz : #X ≤ ℵ₁) : #{S : Set X | S.Countable} ≤ ℵ₁ := by
  have sub : {S : Set X | S.Countable} ⊆ insert ∅ (range (fun f : ℕ → X => range f)) := by
    intro S h
    rcases eq_empty_or_nonempty S with rfl|h'
    · exact Or.inl rfl
    · obtain ⟨f,e⟩ := Set.Countable.exists_eq_range h h'
      exact Or.inr ⟨f,e.symm⟩
  refine (mk_le_mk_of_subset sub).trans (mk_insert_le.trans
    (add_le_of_le aleph0_lt_aleph_one.le (mk_range_le.trans ?_)
    (one_le_aleph0.trans aleph0_lt_aleph_one.le)))
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  refine (power_le_power_right (sz.trans ch.ge)).trans ?_
  rw [continuum_power_aleph0,ch]

abbrev Entry {P : Type} (U : Set P) := W × ↥U × Word

theorem entry_size {X : Type} (ch : (𝔠 : Cardinal.{0}) = ℵ₁) {U : Set X}
    (sz : #U ≤ ℵ₁) : #(Entry U) ≤ ℵ₁ :=
  prod_bound aleph0_lt_aleph_one.le sizeW.le
    (prod_bound aleph0_lt_aleph_one.le sz (word_size ch))

/-- A record of dense decisions about the coordinates on J. -/
def Describes (C : FullCohen P) (J : Set W) (q : P) {U : Set P} (S : Set (Entry U)) :=
  (∀ z ∈ S, C.val q z.1 z.2.1.val z.2.2) ∧
  ∀ j ∈ J, ∀ h, C.pre j h q → ∃ k, C.pre j k h ∧
    ∃ z : U, C.pre j k z.val ∧ ∃ s, (j,z,s) ∈ S

theorem from_description {J : Set W} {U : Set P} {S : Set (Entry U)}
    (d : Describes C J q S) (e : Describes C J p S) (sub : Iio i ⊆ J) : C.pre i q p := by
  rw [C.compare]
  intro j ji h hq s t vs vt
  obtain ⟨k,kh,z,kz,w,v⟩ := d.2 j (sub ji) h hq
  have l : s = w := same (downward kh vs) (downward kz (d.1 _ v))
  have r : t = w := same (downward kh vt) (downward kz (e.1 _ v))
  rw [l,r]
  exact Longer.refl _

theorem describe_countable {E U : Set P} (small : E.Countable) (e : Recorded C H E i q)
    (sub : ∀ j < i, H j ⊆ U) :
    ∃ S : Set (Entry U), S.Countable ∧ Describes C (Iio i) q S := by
  let S : Set (Entry U) := {z | z.1 < i ∧ z.2.1.val ∈ E ∧ C.val q z.1 z.2.1.val z.2.2}
  let g (v : S) : ↥(Iio i) × ↥E := (⟨v.val.1,v.property.1⟩,⟨v.val.2.1.val,v.property.2.1⟩)
  have inj : Function.Injective g := by
    rintro ⟨⟨j,⟨x,hx⟩,s⟩,_,_,v⟩ ⟨⟨l,⟨y,hy⟩,t⟩,_,_,w⟩ eq
    have je : j = l := congrArg (fun a => a.1.val) eq
    have xy : x = y := congrArg (fun a => a.2.val) eq
    subst l
    subst y
    have st : s = t := same v w
    subst t
    rfl
  have : Countable (Iio i) := (count_past i).to_subtype
  have : Countable E := small.to_subtype
  have card := (mk_le_of_injective inj).trans (mk_le_aleph0_iff.mpr inferInstance)
  refine ⟨S,le_aleph0_iff_set_countable.mp card,fun _ h => h.2.2,?_⟩
  intro j ji h hq
  obtain ⟨k,kh,z,hz,b,kz,s,v⟩ := e j ji h hq
  exact ⟨k,kh,⟨z,sub j ji b⟩,kz,s,ji,hz,v⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

variable {P : Type} [Preorder P] {C : FullCohen P} {p q r h k : P} {i j : W} {s t : Word}

variable {M : Model C} {B : Set P}

variable {A F : P → P → Prop}

variable {H : W → Set P}


theorem get_records (C : FullCohen P) (H : W → Set P) (basis : Basis C H)
    (i : W) (p : P) : ∃ q, C.pre i q p ∧ ∃ E, E.Countable ∧ Recorded C H E i q := by
  obtain ⟨M,hp,hi,_,book,_⟩ := make_model C H (fun _ => univ) p i (fun _ => first)
  obtain ⟨q,_,h,d⟩ := can_extend M H basis book i hi first (first_le i) p (fixedChoice p)
    (first_good _ _ _) (init_plan hp)
  exact ⟨q,d.along q p (C.refl _ _) rfl,M.pts,M.small,h.2⟩

theorem choose_rep [Nonempty P] (C : FullCohen P) (J : Set W) {U : Set P}
    (A : Set (Set (Entry U))) : ∃ R : Set P, #R ≤ #A ∧
      ∀ S ∈ A, ∀ p, Describes C J p S → ∃ q ∈ R, Describes C J q S := by
  classical
  let f (s : A) :=
    if h : ∃ p, Describes C J p s.val then h.choose else Classical.arbitrary P
  refine ⟨range f,mk_range_le,?_⟩
  intro S hs p d
  have h : ∃ q, Describes C J q S := ⟨p,d⟩
  refine ⟨f ⟨S,hs⟩,mem_range_self _,?_⟩
  simp only [f,dif_pos h]
  exact h.choose_spec

theorem prefix_dense [Nonempty P] (C : FullCohen P) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (i : W) : ∃ A : Set P, #A ≤ ℵ₁ ∧ ∀ h, ∃ k ∈ A, C.pre i k h := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have prev (j : W) : ∃ A : Set P, (j < i → #A ≤ ℵ₁) ∧ ∀ h, ∃ k ∈ A, C.pre j k h := by
      by_cases ji : j < i
      · obtain ⟨A,s,d⟩ := ih j ji
        exact ⟨A,fun _ => s,d⟩
      exact ⟨univ,fun l => (ji l).elim,fun h => ⟨h,mem_univ _,C.refl _ _⟩⟩
    choose H s d using prev
    let U := ⋃ j ∈ Iio i, H j
    have bound : #U ≤ ℵ₁ := (mk_biUnion_le H (Iio i)).trans
      (mul_le_of_le aleph0_lt_aleph_one.le
        ((count_past i).le_aleph0.trans aleph0_lt_aleph_one.le)
        (ciSup_le' (fun j => s _ j.property)))
    obtain ⟨R,sz,rep⟩ := choose_rep C (Iio i) {S : Set (Entry U) | S.Countable}
    refine ⟨R,sz.trans (count_families ch (entry_size ch bound)),?_⟩
    intro p
    obtain ⟨q,qp,E,sm,r⟩ := get_records C H d i p
    have sub (j : W) (l : j < i) : H j ⊆ U := fun _ h => mem_iUnion₂.mpr ⟨j,l,h⟩
    obtain ⟨S,cs,e⟩ := describe_countable sm r sub
    obtain ⟨z,hz,desc⟩ := rep S cs q e
    exact ⟨z,hz,C.trans _ (from_description desc e (Subset.refl _)) qp⟩

theorem full_density [Nonempty P] (C : FullCohen P) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (gch : (2 : Cardinal.{0}) ^ ℵ₁ = succ ℵ₁) :
    ∃ R : Set P, #R ≤ succ ℵ₁ ∧ ∀ p, ∃ q ∈ R, q ≤ p := by
  classical
  choose H s d using prefix_dense C ch
  let U := ⋃ j, H j
  have bound : #U ≤ ℵ₁ := (mk_iUnion_le H).trans
    (mul_le_of_le aleph0_lt_aleph_one.le sizeW.le (ciSup_le' s))
  obtain ⟨R,sz,rep⟩ := choose_rep C univ (univ : Set (Set (Entry U)))
  rw [mk_univ,mk_set] at sz
  refine ⟨R,sz.trans ((power_le_power_left two_ne_zero
    (entry_size ch bound)).trans gch.le),?_⟩
  intro p
  let S : Set (Entry U) := {z | C.val p z.1 z.2.1.val z.2.2}
  have desc : Describes C univ p S := by
    refine ⟨fun _ m => m,?_⟩
    intro j _ h _
    obtain ⟨k,kh,s,v⟩ := readName C j p h
    obtain ⟨r,hr,rk⟩ := d j k
    exact ⟨r,C.trans _ rk kh,⟨r,mem_iUnion.mpr ⟨j,hr⟩⟩,C.refl _ _,s,downward rk v⟩
  obtain ⟨q,hq,e⟩ := rep S (mem_univ S) p desc
  exact ⟨q,hq,(C.limit _ _).mpr fun _ => from_description e desc (subset_univ _)⟩

end OMA.S_mo_79917
end

noncomputable section
namespace OMA.S_mo_79917

open Cardinal Order Set

theorem misses_part {P : Type} [Preorder P] [Nonempty P] (C : FullCohen P)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (g : (2 : Cardinal.{0}) ^ ℵ₁ = succ ℵ₁)
    (c : W → W) : ∃ y, ¬ Survives P {i | c i = y} := by
  classical
  by_contra! ss
  choose A wide anti mx using wide_antichain C
  obtain ⟨R,sz,dense⟩ := full_density C ch g
  exact collapse sz dense A anti mx (many ss (tail_bound C) A wide mx) (bounded (ss first))

end OMA.S_mo_79917
end

open OMA.S_mo_79917 Cardinal Order Set

theorem OMA.solution : type_of% @OMA.S_mo_79917.main := by
  intro ch g
  have : Nonempty Raw := ⟨emptyCode⟩
  refine ⟨Raw,rawOrder,this,⟨actual⟩,?_,fun c _ => misses_part actual ch g c⟩
  intro ss
  obtain ⟨c,hc⟩ := partition
  obtain ⟨y,bad⟩ := misses_part actual ch g c
  exact bad (ss _ (hc y))
