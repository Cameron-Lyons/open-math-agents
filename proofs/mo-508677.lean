import OMAStatements.S_mo_508677

/-!
For every index x, work with the same collection of functions evaluating
to conditions at x. These include constant choices for the countable
lists, choices of decisions, and pointwise choices of common extensions.
The latter depend only on the values of the two inputs and a slot in
omega one. Hence they preserve constancy on any set of indices.

After thinning, all comparisons and decisions transfer to one index z.
At each finite step maintain large sets of indices with different forced
outcomes. First take a lower bound and choose a single countable list
above the coordinates used in all steps. Only now follow a path through
these sets, avoiding one member of the list at each step. The pointwise
common extensions let us carry this out by actual descending conditions
at z. A second lower bound contradicts the choice of list.
-/

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

theorem sizeW : #W = ℵ₁ := mk_ord_toType _
theorem large : ℵ₁ < mu := by
  change ℵ_ (1 : Ordinal.{0}) < ℵ_ (ℵ₁ : Cardinal.{0}).ord
  rw [aleph_lt_aleph]
  exact Ordinal.one_lt_omega0.trans (by rw [← ord_aleph0]; exact ord_lt_ord.mpr aleph0_lt_aleph_one)

theorem infMu : ℵ₀ < mu := aleph0_lt_aleph_one.trans large

theorem GCH.small (g : GCH) {c : Cardinal.{0}} (l : c < mu) : 2 ^ c < mu := by
  have aux : IsSuccLimit mu := isNormal_aleph.map_isSuccLimit
    (isSuccLimit_ord aleph0_lt_aleph_one.le)
  apply lt_of_le_of_lt (power_le_power_left (two_ne_zero : (2 : Cardinal.{0}) ≠ 0)
    (le_max_left c ℵ₀))
  rw [g _ (le_max_right _ _)]
  exact aux.succ_lt (max_lt l infMu)

scoped instance : IsRegularCardinalOrder W :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, isRegular_aleph_one.cof_ord]⟩

scoped instance : Nonempty W :=
  Cardinal.mk_ne_zero_iff.mp (aleph0_pos.trans (aleph0_lt_aleph_one.trans_eq sizeW.symm)).ne'

theorem boundW {s : Set W} (h : s.Countable) : ∃ a, ∀ x ∈ s, x < a := by
  apply not_isCofinal_iff.mp
  intro hc
  have l := cof_le hc
  rw [cof_eq_cardinalMk,sizeW] at l
  exact aleph0_lt_aleph_one.not_ge (l.trans h.le_aleph0)

theorem family_bound {X I : Type} {c : Cardinal.{0}} (inf : ℵ₀ ≤ c)
    (si : #I ≤ c) {A : I → Set X} (h : ∀ i, #(A i) ≤ c) : #(⋃ i, A i) ≤ c :=
  (mk_iUnion_le _).trans (mul_le_of_le inf si (ciSup_le' h))

theorem prod_bound {X Y : Type} {c : Cardinal.{0}} (inf : ℵ₀ ≤ c)
    (h : #X ≤ c) (k : #Y ≤ c) : #(X × Y) ≤ c := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_le_of_le inf h k

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] [Nonempty P] {E : X → P → W → ℕ → Prop}


def Compatible (p q : P) := ∃ r, r ≤ p ∧ r ≤ q

omit [Nonempty P] in
theorem Compatible.symm {p q : P} (e : Compatible p q) : Compatible q p :=
  let ⟨r,h,k⟩ := e
  ⟨r,k,h⟩

theorem small_selection (cc : ChainCondition P) (B : P → Prop) :
    ∃ a : W → P, ∀ p, B p → ∃ j, B (a j) ∧ Compatible p (a j) := by
  classical
  let S := {A : Set P | (∀ p ∈ A, B p) ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compatible p q}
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
  have max (p : P) (hp : B p) : ∃ q ∈ A, Compatible p q := by
    by_contra! bad
    have mem : insert p A ∈ S := by
      constructor
      · rintro q (rfl|hq)
        · exact hp
        · exact good.1 _ hq
      · rintro u (rfl|hu) v (rfl|hv) ne k
        · exact ne rfl
        · exact bad _ hv k
        · exact bad _ hu k.symm
        · exact good.2 u hu v hv ne k
    have m : p ∈ A := h.2 mem (subset_insert p A) (mem_insert _ _)
    exact bad p m ⟨p,le_rfl,le_rfl⟩
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((cc A good.2).trans sizeW.ge)
  let a : W → P := fun i => if hi : ∃ q, e q = i then hi.choose.val else Classical.arbitrary P
  refine ⟨a,?_⟩
  intro p hp
  obtain ⟨q,hq,k⟩ := max p hp
  let t : A := ⟨q,hq⟩
  have hx : ∃ v, e v = e t := ⟨t,rfl⟩
  have eq : a (e t) = q := by
    simp only [a,dif_pos hx]
    exact congrArg Subtype.val (e.injective hx.choose_spec)
  exact ⟨e t,eq.symm ▸ good.1 q hq,eq.symm ▸ k⟩

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {A : Type}

theorem small_union {s t : Set A} (h : #s ≤ ℵ₁) (k : #t ≤ ℵ₁) : #↥(s ∪ t) ≤ ℵ₁ :=
  (mk_union_le _ _).trans (add_le_of_le aleph0_lt_aleph_one.le h k)

theorem close_family (B : Set A) (h : #B ≤ ℵ₁) (op : A → A → W → A) :
    ∃ F : Set A, #F ≤ ℵ₁ ∧ B ⊆ F ∧ ∀ a ∈ F, ∀ b ∈ F, ∀ i, op a b i ∈ F := by
  let next := fun S : Set A =>
    S ∪ range (fun t : ↥S × ↥S × W => op t.1.val t.2.1.val t.2.2)
  let f : ℕ → Set A := Nat.rec B (fun _ => next)
  have m : Monotone f := monotone_nat_of_le_succ fun _ => subset_union_left
  have sz (n) : #↥(f n) ≤ ℵ₁ := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have inf := aleph0_lt_aleph_one.le
      exact small_union ih (mk_range_le.trans (prod_bound inf ih
        (prod_bound inf ih sizeW.le)))
  refine ⟨⋃ n, f n,family_bound aleph0_lt_aleph_one.le
    (mk_nat.le.trans aleph0_lt_aleph_one.le) sz,subset_iUnion f 0,?_⟩
  intro a ha b hb i
  obtain ⟨j,hj⟩ := mem_iUnion.mp ha
  obtain ⟨k,hk⟩ := mem_iUnion.mp hb
  have x := m (le_max_left j k) hj
  have y := m (le_max_right j k) hk
  exact mem_iUnion.mpr ⟨max j k + 1,Or.inr ⟨(⟨a,x⟩,⟨b,y⟩,i),rfl⟩⟩

theorem many_fiber {X Y : Type} (h : mu < #X) (k : #Y ≤ mu) (f : X → Y) :
    ∃ y, mu < #{x : X | f x = y} := by
  by_contra! fail
  have l := family_bound (A := fun y => {x : X | f x = y}) infMu.le k fail
  have sub : (univ : Set X) ⊆ ⋃ y, {x : X | f x = y} :=
    fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩
  exact h.not_ge (mk_univ.ge.trans ((mk_le_mk_of_subset sub).trans l))

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] {E : X → P → W → ℕ → Prop}


structure DecisionFamily (E : X → P → W → ℕ → Prop) where
  F : Set (X → P)
  size : #F ≤ ℵ₁
  level : ∀ p d, ∃ a, (fun _ : X => a) ∈ F ∧ ListsAt E d a ∧ Compatible p a
  bit : ∀ x p i, ∃ u ∈ F, Compatible p (u x) ∧ ∃ k, E x (u x) i k
  join : ∀ u ∈ F, ∀ v ∈ F, ∀ x p, p ≤ u x → p ≤ v x →
    ∃ w ∈ F, w x ≤ u x ∧ w x ≤ v x ∧ Compatible p (w x) ∧
      ∀ y, u y = u x → v y = v x → w y = w x

theorem family_exists [Nonempty P] (cc : ChainCondition P) (b : BranchNames E) :
    Nonempty (DecisionFamily E) := by
  classical
  choose a level using fun d => small_selection cc (ListsAt E d)
  choose f bit using fun (x : X) (i : W) => small_selection cc (fun p => ∃ k, E x p i k)
  choose c join using fun (u v : P) => small_selection cc (fun p => p ≤ u ∧ p ≤ v)
  let A := fun t : W × W => fun _ : X => a t.1 t.2
  let D := fun t : W × W => fun x : X => f x t.1 t.2
  let op := fun (u v : X → P) (j : W) x => c (u x) (v x) j
  have card : #(W × W) ≤ ℵ₁ := prod_bound aleph0_lt_aleph_one.le sizeW.le sizeW.le
  obtain ⟨F,sz,sub,closed⟩ := close_family (range A ∪ range D)
    (small_union (mk_range_le.trans card) (mk_range_le.trans card)) op
  refine ⟨⟨F,sz,?_,?_,?_⟩⟩
  · intro p d
    obtain ⟨q,hq,h⟩ := b.levels p d
    obtain ⟨j,hj,r,hr,l⟩ := level d q h
    exact ⟨a d j,sub (Or.inl ⟨(d,j),rfl⟩),hj,r,hr.trans hq,l⟩
  · intro x p i
    obtain ⟨q,hq,h⟩ := b.decide p x i
    obtain ⟨j,hj,r,hr,l⟩ := bit x i q h
    exact ⟨D (i,j),sub (Or.inr ⟨(i,j),rfl⟩),⟨r,hr.trans hq,l⟩,hj⟩
  · intro u hu v hv x p pu pv
    obtain ⟨j,hj,k⟩ := join (u x) (v x) p ⟨pu,pv⟩
    refine ⟨op u v j,closed u hu v hv j,hj.1,hj.2,k,?_⟩
    intro y eu ev
    simp only [op,eu,ev]

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] {E : X → P → W → ℕ → Prop}


namespace DecisionFamily
variable (M : DecisionFamily E)


def profile (x : X) : Set (M.F × M.F) × Set (M.F × W × ℕ) :=
  ({t | t.1.val x ≤ t.2.val x},{t | E x (t.1.val x) t.2.1 t.2.2})

def group (z : X) := {x | M.profile x = M.profile z}

theorem big_group (g : GCH) (h : mu < #X) : ∃ z, mu < #↥(M.group z) := by
  have inf := aleph0_lt_aleph_one.le
  have size : #(Set (M.F × M.F) × Set (M.F × W × ℕ)) ≤ mu := by
    apply prod_bound infMu.le
    · rw [mk_set]
      exact (g.small ((prod_bound inf M.size M.size).trans_lt large)).le
    · rw [mk_set]
      exact (g.small ((prod_bound inf M.size (prod_bound inf sizeW.le
        (mk_nat.le.trans inf))).trans_lt large)).le
  obtain ⟨y,hy⟩ := many_fiber h size M.profile
  have pos := (aleph0_pos.trans infMu).trans hy
  obtain ⟨⟨z,hz⟩⟩ := Cardinal.mk_ne_zero_iff.mp pos.ne'
  refine ⟨z,?_⟩
  unfold group
  rw [show M.profile z = y from hz]
  exact hy

theorem move_order {z x : X} (hx : x ∈ M.group z) {u v : X → P}
    (hu : u ∈ M.F) (hv : v ∈ M.F) (l : u x ≤ v x) : u z ≤ v z := by
  have m : (⟨u,hu⟩,⟨v,hv⟩) ∈ (M.profile x).1 := l
  rw [show M.profile x = M.profile z from hx] at m
  exact m

theorem move_bit {z x : X} (hx : x ∈ M.group z) {u : X → P}
    (hu : u ∈ M.F) {i k} (e : E x (u x) i k) : E z (u z) i k := by
  have m : (⟨u,hu⟩,i,k) ∈ (M.profile x).2 := e
  rw [show M.profile x = M.profile z from hx] at m
  exact m

end DecisionFamily

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] {E : X → P → W → ℕ → Prop}


def Huge (S : Set X) := mu < #S

namespace DecisionFamily

def Many (M : DecisionFamily E) (A : Set X) (x : X) :=
  x ∈ A ∧ ∀ u ∈ M.F, Huge {y ∈ A | u y = u x}

variable (M : DecisionFamily E)

theorem outside (sp : #P ≤ mu) {A : Set X} (h : Huge A) {S : Set X} (s : #S ≤ mu) :
    ∃ x, M.Many A x ∧ x ∉ S := by
  classical
  let Q := fun t : M.F × P => {y ∈ A | t.1.val y = t.2}
  let B := fun t => if #↥(Q t) ≤ mu then Q t else ∅
  have bound (t) : #↥(B t) ≤ mu := by
    unfold B
    split
    · assumption
    · exact countable_empty.le_aleph0.trans infMu.le
  have total : #↥(⋃ t, B t) ≤ mu := family_bound infMu.le
    (prod_bound infMu.le (M.size.trans large.le) sp) bound
  have sz := (mk_union_le S (⋃ t, B t)).trans (add_le_of_le infMu.le s total)
  obtain ⟨x,hx,out⟩ : ∃ x ∈ A, x ∉ (S ∪ ⋃ t, B t) := by
    by_contra! all
    exact h.not_ge ((mk_le_mk_of_subset (fun x hx => all x hx)).trans sz)
  refine ⟨x,⟨hx,?_⟩,fun m => out (Or.inl m)⟩
  intro u hu
  let t : M.F × P := (⟨u,hu⟩,u x)
  change mu < #↥(Q t)
  by_contra! bad
  apply out
  refine Or.inr (mem_iUnion.mpr ⟨t,?_⟩)
  rw [show B t = Q t from if_pos bad]
  exact ⟨hx,rfl⟩

theorem two (sp : #P ≤ mu) {A : Set X} (h : Huge A) :
    ∃ x y, M.Many A x ∧ M.Many A y ∧ x ≠ y := by
  obtain ⟨x,hx,_⟩ := M.outside sp h (S := ∅) (countable_empty.le_aleph0.trans infMu.le)
  obtain ⟨y,hy,n⟩ := M.outside sp h ((mk_singleton x).le.trans (one_lt_aleph0.le.trans infMu.le))
  exact ⟨x,y,hx,hy,fun e => n e.symm⟩

end DecisionFamily

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] {E : X → P → W → ℕ → Prop}


namespace DecisionFamily
variable (M : DecisionFamily E)


abbrev Front (X : Type) := Set (Set X)

def Valid (z : X) (S : Front X) := S.Finite ∧ ∀ A ∈ S, Huge A ∧ A ⊆ M.group z

def Move (z : X) (p : P) (J : Set W) (T : Front X) (A : Set X) (f : W → ℕ) : Prop :=
  ∃ B ∈ T, B ⊆ A ∧ ∃ i ∈ J, ∃ k ≠ f i, ∃ v ∈ M.F, E z (v z) i k ∧
    ∃ a, p ≤ a ∧ ∀ x ∈ B, v x = a

theorem move_mono {z : X} {p q : P} {I J : Set W} {S T : Front X}
    {A : Set X} {f : W → ℕ} (le : q ≤ p) (ij : I ⊆ J) (st : S ⊆ T)
    (h : M.Move z p I S A f) : M.Move z q J T A f := by
  obtain ⟨B,hB,sub,i,hi,k,hk,v,hv,e,a,l,w⟩ := h
  exact ⟨B,st hB,sub,i,ij hi,k,hk,v,hv,e,a,le.trans l,w⟩

theorem fork (b : BranchNames E) (sp : #P ≤ mu) (z : X)
    {A : Set X} (big : Huge A) (sub : A ⊆ M.group z) (p : P) :
    ∃ q ≤ p, ∃ i : W, ∃ T : Front X, M.Valid z T ∧ ∀ f, M.Move z q {i} T A f := by
  obtain ⟨x,y,hx,hy,ne⟩ := M.two sp big
  obtain ⟨s,hs,i,k,l,ek,el,diff⟩ := b.separate p x y ne
  obtain ⟨u,hu,⟨t,ht,tu⟩,m,em⟩ := M.bit x s i
  obtain ⟨v,hv,⟨q,hq,qv⟩,n,en⟩ := M.bit y t i
  have tu' := hq.trans tu
  have ts := hq.trans ht
  obtain rfl : k = m := b.unique x q i k m
    (b.persist _ _ _ _ _ ts ek) (b.persist _ _ _ _ _ tu' em)
  obtain rfl : l = n := b.unique y q i l n
    (b.persist _ _ _ _ _ ts el) (b.persist _ _ _ _ _ qv en)
  let B := {a ∈ A | u a = u x}
  let C := {a ∈ A | v a = v y}
  have bs : B ⊆ A := fun _ h => h.1
  have cs : C ⊆ A := fun _ h => h.1
  refine ⟨q,ts.trans hs,i,{B,C},⟨by simp,?_⟩,?_⟩
  · intro D hD
    simp only [mem_insert_iff,mem_singleton_iff] at hD
    rcases hD with rfl|rfl
    · exact ⟨hx.2 _ hu,bs.trans sub⟩
    · exact ⟨hy.2 _ hv,cs.trans sub⟩
  · intro f
    by_cases e : k = f i
    · exact ⟨C,by simp,cs,i,rfl,l,fun h => diff (e.trans h.symm),v,hv,
        M.move_bit (sub hy.1) hv en,v y,qv,fun _ h => h.2⟩
    · exact ⟨B,by simp,bs,i,rfl,k,e,u,hu,M.move_bit (sub hx.1) hu em,
        u x,tu',fun _ h => h.2⟩

end DecisionFamily

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] {E : X → P → W → ℕ → Prop}


namespace DecisionFamily
variable (M : DecisionFamily E)


theorem expand (b : BranchNames E) (sp : #P ≤ mu) (z : X)
    {S : Front X} (h : M.Valid z S) (p : P) :
    ∃ q ≤ p, ∃ J : Set W, J.Finite ∧ ∃ T : Front X, M.Valid z T ∧
      ∀ A ∈ S, ∀ f, M.Move z q J T A f := by
  obtain ⟨sf,hs⟩ := h
  induction S, sf using Set.Finite.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,∅,finite_empty,∅,by simp [Valid],by simp⟩
  | @insert A S _ _ ih =>
    have ha := hs A (mem_insert _ _)
    obtain ⟨q,hq,i,T,vt,mt⟩ := M.fork b sp z ha.1 ha.2 p
    obtain ⟨r,hr,J,hj,U,vu,mu'⟩ := ih q (fun B hb => hs B (Or.inr hb))
    refine ⟨r,hr.trans hq,insert i J,hj.insert i,T ∪ U,⟨vt.1.union vu.1,?_⟩,?_⟩
    · exact fun B hb => hb.elim (vt.2 B) (vu.2 B)
    · rintro B (rfl|hb) f
      · exact M.move_mono hr (singleton_subset_iff.mpr (mem_insert _ _))
          subset_union_left (mt f)
      · exact M.move_mono le_rfl (subset_insert _ _) subset_union_right (mu' B hb f)

structure Frame (z : X) where
  p : P
  S : Front X
  valid : M.Valid z S

theorem prepare [Nonempty P] (b : BranchNames E) (sp : #P ≤ mu)
    (cl : ClosedForcing P) (z : X) (big : Huge (M.group z)) :
    ∃ p d, ∃ S : ℕ → Front X, M.group z ∈ S 0 ∧ (∀ n, M.Valid z (S n)) ∧
      ∀ n, ∀ A ∈ S n, ∀ f, M.Move z p (Iio d) (S (n+1)) A f := by
  classical
  let a : M.Frame z := ⟨Classical.arbitrary P,{M.group z},
    finite_singleton _,by
      intro A ha
      obtain rfl := mem_singleton_iff.mp ha
      exact ⟨big,Subset.rfl⟩⟩
  have step (t : M.Frame z) : ∃ u : M.Frame z, ∃ J : Set W, J.Finite ∧ u.p ≤ t.p ∧
      ∀ A ∈ t.S, ∀ f, M.Move z u.p J u.S A f := by
    obtain ⟨q,hq,J,hj,T,vt,mt⟩ := M.expand b sp z t.valid t.p
    exact ⟨⟨q,T,vt⟩,J,hj,hq,mt⟩
  choose next j small le good using step
  let s : ℕ → M.Frame z := Nat.rec a (fun _ => next)
  have anti : Antitone (fun n => (s n).p) :=
    antitone_nat_of_succ_le fun n => le (s n)
  obtain ⟨p,hp⟩ := cl _ anti
  have count : (⋃ n, j (s n)).Countable :=
    countable_iUnion fun n => (small (s n)).countable
  obtain ⟨d,hd⟩ := boundW count
  refine ⟨p,d,fun n => (s n).S,mem_singleton _,fun n => (s n).valid,?_⟩
  intro n A ha f
  exact M.move_mono (hp (n+1)) (fun i hi => hd i (mem_iUnion.mpr ⟨n,hi⟩))
    Subset.rfl (good (s n) A ha f)

end DecisionFamily

end OMA.S_mo_508677
end

noncomputable section
namespace OMA.S_mo_508677

open Cardinal Order Set

variable {P X : Type} [PartialOrder P] {E : X → P → W → ℕ → Prop}


namespace DecisionFamily
variable (M : DecisionFamily E)


structure State (p : P) (S : Front X) where
  A : Set X
  mem : A ∈ S
  u : X → P
  member : u ∈ M.F
  possible : ∃ r ≤ p, ∃ a, r ≤ a ∧ ∀ x ∈ A, u x = a

theorem avoid (b : BranchNames E) {p : P} {S T : Front X} {z : X}
    {d : W} {f : W → ℕ} (vt : M.Valid z T)
    (move : ∀ A ∈ S, M.Move z p (Iio d) T A f) (s : M.State p S) :
    ∃ t : M.State p T, t.u z ≤ s.u z ∧
      ∃ i < d, ∃ k ≠ f i, E z (t.u z) i k := by
  obtain ⟨B,hB,sub,i,hi,k,ne,v,hv,e,a,pa,val⟩ := move s.A s.mem
  have pos := (aleph0_pos.trans infMu).trans (show mu < #B from (vt.2 B hB).1)
  obtain ⟨⟨x,hx⟩⟩ := Cardinal.mk_ne_zero_iff.mp pos.ne'
  have xz := (vt.2 B hB).2 hx
  obtain ⟨r,rp,c,rc,uval⟩ := s.possible
  have ru : r ≤ s.u x := (uval x (sub hx)).symm ▸ rc
  have rv : r ≤ v x := (val x hx).symm ▸ rp.trans pa
  obtain ⟨w,hw,wu,wv,⟨q,qr,qw⟩,eq⟩ := M.join s.u s.member v hv x r ru rv
  have possible : ∃ r' ≤ p, ∃ a', r' ≤ a' ∧ ∀ y ∈ B, w y = a' := by
    refine ⟨q,qr.trans rp,w x,qw,?_⟩
    intro y hy
    exact eq y ((uval y (sub hy)).trans (uval x (sub hx)).symm)
      ((val y hy).trans (val x hx).symm)
  exact ⟨⟨B,hB,w,hw,possible⟩,M.move_order xz hw s.member wu,
    i,hi,k,ne,b.persist _ _ _ _ _ (M.move_order xz hw hv wv) e⟩

theorem impossible [Nonempty P] (b : BranchNames E) (sp : #P ≤ mu)
    (cl : ClosedForcing P) (z : X) (big : Huge (M.group z)) : False := by
  classical
  obtain ⟨p,d,S,start,valid,moves⟩ := M.prepare b sp cl z big
  obtain ⟨a,ha,⟨L,covers⟩,r,rp,ra⟩ := M.level p d
  let first : M.State p (S 0) :=
    ⟨M.group z,start,fun _ => a,ha,r,rp,a,ra,fun _ _ => rfl⟩
  have step (n : ℕ) (s : M.State p (S n)) :
      ∃ t : M.State p (S (n+1)), t.u z ≤ s.u z ∧
        ∃ i < d, ∃ k ≠ L n i, E z (t.u z) i k :=
    M.avoid b (valid (n+1)) (fun A h => moves n A h (L n)) s
  choose next le disagree using step
  let t : ∀ n, M.State p (S n) := Nat.rec first next
  have anti : Antitone (fun n => (t n).u z) := antitone_nat_of_succ_le fun n => le n (t n)
  obtain ⟨q,hq⟩ := cl _ anti
  obtain ⟨n,ok⟩ := covers q (hq 0) z
  obtain ⟨i,hi,k,ne,hk⟩ := disagree n (t n)
  exact ne (ok i hi k (b.persist _ _ _ _ _ (hq (n+1)) hk)).symm

end DecisionFamily

end OMA.S_mo_508677
end

open OMA.S_mo_508677
open Cardinal Order Set

theorem OMA.solution : type_of% @OMA.S_mo_508677.main := by
  intro g P X _ _ sp cl cc E b
  by_contra! h
  obtain ⟨M⟩ := family_exists cc b
  obtain ⟨z,big⟩ := M.big_group g h
  exact M.impossible b sp cl z big
