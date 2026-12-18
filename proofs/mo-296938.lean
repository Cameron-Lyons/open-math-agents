import OMAStatements.S_mo_296938
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice

/-!
Organization of the proof

* Start with the stationary partition and closure of ground nodes.
* For the negative answer, advance and reach_all implement the single-step
  master construction followed by fusion. Distributivity of the finite
  prefixes makes countably many choices accessible at one history. This
  gives paths in arbitrary countable orders. The capture lemma reflects
  club shooting tests to such an order, giving strong_answer.
* For the positive answer, Guard keeps two disjoint sets. It saves finitely
  many points, and blocks a bounded set closed except possibly at one
  designated piece of S. Projecting finite products to countably many
  patterns at each bound gives the chain condition and finite_keeps.
* At the limit, Tests demands arbitrarily long visits to the protected
  sets in a fixed order. Any putative old node meeting all these tests
  yields an infinite strictly increasing sequence. Its supremum is in
  the node and one coordinate can forbid such visits there.
* The last part constructs a full support limit, relates it to the finite
  products, and proves the structural Tower and ProperSteps conditions
  for this example. In particular both answers use the same notion of
  history and the same old club shooting tree.
-/

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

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

theorem stationary_piece {T : Set W} (stat : Stationary T) (S : ℕ → Set W) (x : W)
    (cover : ∀ i > x, i ∈ T → ∃ n, i ∈ S n) : ∃ n, Stationary (S n) := by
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
  obtain ⟨i,it,h,cl⟩ := stat (max x b) g
  obtain ⟨n,hn⟩ := cover i (max_lt_iff.mp h).1 it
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

theorem partition {T : Set W} (stat : Stationary T) : ∃ c : W → ℕ, ∀ y, Stationary {i ∈ T | c i = y} := by
  classical
  choose e he using fun i => Set.countable_iff_exists_injective.mp (count_past i)
  let S (x : W) (n : ℕ) : Set W := {i ∈ T | ∃ h : x < i, e i ⟨x,h⟩ = n}
  choose f hf using fun x => stationary_piece stat (S x) x
    (fun i hi it => ⟨e i ⟨x,hi⟩,it,hi,rfl⟩)
  obtain ⟨n,hn⟩ := large_fiber f
  have l : #ℕ ≤ #W := by rw [mk_nat,sizeW]; exact aleph0_lt_aleph_one.le
  obtain ⟨t⟩ := (Cardinal.le_def _ _).mp (l.trans hn)
  let u (y : ℕ) := (t y).val
  let c (i : W) := if h : ∃ y, i ∈ S (u y) n then h.choose else 0
  refine ⟨c,?_⟩
  intro y a g
  obtain ⟨i,hi,b⟩ := hf (u y) a g
  have eq : f (u y) = n := (t y).property
  rw [eq] at hi
  refine ⟨i,⟨hi.1,?_⟩,b⟩
  have hx : ∃ y, i ∈ S (u y) n := ⟨y,hi⟩
  simp only [c,dif_pos hx]
  obtain ⟨l,hl⟩ := hx.choose_spec.2
  obtain ⟨r,hr⟩ := hi.2
  exact t.injective (Subtype.ext (congrArg (fun z : Iio i => z.val) (he i (hl.trans hr.symm))))


theorem above {S : Set W} (st : Stationary S) (i : W) : ∃ j ∈ S, i < j := by
  obtain ⟨j,h,l,_⟩ := st i id
  exact ⟨j,h,l⟩

theorem stationary_mono {S T : Set W} (st : Stationary S) (sub : S ⊆ T) :
    Stationary T := by
  intro a f
  obtain ⟨i,h,v⟩ := st a f
  exact ⟨i,sub h,v⟩

theorem near {δ : W} (lim : ∀ i < δ, succ i < δ) (i : W) (l : i < δ) :
    ∃ j, i < j ∧ j < δ := ⟨_,lt_succ _,lim i l⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}


theorem Ends.refl (t : Node S) : Ends t t := ⟨le_rfl,fun _ _ => Iff.rfl⟩

theorem Ends.trans (a : Ends v u) (b : Ends u t) : Ends v t :=
  ⟨b.1.trans a.1,fun i l => (a.2 i (l.trans b.1)).trans (b.2 i l)⟩

theorem Ends.subset (a : Ends u t) : t.pts ⊆ u.pts :=
  fun i hi => (a.2 i (t.upper i hi)).mpr hi

theorem append_top (t : Node S) (s : b ∈ S) (l : t.top < b) :
    ∃ u, Ends u t ∧ u.top = b := by
  have cl (j : W) (h : Acc (insert b t.pts) j) : j ∈ insert b t.pts := by
    rcases lt_trichotomy j b with jb|rfl|bj
    · refine Or.inr (t.closed j ⟨h.1,?_⟩)
      intro i ij
      obtain ⟨k,hk,ik,kj⟩ := h.2 i ij
      exact ⟨k,Or.resolve_left hk (kj.trans jb).ne,ik,kj⟩
    · exact Or.inl rfl
    · obtain ⟨k,hk,bk,_⟩ := h.2 _ bj
      rcases hk with rfl|hk
      · exact bk.false.elim
      · exact (bk.not_ge ((t.upper _ hk).trans l.le)).elim
  let u : Node S :=
    ⟨insert b t.pts,b,mem_insert _ _,fun k hk => by
      rcases hk with rfl|hk
      · exact le_rfl
      · exact (t.upper _ hk).trans l.le,
      insert_subset s t.sub,cl⟩
  refine ⟨u,⟨l.le,?_⟩,rfl⟩
  intro i hi
  exact ⟨fun h => Or.resolve_left h (hi.trans_lt l).ne,fun h => Or.inr h⟩

theorem extend_top (st : Stationary S) (t : Node S) (i : W) :
    ∃ u, Ends u t ∧ i < u.top := by
  obtain ⟨b,s,l⟩ := above st (max t.top i)
  obtain ⟨tb,ib⟩ := max_lt_iff.mp l
  obtain ⟨u,e,rfl⟩ := append_top t s tb
  exact ⟨u,e,ib⟩

theorem ends_le {f : ℕ → Node S} (chain : ∀ n, Ends (f (n+1)) (f n))
    {m n : ℕ} (l : m ≤ n) : Ends (f n) (f m) := by
  induction n,l using Nat.le_induction with
  | base => exact Ends.refl _
  | succ i _ ih => exact (chain i).trans ih

theorem cap_chain (s : δ ∈ S) (f : ℕ → Node S) (chain : ∀ n, Ends (f (n+1)) (f n))
    (small : ∀ n, (f n).top < δ) (cof : ∀ i < δ, ∃ n, i < (f n).top) :
    ∃ u, ∀ n, Ends u (f n) := by
  let A := insert δ (⋃ n, (f n).pts)
  have up (i : W) (h : i ∈ A) : i ≤ δ := by
    rcases h with rfl|m
    · exact le_rfl
    obtain ⟨n,h⟩ := mem_iUnion.mp m
    exact ((f n).upper _ h).trans (small n).le
  have sub : A ⊆ S := insert_subset s (iUnion_subset fun _ => (f _).sub)
  have eq (n : ℕ) (i : W) (l : i ≤ (f n).top) : i ∈ A ↔ i ∈ (f n).pts := by
    refine ⟨?_,fun h => Or.inr (mem_iUnion.mpr ⟨_,h⟩)⟩
    intro h
    obtain ⟨m,v⟩ := mem_iUnion.mp (Or.resolve_left h (l.trans_lt (small n)).ne)
    rcases le_total m n with mn|nm
    · exact (ends_le chain mn).subset v
    · exact ((ends_le chain nm).2 _ l).mp v
  have cl (j : W) (h : Acc A j) : j ∈ A := by
    rcases lt_trichotomy j δ with jd|rfl|dj
    · obtain ⟨n,jn⟩ := cof _ jd
      refine (eq _ _ jn.le).mpr ((f n).closed j ⟨h.1,?_⟩)
      intro i ij
      obtain ⟨k,hk,ik,kj⟩ := h.2 i ij
      exact ⟨k,(eq _ _ (kj.trans jn).le).mp hk,ik,kj⟩
    · exact Or.inl rfl
    · obtain ⟨k,hk,dk,_⟩ := h.2 _ dj
      exact (dk.not_ge (up _ hk)).elim
  exact ⟨⟨A,δ,Or.inl rfl,up,sub,cl⟩,fun n => ⟨(small n).le,eq n⟩⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {P : Type} [Preorder P] {T : Tower P} {E : Set P} {L : Set (Set P)}
  {n : ℕ} {p q r h k : P}


theorem pref (T : Tower P) (n : ℕ) (l : p ≤ q) : T.pre n p q := (T.limit _ _).mp l n

def Steps (T : Tower P) (E : Set P) (L : Set (Set P)) :=
  ∀ n h, Master T E L n h → ∀ d ∈ E, T.pre n h d →
    ∃ z, T.pre n h z ∧ T.pre n z h ∧ T.pre (n+1) z d ∧ Master T E L (n+1) z

theorem Master.mono (m : Master T E L n p) (qp : T.pre n q p) : Master T E L n q :=
  fun B b h hq => m B b h (T.trans _ hq qp)

/-- Below the master prefix, the rest of p is given locally by members of E. -/
def Ready (T : Tower P) (E : Set P) (L : Set (Set P)) (n : ℕ) (p : P) :=
  Master T E L n p ∧ ∀ h, T.pre n h p → ∃ k, T.pre n k h ∧
    ∃ d ∈ E, T.pre n k d ∧ ∀ z, T.pre n z k → z ≤ d → z ≤ p

def Reachable (T : Tower P) (E : Set P) (L : Set (Set P)) (n : ℕ) (D : P → Prop) :=
  ∀ h, Master T E L n h → ∀ d ∈ E, T.pre n h d →
    ∃ k, T.pre n k h ∧ ∃ e ∈ E, e ≤ d ∧ D e ∧ T.pre n k e

def Refined (T : Tower P) (E : Set P) (L : Set (Set P)) (n : ℕ) (D : P → Prop) (q : P) :=
  Master T E L (n+1) q ∧ ∃ e ∈ E, D e ∧ q ≤ e ∧
    ∀ z, T.pre (n+1) z q → z ≤ e → z ≤ q

theorem make_refinement {D : P → Prop} (step : Steps T E L)
    (a : Ready T E L n p) (d : Reachable T E L n D) (hp : T.pre n h p) :
    ∃ r ≤ p, Refined T E L n D r ∧ T.pre n r h := by
  obtain ⟨k,kh,b,hb,kb,l⟩ := a.2 h hp
  have m := a.1.mono (T.trans _ kh hp)
  obtain ⟨y,yk,e,he,eb,de,ye⟩ := d k m b hb kb
  obtain ⟨z,_,zy,ze,mz⟩ := step n y (m.mono yk) e he ye
  obtain ⟨r,re,rz,_,lift⟩ := T.splice _ _ _ ze
  have rk := T.trans _ (T.shrink (Nat.le_succ _) rz) (T.trans _ zy yk)
  exact ⟨r,l r rk (re.trans eb),⟨mz.mono rz,e,he,de,re,lift⟩,T.trans _ rk kh⟩

theorem advance {D : P → Prop} (step : Steps T E L) (a : Ready T E L n p)
    (d : Reachable T E L n D) :
    ∃ q ≤ p, T.pre n p q ∧ Ready T E L (n+1) q ∧
      ∀ z ≤ q, ∃ t ≤ z, ∃ e ∈ E, D e ∧ t ≤ e := by
  let A := {r | r ≤ p ∧ Refined T E L n D r}
  have dense (h : P) (hp : T.pre n h p) : ∃ r ∈ A, T.pre n r h := by
    obtain ⟨r,rp,b,rh⟩ := make_refinement step a d hp
    exact ⟨r,⟨rp,b⟩,rh⟩
  obtain ⟨q,qp,pq,mix⟩ := T.mix n p A (fun _ h => h.1) dense
  have split (h : P) (hq : T.pre (n+1) h q) :
      ∃ t, T.pre (n+1) t h ∧ t ≤ q ∧ ∃ r, Refined T E L n D r ∧ t ≤ r ∧
        ∀ z, T.pre n z t → z ≤ r → z ≤ q := by
    obtain ⟨v,vq,vh,_,_⟩ := T.splice _ _ _ hq
    obtain ⟨k,kv,r,hr,_,eq⟩ := mix v (pref T _ vq)
    obtain ⟨t,tv,tk,_,_⟩ := T.splice _ _ _ kv
    have tq := tv.trans vq
    exact ⟨t,T.trans _ (pref T _ tv) vh,tq,r,hr.2,(eq _ tk).mp tq,
      fun z zt => (eq z (T.trans _ zt tk)).mpr⟩
  refine ⟨q,qp,pq,⟨?_,?_⟩,?_⟩
  · rintro B b h hq ⟨y,by',hy⟩
    obtain ⟨t,th,_,r,m,tr,_⟩ := split h hq
    obtain ⟨k,kt,v⟩ := m.1 _ b _ (pref T _ tr) ⟨y,by',T.trans _ th hy⟩
    exact ⟨k,T.trans _ kt th,v⟩
  · intro h hq
    obtain ⟨t,th,_,r,⟨_,e,he,_,re,l⟩,tr,eq⟩ := split h hq
    refine ⟨t,th,e,he,pref T _ (tr.trans re),?_⟩
    intro z zt ze
    exact eq z (T.shrink (Nat.le_succ _) zt) (l _ (T.trans _ zt (pref T _ tr)) ze)
  · intro z zq
    obtain ⟨k,kz,r,hr,_,eq⟩ := mix _ (pref T _ zq)
    obtain ⟨t,tz,tk,_,_⟩ := T.splice _ _ _ kz
    obtain ⟨e,he,de,re,_⟩ := hr.2.2
    exact ⟨t,tz,e,he,de,((eq _ tk).mp (tz.trans zq)).trans re⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {P : Type} [Preorder P] {T : Tower P} {E : Set P} {L : Set (Set P)}
  {n : ℕ} {p q r h k : P}


theorem reach_all {D : ℕ → P → Prop}
    (hp : p ∈ E) (m : Master T E L 0 p) (step : Steps T E L)
    (d : ∀ n, Reachable T E L n (D n)) :
    ∃ q ≤ p, ∀ n, ∀ z ≤ q, ∃ t ≤ z, ∃ e ∈ E, D n e ∧ t ≤ e := by
  classical
  let R (n : ℕ) := {r : P // Ready T E L n r}
  let r₀ : R 0 := ⟨p,m,fun h l => ⟨h,T.refl _ _,p,hp,l,fun _ _ k => k⟩⟩
  have next (n : ℕ) (r : R n) :
      ∃ s : R (n+1), s.val ≤ r.val ∧ T.pre n r.val s.val ∧
        ∀ z ≤ s.val, ∃ t ≤ z, ∃ e ∈ E, D n e ∧ t ≤ e := by
    obtain ⟨q,qr,rq,ready,dense⟩ := advance step r.property (d n)
    exact ⟨⟨q,ready⟩,qr,rq,dense⟩
  choose g hg using next
  let k : ∀ n, R n := Nat.rec (motive := R) r₀ g
  let f (n : ℕ) := (k n).val
  obtain ⟨q,hq⟩ := T.fuse f (fun n => ⟨(hg n (k n)).1,(hg n (k n)).2.1⟩)
  exact ⟨q,hq 0,fun n z zq => (hg n (k n)).2.2 _ (zq.trans (hq (n+1)))⟩

theorem enumeration {X : Type} [Countable X] [Nonempty X] :
    ∃ f : ℕ → X, Function.Surjective f := by
  obtain ⟨f,h⟩ := (countable_univ : (univ : Set X).Countable).exists_eq_range univ_nonempty
  exact ⟨f,fun x => show x ∈ range f by rw [← h]; exact mem_univ x⟩

theorem distributive_below {X : Type} [Countable X] [Nonempty X]
    (dist : Distributive (T.pre n)) (A : X → Set P)
    (low : ∀ x p q, T.pre n q p → p ∈ A x → q ∈ A x)
    (dense : ∀ x p, T.pre n p r → ∃ q, T.pre n q p ∧ q ∈ A x)
    (hr : T.pre n h r) : ∃ k, T.pre n k h ∧ ∀ x, k ∈ A x := by
  classical
  obtain ⟨e,surj⟩ := enumeration (X := X)
  let D (j : ℕ) := {p | p ∈ A (e j) ∨ ¬∃ q, T.pre n q p ∧ T.pre n q r}
  have lower (j : ℕ) (p q : P) (qp : T.pre n q p) (m : p ∈ D j) : q ∈ D j := by
    rcases m with a|b
    · exact Or.inl (low _ _ _ qp a)
    · exact Or.inr fun ⟨t,tq,tr⟩ => b ⟨t,T.trans _ tq qp,tr⟩
  have openD (j : ℕ) (p : P) : ∃ q, T.pre n q p ∧ q ∈ D j := by
    by_cases b : ∃ t, T.pre n t p ∧ T.pre n t r
    · obtain ⟨t,tp,tr⟩ := b
      obtain ⟨q,qt,a⟩ := dense (e j) _ tr
      exact ⟨q,T.trans _ qt tp,Or.inl a⟩
    · exact ⟨p,T.refl _ _,Or.inr b⟩
  obtain ⟨k,kh,hk⟩ := dist D lower openD h
  refine ⟨k,kh,?_⟩
  intro x
  obtain ⟨j,rfl⟩ := surj x
  exact Or.resolve_right (hk j) (fun b => b ⟨k,T.refl _ _,T.trans _ kh hr⟩)

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {P : Type} [Preorder P] {T : Tower P} {E : Set P} {L : Set (Set P)}
  {n : ℕ} {p q r h k : P}


/-- A countable tree of choices still has a ground path meeting the new dense tests. -/
def Paths (P : Type) [Preorder P] :=
  ∀ (X : Type) [Countable X] (R : X → X → Prop), (∀ x, R x x) →
    ∀ (x₀ : X) (D : ℕ → P → X → Prop), (∀ n p q x, q ≤ p → D n p x → D n q x) →
      (∀ n p x, ∃ q ≤ p, ∃ y, R y x ∧ D n q y) →
      ∀ p, ∃ q ≤ p, ∃ f : ℕ → X, f 0 = x₀ ∧ (∀ m, R (f (m+1)) (f m)) ∧
        ∀ n, ∀ r ≤ q, ∃ t ≤ r, ∃ j, D n t (f j)

variable {X : Type} {R : X → X → Prop} {D : ℕ → P → X → Prop}

def Guide (T : Tower P) (R : X → X → Prop) (D : ℕ → P → X → Prop) (n : ℕ) (r : P) :=
  {h | ∀ x, ∃ y, R y x ∧ ∃ s ≤ r, T.pre n h s ∧ D n s y}

theorem guide_dense [Countable X] [Nonempty X] (dist : Distributive (T.pre n))
    (dense : ∀ n p x, ∃ q ≤ p, ∃ y, R y x ∧ D n q y)
    (hr : T.pre n h r) : ∃ k, T.pre n k h ∧ k ∈ Guide T R D n r := by
  let A (x : X) := {z | ∃ y, R y x ∧ ∃ s ≤ r, T.pre n z s ∧ D n s y}
  have low (x : X) (p q : P) (qp : T.pre n q p) (m : p ∈ A x) : q ∈ A x := by
    obtain ⟨y,yx,s,sr,ps,ds⟩ := m
    exact ⟨y,yx,s,sr,T.trans _ qp ps,ds⟩
  have d (x : X) (p : P) (pr : T.pre n p r) : ∃ q, T.pre n q p ∧ q ∈ A x := by
    obtain ⟨t,tr,tp,_⟩ := T.splice _ _ _ pr
    obtain ⟨q,qt,y,yx,b⟩ := dense n t x
    exact ⟨q,T.trans _ (pref _ _ qt) tp,y,yx,q,qt.trans tr,T.refl _ _,b⟩
  exact distributive_below dist A low d hr

theorem path_for_model (T : Tower P) (E : Set P) (small : E.Countable) (e : E.Nonempty)
    (R : X → X → Prop) (refl : ∀ x, R x x) (x₀ : X) (D : ℕ → P → X → Prop) :
    ∃ f : ℕ → X, f 0 = x₀ ∧ (∀ m, R (f (m+1)) (f m)) ∧
      ∀ n, ∀ r ∈ E, ∀ k ∈ E, k ∈ Guide T R D n r →
        ∃ j, ∃ s ≤ r, T.pre n k s ∧ D n s (f j) := by
  classical
  have : Countable E := small.to_subtype
  have : Nonempty E := e.to_subtype
  obtain ⟨seq,hseq⟩ := enumeration (X := ℕ × ↥E × ↥E)
  have step (m : ℕ) (x : X) : ∃ y, R y x ∧
      ((seq m).2.2.val ∈ Guide T R D (seq m).1 (seq m).2.1.val →
      ∃ s ≤ (seq m).2.1.val, T.pre (seq m).1 (seq m).2.2.val s ∧ D (seq m).1 s y) := by
    by_cases b : (seq m).2.2.val ∈ Guide T R D (seq m).1 (seq m).2.1.val
    · obtain ⟨y,yx,dy⟩ := b x
      exact ⟨y,yx,fun _ => dy⟩
    exact ⟨x,refl x,fun h => (b h).elim⟩
  choose g hg using step
  let f : ℕ → X := Nat.rec x₀ g
  refine ⟨f,rfl,fun m => (hg m (f m)).1,?_⟩
  intro n r hr k hk b
  obtain ⟨m,em⟩ := hseq (n,⟨r,hr⟩,⟨k,hk⟩)
  have v := (hg m (f m)).2
  rw [em] at v
  exact ⟨m+1,v b⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {P : Type} [Preorder P] {T : Tower P} {E : Set P} {L : Set (Set P)}
  {n : ℕ} {p q r h k : P}


theorem paths {S : Set W} (st : Stationary S) (proper : ProperSteps T)
    (dist : ∀ n, Distributive (T.pre n)) : Paths P := by
  classical
  intro X _ R refl x₀ D low dense p
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨e,surj⟩ := enumeration (X := X)
  let B (r : P) (n : ℕ) (x : X) := {s | s ≤ r ∧ D n s x}
  let test (r : P) (_ : Unit) (n : ℕ) : ℕ → Set P
    | 0 => Guide T R D n r
    | m+1 => B r n (e m)
  obtain ⟨_,_,E,_,L,small,_,_,hp,hx,_,_,cls,m,step⟩ :=
    proper S st p Unit () (fun _ => Classical.arbitrary W) (fun _ _ _ _ _ => ()) test
  obtain ⟨f,hf,chain,meet⟩ := path_for_model T E small ⟨p,hp⟩ R refl x₀ D
  let U (n : ℕ) (r : P) := ∃ j, D n r (f j)
  have possible (n : ℕ) : Reachable T E L n (U n) := by
    intro h mh r hr l
    obtain ⟨b,bh,gb⟩ := guide_dense (dist n) dense l
    obtain ⟨k,kb,d,hd,gd,kd⟩ := mh _ (cls r hr () hx n 0) _ bh ⟨b,gb,T.refl _ _⟩
    obtain ⟨j,s,sr,ds,ds'⟩ := meet _ _ hr _ hd gd
    obtain ⟨a,eq⟩ := surj (f j)
    have testB : B r n (f j) ∈ L := by
      rw [← eq]
      exact cls r hr () hx n (a+1)
    obtain ⟨y,yk,z,hz,⟨zr,dz⟩,yz⟩ := mh _ testB k (T.trans _ kb bh)
      ⟨s,⟨sr,ds'⟩,T.trans _ kd ds⟩
    exact ⟨y,T.trans _ yk (T.trans _ kb bh),z,hz,zr,⟨j,dz⟩,yz⟩
  obtain ⟨q,qp,v⟩ := reach_all hp m step possible
  refine ⟨q,qp,f,hf,chain,?_⟩
  intro n r rq
  obtain ⟨t,tr,d,_,⟨j,b⟩,td⟩ := v n r rq
  exact ⟨t,tr,j,low _ _ _ _ td b⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {P : Type} [Preorder P] {T : Tower P} {E : Set P} {L : Set (Set P)}
  {n : ℕ} {p q r h k : P}

variable {S : Set W} {t : Node S} {D : ℕ → P → Node S → Prop}


def Capture (D : ℕ → P → Node S → Prop) (q : P) (δ : W) (Y : Set (Node S)) :=
  (∀ y ∈ Y, y.top < δ) ∧
  (∀ y ∈ Y, ∀ i < δ, ∃ z ∈ Y, Ends z y ∧ i < z.top) ∧
  ∀ m, ∀ y ∈ Y, ∀ r ≤ q, ∃ s ≤ r, ∃ z ∈ Y, Ends z y ∧ D m s z

theorem capture (st : Stationary S) (proper : ProperSteps T)
    (openD : OpenTests S (fun p q : P => p ≤ q) D) (p : P) (t : Node S) :
    ∃ q ≤ p, ∃ δ ∈ S, ∃ Y : Set (Node S), Y.Countable ∧ t ∈ Y ∧ Capture D q δ Y := by
  classical
  let B (r : P) (y : Node S) (_ m : ℕ) := {d | d ≤ r ∧ ∃ z, Ends z y ∧ D m d z}
  let f (_ d : P) (y : Node S) (i : W) : ℕ → Node S
    | 0 => (extend_top st y i).choose
    | m+1 => if h : ∃ z, Ends z y ∧ D m d z then h.choose else y
  obtain ⟨δ,hδ,E,Y,L,_,small,_,hp,ht,up,cls,tests,m,step⟩ :=
    proper S st p (Node S) t Node.top f B
  have : Countable Y := small.to_subtype
  have : Nonempty Y := ⟨⟨t,ht⟩⟩
  obtain ⟨e,surj⟩ := enumeration (X := ℕ × ↥Y)
  let U (n : ℕ) (d : P) := ∃ z ∈ Y, Ends z (e n).2.val ∧ D (e n).1 d z
  have reach (n : ℕ) : Reachable T E L n (U n) := by
    intro h mh r hr l
    let y := (e n).2.val
    have hy : y ∈ Y := (e n).2.property
    obtain ⟨v,vr,vh,_⟩ := T.splice _ _ _ l
    obtain ⟨s,sv,z,zy,dz⟩ := openD.2 (e n).1 v y
    have sr := sv.trans vr
    have sh := T.trans _ (pref T _ sv) vh
    obtain ⟨k,ks,d,hd,⟨dr,ex⟩,kd⟩ := mh _ (tests r hr y hy n (e n).1) s sh
      ⟨s,⟨sr,z,zy,dz⟩,T.refl _ _⟩
    have y' := cls _ hr _ hd _ hy _ (up _ hy) ((e n).1+1)
    simp only [f,dif_pos ex] at y'
    exact ⟨k,T.trans _ ks sh,d,hd,dr,⟨_,y',ex.choose_spec⟩,kd⟩
  obtain ⟨q,qp,dense⟩ := reach_all hp m step reach
  refine ⟨q,qp,δ,hδ,Y,small,ht,up,?_,?_⟩
  · intro y hy i hi
    exact ⟨_,cls _ hp _ hp _ hy i hi 0,(extend_top st y i).choose_spec⟩
  · intro j y hy r rq
    obtain ⟨n,eq⟩ := surj (j,⟨y,hy⟩)
    obtain ⟨s,sr,d,_,⟨z,hz,l,v⟩,sd⟩ := dense n r rq
    rw [eq] at l v
    exact ⟨s,sr,z,hz,l,openD.1 _ _ _ _ _ sd (Ends.refl _) v⟩

theorem strong_answer (st : Stationary S) (proper : ProperSteps T)
    (dist : ∀ n, Distributive (T.pre n)) : Keeps S (fun p q : P => p ≤ q) := by
  intro D openD p t
  obtain ⟨q,qp,δ,hδ,Y,sm,ht,up,high,dense⟩ := capture st proper openD p t
  have : Countable Y := sm.to_subtype
  obtain ⟨b,hb⟩ := (count_past δ).exists_eq_range ⟨_,up t ht⟩
  have lt (n) : b n < δ := show b n ∈ Iio δ by rw [hb]; exact mem_range_self n
  let R (v w : Y) := Ends v.val w.val
  let A (n : ℕ) (r : P) (y : Y) := b n < y.val.top ∧ D n r y.val
  let F (n : ℕ) (r : P) (y : Y) := A n r y ∨ ¬ ∃ v, v ≤ r ∧ v ≤ q
  have low (n : ℕ) (r s : P) (y : Y) (sr : s ≤ r) (h : F n r y) : F n s y := by
    rcases h with ⟨l,d⟩|bad
    · exact Or.inl ⟨l,openD.1 _ _ _ _ _ sr (Ends.refl _) d⟩
    exact Or.inr fun ⟨v,vs,vq⟩ => bad ⟨v,vs.trans sr,vq⟩
  have d (n : ℕ) (r : P) (y : Y) : ∃ s ≤ r, ∃ z, R z y ∧ F n s z := by
    by_cases c : ∃ v, v ≤ r ∧ v ≤ q
    · obtain ⟨v,vr,vq⟩ := c
      obtain ⟨z,hz,zy,l⟩ := high y.val y.property _ (lt n)
      obtain ⟨s,sv,u,hu,uz,ds⟩ := dense n z hz v vq
      exact ⟨s,sv.trans vr,⟨u,hu⟩,uz.trans zy,Or.inl ⟨l.trans_le uz.1,ds⟩⟩
    exact ⟨r,le_rfl,y,Ends.refl _,Or.inr c⟩
  obtain ⟨s,sq,f,hf,chain,meet⟩ :=
    paths st proper dist Y R (fun _ => Ends.refl _) ⟨t,ht⟩ F low d q
  have useful (n : ℕ) (r : P) (rs : r ≤ s) : ∃ w ≤ r, ∃ j, A n w (f j) := by
    obtain ⟨w,wr,j,h⟩ := meet n r rs
    exact ⟨w,wr,j,Or.resolve_right h (fun bad => bad ⟨w,le_rfl,wr.trans (rs.trans sq)⟩)⟩
  have cof (i : W) (l : i < δ) : ∃ n, i < (f n).val.top := by
    obtain ⟨n,rfl⟩ := (show i ∈ range b by rw [← hb]; exact l)
    obtain ⟨_,_,j,v,_⟩ := useful n s le_rfl
    exact ⟨j,v⟩
  obtain ⟨u,hu⟩ := cap_chain hδ (fun n => (f n).val) chain
    (fun _ => up _ (f _).property) cof
  refine ⟨s,sq.trans qp,u,?_,?_⟩
  · have l := hu 0
    rw [hf] at l
    exact l
  · intro n r rs
    obtain ⟨w,wr,j,_,v⟩ := useful n r rs
    exact ⟨w,wr,openD.1 _ _ _ _ _ le_rfl (hu j) v⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}


/-- Save finitely many points. Block a bounded set whose missing limit
points all belong to the designated piece of the stationary partition. -/
structure Guard (S : Set W) (c : W → ℕ) (n : ℕ) where
  save : Set W
  block : Set W
  few : save.Finite
  inside : block ⊆ S
  bounded : ∃ b, ∀ i ∈ block, i ≤ b
  safe : ∀ i ∈ save, i ∈ S ∧ c i ≠ n
  no : ∀ i ∈ save, i ∉ block
  holes : ∀ i, Acc block i → i ∈ block ∨ (i ∈ S ∧ c i = n)

instance guard_order : Preorder (Guard S c n) where
  le q p := p.save ⊆ q.save ∧ p.block ⊆ q.block
  le_refl _ := ⟨Subset.rfl,Subset.rfl⟩
  le_trans _ _ _ a b := ⟨b.1.trans a.1,b.2.trans a.2⟩

def blank (S : Set W) (c : W → ℕ) (n : ℕ) : Guard S c n :=
  ⟨∅,∅,finite_empty,empty_subset _,⟨Classical.arbitrary W,fun _ h => h.elim⟩,fun _ h => h.elim,
    fun _ h => h.elim,fun _ h => by
      obtain ⟨a,ha⟩ := h.1
      obtain ⟨_,e,_⟩ := h.2 a ha
      exact e.elim⟩

theorem acc_union {A B : Set W} (h : Acc (A ∪ B) δ) : Acc A δ ∨ Acc B δ := by
  by_cases u : ∀ a < δ, ∃ i ∈ A, a < i ∧ i < δ
  · exact Or.inl ⟨h.1,u⟩
  obtain ⟨a,v⟩ := not_forall.mp u
  obtain ⟨l,bad⟩ := not_forall.mp v
  refine Or.inr ⟨h.1,?_⟩
  intro j jd
  obtain ⟨i,m,k,id⟩ := h.2 _ (max_lt l jd)
  obtain ⟨ai,ji⟩ := max_lt_iff.mp k
  exact ⟨i,m.resolve_left (fun e => bad ⟨i,e,ai,id⟩),ji,id⟩

variable {p q : Guard S c n}

theorem combine (l : ∀ i ∈ p.save, i ∉ q.block) (r : ∀ i ∈ q.save, i ∉ p.block) :
    ∃ d, d ≤ p ∧ d ≤ q := by
  obtain ⟨a,ha⟩ := p.bounded
  obtain ⟨b,hb⟩ := q.bounded
  let d : Guard S c n := {
    save := p.save ∪ q.save
    block := p.block ∪ q.block
    few := p.few.union q.few
    inside := union_subset p.inside q.inside
    bounded := ⟨max a b,fun i hi => hi.elim
      (fun h => (ha _ h).trans (le_max_left _ _)) (fun h => (hb _ h).trans (le_max_right _ _))⟩
    safe := fun i h => h.elim (p.safe i) (q.safe i)
    no := fun i h b => h.elim (fun e => b.elim (p.no i e) (l i e))
      (fun e => b.elim (r i e) (q.no i e))
    holes := fun i h => (acc_union h).elim
      (fun v => (p.holes i v).imp_left Or.inl) (fun v => (q.holes i v).imp_left Or.inr) }
  exact ⟨d,⟨subset_union_left,subset_union_left⟩,⟨subset_union_right,subset_union_right⟩⟩

theorem save_point (p : Guard S c n) (s : b ∈ S) (color : c b ≠ n) (w : b ∉ p.block) :
    ∃ q ≤ p, b ∈ q.save := by
  let q : Guard S c n := { p with
    save := insert b p.save
    few := p.few.insert _
    safe := fun i h => by
      rcases h with rfl|m
      · exact ⟨s,color⟩
      · exact p.safe _ m
    no := fun i h => by
      rcases h with rfl|m
      · exact w
      · exact p.no _ m }
  exact ⟨q,⟨subset_insert _ _,Subset.rfl⟩,mem_insert _ _⟩

theorem finite_below {A : Set W} (sm : A.Finite) (ne : ∃ i, i < δ) :
    ∃ a < δ, ∀ i ∈ A, i < δ → i ≤ a := by
  obtain ⟨b,bd⟩ := ne
  let U := insert b (A ∩ Iio δ)
  have fin : U.Finite := (sm.inter_of_left _).insert _
  obtain ⟨a,ha,m⟩ := Set.exists_max_image _ id fin ⟨_,mem_insert _ _⟩
  exact ⟨a,ha.elim (fun e => e.symm ▸ bd) (fun v => v.2),
    fun i hi l => m i (Or.inr ⟨hi,l⟩)⟩

theorem block_at (p : Guard S c n) (t : Node S) (ht : c t.top = n) (ne : ∃ i, i < t.top) :
    ∃ q ≤ p, ∃ a < t.top, ∀ j ∈ t.pts, a < j → j < t.top → j ∈ q.block := by
  obtain ⟨a,l,ha⟩ := finite_below p.few ne
  let A := {j ∈ t.pts | a < j ∧ j < t.top}
  have cl (i : W) (h : Acc A i) : i ∈ A ∨ (i ∈ S ∧ c i = n) := by
    have m : i ∈ t.pts := by
      apply t.closed
      refine ⟨h.1,?_⟩
      intro j ji
      obtain ⟨k,v,w⟩ := h.2 _ ji
      exact ⟨k,v.1,w⟩
    rcases (t.upper _ m).eq_or_lt with rfl|lt
    · exact Or.inr ⟨t.sub t.mem,ht⟩
    obtain ⟨j,ji⟩ := h.1
    obtain ⟨k,hk,_,ki⟩ := h.2 j ji
    exact Or.inl ⟨m,hk.2.1.trans ki,lt⟩
  obtain ⟨b,hb⟩ := p.bounded
  let q : Guard S c n := { p with
    block := p.block ∪ A
    inside := union_subset p.inside (fun i h => t.sub h.1)
    bounded := ⟨max b t.top,fun i hi => hi.elim
      (fun h => (hb _ h).trans (le_max_left _ _)) (fun h => h.2.2.le.trans (le_max_right _ _))⟩
    no := fun i h m => m.elim (p.no i h) (fun v => v.2.1.not_ge (ha _ h v.2.2))
    holes := fun i h => (acc_union h).elim
      (fun v => (p.holes i v).imp_left Or.inl) (fun v => (cl i v).imp_left Or.inr) }
  exact ⟨q,⟨Subset.rfl,subset_union_left⟩,a,l,fun j h x y => Or.inr ⟨h,x,y⟩⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}


abbrev ProductG (S : Set W) (c : W → ℕ) := Section (Guard S c)
abbrev Before (n : ℕ) (p q : ProductG S c) := FiniteStage (Guard S c) n p q

def Mask (n : ℕ) (b : W) := Fin n → {A : Set W | A.Finite ∧ A ⊆ Iic b}

theorem mask_count (n : ℕ) (b : W) : Countable (Mask n b) := by
  have := (Set.countable_ofPred_finite_subset (count_closed b)).to_subtype
  unfold Mask
  infer_instance

def mask (n : ℕ) (b : W) (q : ProductG S c) : Mask n b :=
  fun i => ⟨(q i.val).save ∩ Iic b,(q _).few.inter_of_left _,inter_subset_right⟩

def Under (n : ℕ) (δ : W) (q : ProductG S c) :=
  ∀ i < n, ∀ j ∈ (q i).block ∪ (q i).save, j < δ

def Protect (n : ℕ) (δ : W) (q : ProductG S c) :=
  ∀ i < n, ¬ Acc (q i).block δ

def LocalBound (n : ℕ) (δ b : W) (q : ProductG S c) :=
  ∀ i < n, ∀ j < δ, j ∈ (q i).save ∨ j ∈ (q i).block → j ≤ b

variable {p q r : ProductG S c}

theorem before_refl (n : ℕ) (p : ProductG S c) : Before n p p := fun _ _ => le_rfl

theorem before_trans (a : Before n p q) (e : Before n q r) :
    Before n p r := fun i h => (a i h).trans (e i h)

theorem under_some (n : ℕ) (p : ProductG S c) : ∃ a, Under n a p := by
  choose f hf using fun i => (p i).bounded
  obtain ⟨a,ha⟩ := boundW ((countable_range f).union
    (countable_iUnion fun i => (p i).few.countable))
  refine ⟨a,?_⟩
  rintro i _ j (l|l)
  · exact (hf i j l).trans_lt (ha _ (Or.inl (mem_range_self _)))
  · exact ha _ (Or.inr (mem_iUnion.mpr ⟨i,l⟩))

theorem Under.mono (h : Under n b p) (l : b ≤ δ) : Under n δ p :=
  fun i hi j hj => (h i hi j hj).trans_le l

theorem protected_bound (e : ∃ i, i < δ) (h : Protect n δ p) :
    ∃ b < δ, LocalBound n δ b p := by
  obtain ⟨w,wd⟩ := e
  have one (i : ℕ) (hi : i < n) : ∃ a < δ,
      ∀ j < δ, j ∈ (p i).save ∨ j ∈ (p i).block → j ≤ a := by
    obtain ⟨b,l,s⟩ := finite_below (p i).few ⟨w,wd⟩
    have fail : ¬ ∀ a < δ, ∃ j ∈ (p i).block, a < j ∧ j < δ :=
      fun v => h i hi ⟨⟨w,wd⟩,v⟩
    obtain ⟨a,ha⟩ := not_forall.mp fail
    obtain ⟨aδ,bad⟩ := not_forall.mp ha
    refine ⟨max b a,max_lt l aδ,?_⟩
    rintro j jd (m|m)
    · exact (s _ m jd).trans (le_max_left _ _)
    · exact (le_of_not_gt (fun aj => bad ⟨j,m,aj,jd⟩)).trans (le_max_right _ _)
  choose f lt hi using fun i : Fin n => one i.val i.isLt
  obtain ⟨a,l,mx⟩ := finite_below (finite_range f) ⟨w,wd⟩
  exact ⟨a,l,fun i m j jd v => (hi ⟨i,m⟩ j jd v).trans
    (mx (f ⟨i,m⟩) (mem_range_self (f := f) (⟨i,m⟩ : Fin n)) (lt ⟨i,m⟩))⟩

theorem same_mask (h : mask n b q = mask n b r) (i : ℕ) (hi : i < n) (j : W) (l : j ≤ b) :
    j ∈ (q i).save ↔ j ∈ (r i).save := by
  have e : (q i).save ∩ Iic b = (r i).save ∩ Iic b :=
    congrArg Subtype.val (congrFun h ⟨i,hi⟩)
  exact ⟨fun v => (show j ∈ (r i).save ∩ Iic b by rw [← e]; exact ⟨v,l⟩).1,
    fun v => (show j ∈ (q i).save ∩ Iic b by rw [e]; exact ⟨v,l⟩).1⟩

theorem fit (h : LocalBound n δ b p) (small : Under n δ q)
    (rp : Before n r p) (e : mask n b q = mask n b r) :
    ∃ s, Before n s p ∧ Before n s q := by
  classical
  have one (i : ℕ) : ∃ z : Guard S c i, i < n → z ≤ p i ∧ z ≤ q i := by
    by_cases hi : i < n
    · have l (j : W) (hj : j ∈ (p i).save) : j ∉ (q i).block := by
        intro k
        have jb := h _ hi _ (small _ hi _ (Or.inl k)) (Or.inl hj)
        exact (q i).no _ ((same_mask e i hi j jb).mpr ((rp i hi).1 hj)) k
      have l' (j : W) (hj : j ∈ (q i).save) : j ∉ (p i).block := by
        intro k
        have jd : j < δ := small _ hi _ (Or.inr hj)
        have jb := h _ hi _ jd (Or.inr k)
        exact (r i).no _ ((same_mask e i hi j jb).mp hj) ((rp i hi).2 k)
      obtain ⟨z,a,b⟩ := combine l l'
      exact ⟨z,fun _ => ⟨a,b⟩⟩
    exact ⟨p i,fun l => (hi l).elim⟩
  choose s hs using one
  exact ⟨s,fun i l => (hs i l).1,fun i l => (hs i l).2⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}

variable {p q r : ProductG S c}


theorem ccc (sc : Stationary Sᶜ) (c : W → ℕ) (n : ℕ) :
    ChainCondition (FiniteStage (Guard S c) n) := by
  classical
  intro f
  choose a ha using fun i => under_some n (f i)
  let w (b : W) (m : Mask n b) :=
    if h : ∃ j, mask n b (f j) = m then h.choose else b
  have bound (b : W) : ∃ k, ∀ m, max (w b m) (a (w b m)) < k := by
    have := mask_count n b
    obtain ⟨k,hk⟩ := boundW (countable_range (fun m => max (w b m) (a (w b m))))
    exact ⟨k,fun m => hk _ ⟨m,rfl⟩⟩
  choose g hg using bound
  obtain ⟨δ,hδ,l,cl⟩ := sc (Classical.arbitrary W) g
  have h : Protect n δ (f δ) := by
    intro i _ acc
    rcases (f δ i).holes δ acc with v|v
    · exact hδ ((f δ i).inside v)
    · exact hδ v.1
  obtain ⟨b,bd,hb⟩ := protected_bound ⟨_,l⟩ h
  let m := mask n b (f δ)
  have ex : ∃ j, mask n b (f j) = m := ⟨δ,rfl⟩
  have eq : mask n b (f (w b m)) = m := by
    simp only [w,dif_pos ex]
    exact ex.choose_spec
  obtain ⟨jd,ad⟩ := max_lt_iff.mp ((hg b m).trans (cl b bd))
  obtain ⟨z,zp,zq⟩ := fit hb ((ha _).mono ad.le) (before_refl _ _) eq
  exact ⟨_,δ,jd,z,zq,zp⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set


/-- A countable sequence of choices can be made below a suitable
stationary height, including arbitrary choices of countable parameters. -/
theorem closed_play {X : Type} {Z : W → Type} (small : ∀ b, Countable (Z b))
    {V : Set W} (stat : Stationary V) (x₀ : X) (rank : X → W)
    (step : X → ∀ b, Z b → X) :
    ∃ δ ∈ V, rank x₀ < δ ∧ ∀ b : ℕ → W, (∀ n, b n < δ) →
      ∀ z : ∀ n, Z (b n), ∀ m, rank (Nat.rec x₀ (fun n x => step x (b n) (z n)) m) < δ := by
  let atMost (a : W) := (b : ↥(Iic a)) × Z b.val
  let move (a : W) (v : atMost a) (x : X) := step x v.1.val v.2
  let run (a : W) (l : List (atMost a)) := l.foldr (move a) x₀
  have bd (a : W) : ∃ k, ∀ l, rank (run a l) < k := by
    have : Countable (Iic a) := (count_closed a).to_subtype
    have : Countable (atMost a) := by unfold atMost; infer_instance
    obtain ⟨k,hk⟩ := boundW (countable_range (fun l => rank (run a l)))
    exact ⟨k,fun l => hk _ ⟨l,rfl⟩⟩
  choose g hg using bd
  obtain ⟨δ,v,d,cl⟩ := stat (rank x₀) g
  refine ⟨δ,v,d,?_⟩
  intro b hb z m
  let f : ℕ → X := Nat.rec x₀ (fun n x => step x (b n) (z n))
  have lt : ∃ a < δ, ∀ i < m, b i ≤ a := by
    obtain ⟨a,ad,ha⟩ := finite_below ((finite_lt_nat m).image b) ⟨_,d⟩
    exact ⟨a,ad,fun i hi => ha _ ⟨i,hi,rfl⟩ (hb i)⟩
  obtain ⟨a,ad,h⟩ := lt
  have ran (j : ℕ) (l : j ≤ m) : ∃ u, run a u = f j := by
    induction j with
    | zero => exact ⟨[],rfl⟩
    | succ j ih =>
      obtain ⟨u,hu⟩ := ih (Nat.le_of_succ_le l)
      refine ⟨⟨⟨b j,h j l⟩,z j⟩ :: u,?_⟩
      change step (run a u) (b j) (z j) = step (f j) (b j) (z j)
      rw [hu]
  obtain ⟨u,hu⟩ := ran m le_rfl
  change rank (f m) < δ
  rw [← hu]
  exact (hg _ _).trans (cl a ad)

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}

variable {p q r : ProductG S c}

variable {D : ℕ → ProductG S c → Node S → Prop}


def Found (D : ℕ → ProductG S c → Node S → Prop) (t : Node S)
    (n : ℕ) (b : W) (j : ℕ) (a : Mask n b) :=
  ∃ r w, Ends w t ∧ D j r w ∧ mask n b r = a

/-- Reflect any potential decision to a small condition with the
same protected points up to a prescribed bound. -/
theorem old_path (st : Stationary S) {V : Set W} (sub : V ⊆ S) (sv : Stationary V)
    (d : OpenTests S (FiniteStage (Guard S c) n) D) (p : ProductG S c) (t : Node S) :
    ∃ δ ∈ V, t.top < δ ∧ Under n δ p ∧ ∃ u, Ends u t ∧
      ∀ b < δ, ∀ j r w, Ends w u → D j r w →
        ∃ q, Under n δ q ∧ mask n b q = mask n b r ∧ D j q u := by
  classical
  let X := Node S × ProductG S c
  let Z (b : W) := ℕ × Mask n b
  have sm (b : W) : Countable (Z b) := by
    have := mask_count n b
    unfold Z
    infer_instance
  have step (x : X) (b : W) (a : Z b) :
      ∃ y : X, Ends y.1 x.1 ∧ b < y.1.top ∧
        (Found D x.1 n b a.1 a.2 → D a.1 y.2 y.1 ∧ mask n b y.2 = a.2) := by
    by_cases f : Found D x.1 n b a.1 a.2
    · obtain ⟨r,w,e,dw,l⟩ := f
      obtain ⟨v,vw,hv⟩ := extend_top st w b
      exact ⟨(v,r),vw.trans e,hv,fun _ => ⟨d.1 _ _ _ _ _ (before_refl _ _) vw dw,l⟩⟩
    · obtain ⟨v,vx,l⟩ := extend_top st x.1 b
      exact ⟨(v,p),vx,l,fun m => (f m).elim⟩
  choose g hg using step
  choose bound hb using fun r : ProductG S c => under_some n r
  let rank (x : X) := max x.1.top (bound x.2)
  obtain ⟨δ,hδ,h,cl⟩ := closed_play sm sv (t,p) rank g
  obtain ⟨td,pd⟩ := max_lt_iff.mp h
  have : Countable (Iio δ) := (count_past δ).to_subtype
  have : Nonempty ((i : ↥(Iio δ)) × Z i.val) :=
    ⟨⟨⟨t.top,td⟩,0,mask n t.top p⟩⟩
  have : Countable ((i : ↥(Iio δ)) × Z i.val) := by infer_instance
  obtain ⟨e,he⟩ := enumeration (X := (i : ↥(Iio δ)) × Z i.val)
  let b (k : ℕ) := (e k).1.val
  let f : ℕ → X := Nat.rec (t,p) (fun k x => g x (b k) (e k).2)
  have small (k : ℕ) : rank (f k) < δ := cl b (fun _ => (e _).1.property) (fun k => (e k).2) k
  have chain (k : ℕ) : Ends (f (k+1)).1 (f k).1 := (hg (f k) (b k) (e k).2).1
  have cofinal (i : W) (id : i < δ) : ∃ k, i < (f k).1.top := by
    obtain ⟨k,hk⟩ := he ⟨⟨i,id⟩,0,mask n i p⟩
    have bi : b k = i := congrArg (fun s => s.1.val) hk
    refine ⟨k+1,?_⟩
    rw [← bi]
    exact (hg (f k) (b k) (e k).2).2.1
  obtain ⟨u,hu⟩ := cap_chain (sub hδ) (fun k => (f k).1) chain
    (fun k => (max_lt_iff.mp (small k)).1) cofinal
  refine ⟨δ,hδ,td,(hb p).mono pd.le,u,hu 0,?_⟩
  intro i id j r w wu dw
  obtain ⟨k,hk⟩ := he ⟨⟨i,id⟩,j,mask n i r⟩
  have spec := (hg (f k) (b k) (e k).2).2.2
  change Found D (f k).1 n (e k).1.val (e k).2.1 (e k).2.2 →
    D (e k).2.1 (f (k+1)).2 (f (k+1)).1 ∧ mask n (e k).1.val (f (k+1)).2 = (e k).2.2 at spec
  rw [hk] at spec
  obtain ⟨dy,eq⟩ := spec ⟨r,w,wu.trans (hu k),dw,rfl⟩
  exact ⟨(f (k+1)).2,(hb _).mono (max_lt_iff.mp (small (k+1))).2.le,eq,
    d.1 _ _ _ _ _ (before_refl _ _) (hu (k+1)) dy⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}

variable {p q r : ProductG S c}

variable {D : ℕ → ProductG S c → Node S → Prop}


theorem protect_point (s : δ ∈ S) (col : c δ = n) (under : Under n δ p) :
    ∃ q, Before n q p ∧ ∀ r, Before n r q → Protect n δ r := by
  classical
  have ex (i : ℕ) : ∃ y : Guard S c i, i < n → y ≤ p i ∧ δ ∈ y.save := by
    by_cases hi : i < n
    · have bad : δ ∉ (p i).block := fun v => (under i hi _ (Or.inl v)).false
      obtain ⟨y,yp,dy⟩ := save_point (p i) s (col.trans_ne hi.ne') bad
      exact ⟨y,fun _ => ⟨yp,dy⟩⟩
    · exact ⟨p i,fun l => (hi l).elim⟩
  choose q hq using ex
  refine ⟨q,fun i hi => (hq i hi).1,?_⟩
  intro r rq i hi acc
  have dr := (rq i hi).1 (hq i hi).2
  exact (r i).no δ dr (((r i).holes _ acc).resolve_right
    (fun v => hi.ne (v.2.symm.trans col)))

theorem finite_keeps (st : Stationary S) (pieces : ∀ i, Stationary {b ∈ S | c b = i})
    (n : ℕ) : Keeps S (FiniteStage (Guard S c) n) := by
  intro D d p t
  obtain ⟨δ,⟨s,col⟩,td,under,u,ut,reflect⟩ :=
    old_path st (fun _ h => h.1) (pieces n) d p t
  obtain ⟨q,qp,protect⟩ := protect_point s col under
  refine ⟨q,qp,u,ut,?_⟩
  intro j r rq
  obtain ⟨b,bd,h⟩ := protected_bound ⟨_,td⟩ (protect r rq)
  obtain ⟨v,vr,w,wu,dw⟩ := d.2 j r u
  obtain ⟨z,small,e,dz⟩ := reflect b bd j v w wu dw
  obtain ⟨y,yr,yz⟩ := fit h small vr e
  exact ⟨y,yr,d.1 _ _ _ _ _ yz (Ends.refl _) dz⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {Q : ℕ → Type} [∀ n, Preorder (Q n)] {P : Type} [Preorder P]
  {F : Full Q P} {p q r h k : P} {n : ℕ} {s t : Q n}


theorem Full.down (l : F.pre n k h) (v : F.val p n h s) : F.val p n k s :=
  (F.name p n).2.1 h k s l v

theorem Full.unique (v : F.val p n h s) (w : F.val p n h t) : s = t :=
  (F.name p n).2.2 h s t v w

theorem Full.read (F : Full Q P) (n : ℕ) (p h : P) :
    ∃ k, F.pre n k h ∧ ∃ s, F.val p n k s := (F.name p n).1 h

theorem Full.strength (qp : q ≤ p) (hq : F.pre n h q)
    (v : F.val q n h s) (w : F.val p n h t) : s ≤ t :=
  (F.compare _ _ _).mp ((F.limit _ _).mp qp (n+1)) n (Nat.lt_succ_self _) _ hq _ _ v w

theorem Full.replace (hp : F.pre n h p) (v : F.val p n h s) {w : Q n} (long : w ≤ s) :
    ∃ r ≤ p, ∀ k, F.val r n k w := by
  classical
  let G (j : ℕ) (k : P) (x : Q j) := if e : j = n then e ▸ x = w
    else F.val (if j < n then h else p) j k x
  have ok (j : ℕ) : Table (F.pre j) (G j) := by
    by_cases e : j = n
    · subst j
      simp only [G]
      exact ⟨fun x => ⟨x,F.refl _ _,w,rfl⟩,fun _ _ _ _ a => a,fun _ _ _ a b => a.trans b.symm⟩
    · simp only [G,dif_neg e]
      apply F.name
  obtain ⟨r,hr⟩ := F.realize G ok
  have left (j : ℕ) (hj : j < n) (k : P) (x : Q j) (vx : F.val h j k x) :
      F.val r j k x := hr j k x (by simp only [G,dif_neg hj.ne,if_pos hj]; exact vx)
  have mid (k : P) : F.val r n k w := hr n k w (by simp [G])
  have rh : F.pre n r h := by
    rw [F.compare]
    intro j hj k _ x y a b
    exact (Full.unique a (left j hj k y b)).le
  refine ⟨r,(F.limit _ _).mpr ?_,mid⟩
  intro i
  rw [F.compare]
  intro j _ k kr a b va vb
  rcases lt_trichotomy j n with ji|rfl|ij
  · exact (F.compare _ _ _).mp (F.trans _ rh hp) j ji k kr a b va vb
  · rw [Full.unique va (mid k),Full.unique vb (Full.down (F.trans _ kr rh) v)]
    exact long
  · have right : F.val r j k b :=
      hr j k b (by simp only [G,dif_neg ij.ne',if_neg ij.not_gt]; exact vb)
    exact (Full.unique va right).le

def ForcesAt (F : Full Q P) (p : P) (n : ℕ) (B : Set (Q n)) :=
  ∀ h, F.pre n h p → ∀ x, F.val p n h x → x ∈ B

theorem ForcesAt.down {B : Set (Q n)} (low : IsLowerSet B)
    (a : ForcesAt F p n B) (qp : q ≤ p) : ForcesAt F q n B := by
  intro h hq x v
  obtain ⟨k,kh,y,w⟩ := F.read n p h
  have kq := F.trans _ kh hq
  have kp := F.trans _ kq ((F.limit _ _).mp qp n)
  exact low (Full.strength qp kq (Full.down kh v) w) (a _ kp _ w)

theorem force_dense {X : Type} (F : Full Q P) (p : P) (n : ℕ) (B : X → Set (Q n))
    (dense : ∀ x : Q n, ∃ y ≤ x, ∃ i, y ∈ B i) :
    ∃ q ≤ p, ∃ i, ForcesAt F q n (B i) := by
  obtain ⟨h,hp,s,v⟩ := F.read n p p
  obtain ⟨w,l,i,b⟩ := dense s
  obtain ⟨r,rp,z⟩ := Full.replace hp v l
  refine ⟨r,rp,i,?_⟩
  intro k _ t w'
  rw [Full.unique w' (z k)]
  exact b

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}

variable {P : Type} [Preorder P] {F : Full (Guard S c) P} {p q r : P}


def Hit (F : Full (Guard S c) P) (p : P) (n : ℕ) (b : W) :=
  ForcesAt F p n {g | b ∈ g.save}

theorem Hit.mono (h : Hit F p n b) (l : q ≤ p) : Hit F q n b :=
  ForcesAt.down (fun _ _ e a => e.1 a) h l

theorem hit_above (F : Full (Guard S c) P)
    (pieces : ∀ i, Stationary {b ∈ S | c b = i}) (p : P) (n : ℕ) (a : W) :
    ∃ q ≤ p, ∃ b ∈ S, a < b ∧ Hit F q n b := by
  let B (b : {b ∈ S | a < b}) := {g : Guard S c n | b.val ∈ g.save}
  have dense (x : Guard S c n) : ∃ y ≤ x, ∃ i, y ∈ B i := by
    obtain ⟨d,hd⟩ := x.bounded
    obtain ⟨b,⟨s,col⟩,l⟩ := above (pieces (n+1)) (max a d)
    obtain ⟨ab,db⟩ := max_lt_iff.mp l
    obtain ⟨y,yx,v⟩ := save_point x s (col.trans_ne (Nat.succ_ne_self n))
      (fun e => db.not_ge (hd _ e))
    exact ⟨y,yx,⟨b,s,ab⟩,v⟩
  obtain ⟨q,qp,b,h⟩ := force_dense F p n B dense
  exact ⟨q,qp,b.val,b.property.1,b.property.2,h⟩

def initial (t : Node S) (d : δ ∈ t.pts) : Node S :=
  ⟨t.pts ∩ Iic δ,δ,⟨d,mem_Iic.mpr le_rfl⟩,fun _ h => h.2,
    fun _ h => t.sub h.1,by
      intro i a
      refine ⟨t.closed _ ⟨a.1,?_⟩,?_⟩
      · intro j ji
        obtain ⟨k,h,v⟩ := a.2 _ ji
        exact ⟨k,h.1,v⟩
      · apply mem_Iic.mpr
        by_contra! l
        obtain ⟨k,h,bk,_⟩ := a.2 _ l
        exact bk.not_ge h.2⟩

def SafeFrom (F : Full (Guard S c) P) (q : P) (t : Node S) (δ : W) :=
  (∃ i, i < δ) → ∃ a < δ, ∀ j ∈ t.pts, a < j → j < δ → ∀ r ≤ q, ¬ Hit F r (c δ) j

theorem forbid (F : Full (Guard S c) P) (d : δ ∈ t.pts) (p : P) :
    ∃ q ≤ p, SafeFrom F q t δ := by
  by_cases b : ∃ i, i < δ
  · obtain ⟨h,hp,x,v⟩ := F.read (c δ) p p
    obtain ⟨w,wx,a,l,z⟩ := block_at x (initial t d) rfl b
    obtain ⟨q,qp,m⟩ := Full.replace hp v wx
    refine ⟨q,qp,fun _ => ⟨a,l,?_⟩⟩
    intro j jt aj jd r rq hit
    obtain ⟨k,kr,y,vy⟩ := F.read (c δ) r r
    have yw := Full.strength rq kr vy (m k)
    have k' : j ∈ w.block := z j ⟨jt,jd.le⟩ aj jd
    exact y.no j (hit k kr _ vy) (yw.2 k')
  exact ⟨p,le_rfl,fun e => (b e).elim⟩

def slot (k : ℕ) := (Nat.unpair k).2

def Visits (Y : ℕ → Set W) (n : ℕ) (x : ℕ → W) :=
  ∀ i < n, x i ∈ Y i ∧ ∀ j < i, x j < x i

def targets (F : Full (Guard S c) P) (p : P) (t : Node S) (i : ℕ) :=
  {b ∈ t.pts | Hit F p (slot i) b}

def Tests (F : Full (Guard S c) P) (n : ℕ) (p : P) (t : Node S) :=
  ∃ x, Visits (targets F p t) n x

theorem tests_open (F : Full (Guard S c) P)
    (pieces : ∀ i, Stationary {b ∈ S | c b = i}) : OpenTests S (fun p q => p ≤ q) (Tests F) := by
  constructor
  · rintro n p t q u qp ut ⟨x,h⟩
    refine ⟨x,?_⟩
    intro i l
    obtain ⟨⟨a,b⟩,c⟩ := h _ l
    exact ⟨⟨ut.subset a,b.mono qp⟩,c⟩
  intro n
  induction n with
  | zero =>
    intro p t
    exact ⟨p,le_rfl,t,Ends.refl t,fun _ => t.top,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro p t
    obtain ⟨q,qp,u,ut,x,h⟩ := ih p t
    obtain ⟨r,rq,b,s,l,v⟩ := hit_above F pieces q (slot n) u.top
    obtain ⟨z,zu,eq⟩ := append_top u s l
    let y (i : ℕ) := if i = n then b else x i
    refine ⟨r,rq.trans qp,z,zu.trans ut,y,?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · have mem : b ∈ z.pts := eq ▸ z.mem
      simp only [y,if_pos rfl]
      refine ⟨⟨mem,v⟩,?_⟩
      intro j ji
      rw [if_neg ji.ne]
      exact (u.upper _ (h _ ji).1.1).trans_lt l
    · obtain ⟨⟨a,w⟩,g⟩ := h _ lt
      simp only [y,if_neg lt.ne]
      refine ⟨⟨zu.subset a,w.mono rq⟩,?_⟩
      intro j ji
      rw [if_neg (ji.trans lt).ne]
      exact g j ji

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {S : Set W} {t u v : Node S} {b δ : W}

variable {c : W → ℕ} {m n : ℕ}

variable {P : Type} [Preorder P] {F : Full (Guard S c) P} {p q r : P}


/-- Use the least possible last point of each length. -/
theorem infinite_visits {Y : ℕ → Set W} (many : ∀ n, ∃ x, Visits Y n x) :
    ∃ x, StrictMono x ∧ ∀ i, x i ∈ Y i := by
  let A (i : ℕ) := {a | ∃ x, Visits Y (i+1) x ∧ x i = a}
  have ne (i : ℕ) : (A i).Nonempty := by
    obtain ⟨x,h⟩ := many (i+1)
    exact ⟨_,x,h,rfl⟩
  choose f hf least using fun i => wellFounded_lt.has_min _ (ne i)
  refine ⟨f,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro i
    obtain ⟨x,h,e⟩ := hf (i+1)
    have low : x i ∈ A i := ⟨x,fun j l => h j (l.trans (Nat.lt_succ_self _)),rfl⟩
    have l := le_of_not_gt (least i _ low)
    rw [← e]
    exact l.trans_lt ((h _ (Nat.lt_succ_self _)).2 _ (Nat.lt_succ_self _))
  · intro i
    obtain ⟨x,h,e⟩ := hf i
    rw [← e]
    exact (h _ (Nat.lt_succ_self _)).1

theorem accumulation {x : ℕ → W} (inc : StrictMono x) :
    ∃ δ, (∀ i, x i < δ) ∧ ∀ b < δ, ∃ i, b < x i := by
  let A := {δ | ∀ i, x i < δ}
  obtain ⟨d,hd⟩ := boundW (countable_range x)
  obtain ⟨δ,hδ,m⟩ := wellFounded_lt.has_min A ⟨d,fun i => hd _ (mem_range_self i)⟩
  refine ⟨δ,hδ,?_⟩
  intro b bd
  have l : ¬ ∀ i, x i < b := fun h => m b h bd
  obtain ⟨i,hi⟩ := not_forall.mp l
  exact ⟨i+1,(le_of_not_gt hi).trans_lt (inc (Nat.lt_succ_self _))⟩

theorem no_path (F : Full (Guard S c) P) (t : Node S)
    (f : ℕ → P) (mono : Antitone f) (tests : ∀ n, Tests F n (f (n+1)) t)
    (safe : ∀ δ ∈ t.pts, ∃ n, SafeFrom F (f n) t δ) : False := by
  let Y (i : ℕ) := {b ∈ t.pts | ∃ j, Hit F (f j) (slot i) b}
  have many (n : ℕ) : ∃ x, Visits Y n x := by
    obtain ⟨x,h⟩ := tests n
    refine ⟨x,?_⟩
    intro i hi
    obtain ⟨⟨a,b⟩,v⟩ := h i hi
    exact ⟨⟨a,n+1,b⟩,v⟩
  obtain ⟨x,inc,h⟩ := infinite_visits many
  obtain ⟨δ,l,cof⟩ := accumulation inc
  have ne : ∃ a, a < δ := ⟨_,l 0⟩
  have d : δ ∈ t.pts := by
    refine t.closed δ ⟨ne,?_⟩
    intro b bd
    obtain ⟨i,hi⟩ := cof _ bd
    exact ⟨_,(h i).1,hi,l i⟩
  obtain ⟨n,hs⟩ := safe δ d
  obtain ⟨a,ad,forbid'⟩ := hs ne
  obtain ⟨i,ai⟩ := cof _ ad
  let k := Nat.pair i (c δ)
  have s : slot k = c δ := by simp [slot,k]
  obtain ⟨tx,j,hj⟩ := h k
  rw [s] at hj
  have ak := ai.trans_le (inc.monotone (Nat.left_le_pair i (c δ)))
  exact forbid' _ tx ak (l k) _ (mono (le_max_left n j)) (hj.mono (mono (le_max_right n j)))

theorem destroys (F : Full (Guard S c) P) (pieces : ∀ i, Stationary {b ∈ S | c b = i}) :
    Destroys S (fun p q : P => p ≤ q) := by
  classical
  refine ⟨Tests F,tests_open F pieces,?_⟩
  intro p t meet
  have count : t.pts.Countable := (count_closed t.top).mono (fun i h => t.upper _ h)
  obtain ⟨e,he⟩ := count.exists_eq_range ⟨t.top,t.mem⟩
  have step (n : ℕ) (r : Iic p) : ∃ q : Iic p, q.val ≤ r.val ∧
      Tests F n q.val t ∧ SafeFrom F q.val t (e n) := by
    obtain ⟨s,sr,a⟩ := meet n _ r.property
    have m : e n ∈ t.pts := by rw [he]; exact mem_range_self _
    obtain ⟨q,qs,b⟩ := forbid F m s
    exact ⟨⟨q,(qs.trans sr).trans r.property⟩,qs.trans sr,
      (tests_open F pieces).1 _ _ _ _ _ qs (Ends.refl _) a,b⟩
  choose g hg using step
  let u : ℕ → ↥(Iic p) := Nat.rec ⟨p,mem_Iic.mpr le_rfl⟩ g
  let f (n : ℕ) := (u n).val
  apply no_path F t f (antitone_nat_of_succ_le (fun n => (hg n (u n)).1))
    (fun n => (hg n (u n)).2.1)
  intro δ d
  obtain ⟨i,rfl⟩ := (show δ ∈ range e by rw [← he]; exact d)
  exact ⟨i+1,(hg i (u i)).2.2⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set


namespace Realization

variable (Q : ℕ → Type)

def alphabet (i : ℕ) (A : ∀ j, j < i → Type) : Type :=
  (∀ j : Iio i, A j.val j.property) → Q i → Prop

def Code : ℕ → Type := wellFounded_lt.fix (C := fun _ => Type) (alphabet Q)

abbrev Raw := ∀ i : ℕ, Code Q i
abbrev Hist (i : ℕ) := ∀ j : Iio i, Code Q j.val

theorem code_eq (i : ℕ) : Code Q i = (Hist Q i → Q i → Prop) :=
  WellFounded.fix_eq (C := fun _ => Type) wellFounded_lt (alphabet Q) i

def decode (i : ℕ) : Code Q i ≃ (Hist Q i → Q i → Prop) :=
  Equiv.cast (code_eq Q i)

def restrict (i : ℕ) (p : Raw Q) : Hist Q i := fun j => p j.val

def readCode (i : ℕ) (a : Code Q i) (h : Raw Q) : Q i → Prop :=
  decode Q i a (restrict Q i h)

variable [∀ i, Nonempty (Q i)]

def emptyCode (i : ℕ) : Code Q i :=
  (decode Q i).symm (fun _ s => s = Classical.arbitrary (Q i))

def interpret (i : ℕ) (R : Raw Q → Raw Q → Prop) (a : Code Q i) : Raw Q → Q i → Prop :=
  open Classical in
  if Table R (readCode Q i a) then readCode Q i a else fun _ s => s = Classical.arbitrary (Q i)

theorem interpret_table (i : ℕ) (R : Raw Q → Raw Q → Prop) (refl : ∀ h, R h h)
    (a : Code Q i) : Table R (interpret Q i R a) := by
  unfold interpret
  split
  · assumption
  · exact ⟨fun h => ⟨h,refl h,_,rfl⟩,fun _ _ _ _ v => v,fun _ _ _ u v => u.trans v.symm⟩

variable [∀ i, Preorder (Q i)]

def prefixOrder (i : ℕ) (R : ∀ j, j < i → Raw Q → Raw Q → Prop) (q p : Raw Q) :=
  ∀ j, ∀ l : j < i, ∀ h, R j l h q → ∀ s t,
    interpret Q j (R j l) (q j) h s → interpret Q j (R j l) (p j) h t → s ≤ t

def before : ℕ → Raw Q → Raw Q → Prop :=
  wellFounded_lt.fix (C := fun _ => Raw Q → Raw Q → Prop) (prefixOrder Q)

def value (p : Raw Q) (i : ℕ) := interpret Q i (before Q i) (p i)

theorem before_iff (i : ℕ) (q p : Raw Q) :
    before Q i q p ↔ ∀ j < i, ∀ h, before Q j h q →
      ∀ s t, value Q q j h s → value Q p j h t → s ≤ t := by
  have e : before Q i = prefixOrder Q i (fun j _ => before Q j) :=
    WellFounded.fix_eq wellFounded_lt (prefixOrder Q) i
  rw [e]
  rfl

theorem before_same {i : ℕ} {q p : Raw Q} (e : restrict Q i q = restrict Q i p) :
    before Q i q p := by
  induction i using WellFoundedLT.induction generalizing q p with
  | ind i ih =>
    rw [before_iff]
    intro j ji h _ s t v w
    have eq : q j = p j := congrFun e ⟨j,ji⟩
    have z : ∀ r, before Q j r r := fun _ => ih j ji rfl
    change interpret Q j (before Q j) (q j) h s at v
    rw [eq] at v
    exact ((interpret_table _ _ _ z (p j)).2.2 _ _ _ v w).le

theorem before_refl (i : ℕ) (p : Raw Q) : before Q i p p := before_same Q rfl

theorem value_table (p : Raw Q) (i : ℕ) : Table (before Q i) (value Q p i) :=
  interpret_table _ _ _ (before_refl Q i) _

theorem before_trans (i : ℕ) {p q r : Raw Q} (l : before Q i p q) (m : before Q i q r) :
    before Q i p r := by
  induction i using WellFoundedLT.induction generalizing p q r with
  | ind i ih =>
    rw [before_iff] at l m ⊢
    intro j ji h hp s t v w
    have pq : before Q j p q := (before_iff _ _ _ _).mpr (fun a aj => l a (aj.trans ji))
    have hq := ih j ji hp pq
    obtain ⟨k,kh,z,u⟩ := (value_table Q q j).1 h
    have vs := (value_table Q p j).2.1 h k _ kh v
    have wt := (value_table Q r j).2.1 h k _ kh w
    exact (l j ji k (ih j ji kh hp) s z vs u).trans (m j ji k (ih j ji kh hq) z t u wt)

def fill (i : ℕ) (x : Hist Q i) : Raw Q :=
  fun j => if h : j < i then x ⟨j,h⟩ else emptyCode Q j

omit [∀ i, Preorder (Q i)] in
theorem filled (i : ℕ) (x : Hist Q i) : restrict Q i (fill Q i x) = x := by
  funext j
  have l : j.val < i := j.property
  simp [restrict,fill,l]

theorem all_names (G : ∀ i, Raw Q → Q i → Prop) (hf : ∀ i, Table (before Q i) (G i)) :
    ∃ p : Raw Q, ∀ i h s, G i h s → value Q p i h s := by
  classical
  let p : Raw Q := fun i => (decode Q i).symm (fun x => G i (fill Q i x))
  have eq (i : ℕ) : readCode Q i (p i) = G i := by
    funext h s
    simp only [readCode,p,Equiv.apply_symm_apply]
    exact propext ⟨(hf i).2.1 _ _ s (before_same Q (filled Q i _).symm),
      (hf i).2.1 _ _ s (before_same Q (filled Q i _))⟩
  refine ⟨p,?_⟩
  intro i h s v
  simp only [value,interpret,eq,if_pos (hf i)]
  exact v

scoped instance rawOrder : Preorder (Raw Q) where
  le q p := ∀ i, before Q i q p
  le_refl p i := before_refl Q i p
  le_trans _ _ _ l m i := before_trans Q i (l i) (m i)

def actual : Full Q (Raw Q) where
  pre := before Q
  val := value Q
  refl := before_refl Q
  trans := fun i {_ _ _} => before_trans Q i
  name := value_table Q
  compare := before_iff Q
  limit := fun _ _ => Iff.rfl
  realize := all_names Q

theorem exists_full : ∃ (P : Type) (_ : Preorder P), Nonempty P ∧ Nonempty (Full Q P) :=
  ⟨Raw Q,rawOrder Q,⟨emptyCode Q⟩,⟨actual Q⟩⟩

end Realization

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {Q : ℕ → Type} [∀ n, Preorder (Q n)] {P : Type} [Preorder P]
  {F : Full Q P} {p q r h k : P} {n : ℕ} {s t : Q n}


/-- Finite stages have dense copies of the ordinary finite products. -/
theorem products (F : Full Q P) :
    ∃ f : Section Q → P,
      (∀ n x y, F.pre n (f x) (f y) ↔ FiniteStage Q n x y) ∧
      ∀ n p, ∃ x, F.pre n (f x) p := by
  classical
  have all (x : Section Q) : ∃ p, ∀ i h, F.val p i h (x i) := by
    let G (i : ℕ) (_ : P) (s : Q i) := s = x i
    have ok (i : ℕ) : Table (F.pre i) (G i) :=
      ⟨fun h => ⟨h,F.refl _ _,_,rfl⟩,fun _ _ _ _ v => v,fun _ _ _ v w => Eq.trans v (Eq.symm w)⟩
    obtain ⟨p,hp⟩ := F.realize G ok
    exact ⟨p,fun i h => hp _ _ _ rfl⟩
  choose f hf using all
  have ord (n : ℕ) (x y : Section Q) : F.pre n (f x) (f y) ↔ FiniteStage Q n x y := by
    rw [F.compare]
    constructor
    · exact fun l i hi => l _ hi _ (F.refl _ _) _ _ (hf _ _ _) (hf _ _ _)
    intro l i hi h _ s t vs vt
    rw [Full.unique vs (hf _ _ _),Full.unique vt (hf _ _ _)]
    exact l i hi
  have inhabit (p : P) (i : ℕ) : Nonempty (Q i) := by
    obtain ⟨_,_,v,_⟩ := F.read i p p
    exact ⟨v⟩
  refine ⟨f,ord,?_⟩
  intro n
  induction n with
  | zero =>
    intro p
    let x (i : ℕ) := Classical.choice (inhabit p i)
    exact ⟨x,(F.compare _ _ _).mpr fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro p
    obtain ⟨k,kp,s,v⟩ := F.read n p p
    obtain ⟨x,hx⟩ := ih k
    let y : Section Q := Function.update x n s
    have l : F.pre n (f y) (f x) := by
      apply (ord _ _ _).mpr
      intro i hi
      simp [y,hi.ne]
    have yk := F.trans _ l hx
    have yp := F.trans _ yk kp
    refine ⟨y,(F.compare _ _ _).mpr ?_⟩
    intro i il h hy a b va vb
    rcases (Nat.le_of_lt_succ il).eq_or_lt with rfl|lt
    · have e := Full.unique va (hf y _ h)
      rw [e,Full.unique vb (Full.down (F.trans _ hy yk) v)]
      simp [y]
    exact (F.compare _ _ _).mp yp i lt h hy _ _ va vb

theorem product_cc (F : Full Q P) (cc : ChainCondition (FiniteStage Q n)) :
    ChainCondition (F.pre n) := by
  intro g
  obtain ⟨f,ord,d⟩ := products F
  choose x hx using fun i => d n (g i)
  obtain ⟨i,j,l,z,a,b⟩ := cc x
  exact ⟨i,j,l,f z,F.trans _ ((ord _ _ _).mpr a) (hx i),
    F.trans _ ((ord _ _ _).mpr b) (hx j)⟩

theorem product_keeps {S : Set W} (F : Full Q P) (a : Keeps S (FiniteStage Q n)) :
    Keeps S (F.pre n) := by
  intro D h p t
  obtain ⟨f,ord,d⟩ := products F
  let B (m : ℕ) (x : Section Q) (u : Node S) := D m (f x) u
  have hB : OpenTests S (FiniteStage Q n) B := by
    constructor
    · exact fun _ _ _ _ _ e l b => h.1 _ _ _ _ _ ((ord _ _ _).mpr e) l b
    intro m x u
    obtain ⟨r,l,w,e,b⟩ := h.2 m (f x) u
    obtain ⟨y,yr⟩ := d n r
    exact ⟨y,(ord _ _ _).mp (F.trans n yr l),w,e,h.1 _ _ _ _ _ yr (Ends.refl _) b⟩
  obtain ⟨x,xp⟩ := d n p
  obtain ⟨y,yx,u,ut,good⟩ := a B hB x t
  refine ⟨f y,F.trans _ ((ord _ _ _).mpr yx) xp,u,ut,?_⟩
  intro j r ry
  obtain ⟨z,zr⟩ := d n r
  obtain ⟨w,wz,e⟩ := good j z ((ord _ _ _).mp (F.trans _ zr ry))
  exact ⟨f w,F.trans _ ((ord _ _ _).mpr wz) zr,e⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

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


variable {P : Type}

def Both (R : P → P → Prop) (p q : P) := ∃ k, R k p ∧ R k q

theorem antichain (R : P → P → Prop) (refl : ∀ p, R p p) (B : Set P) :
    ∃ A : Set P, A ⊆ B ∧ Anti (Both R) A ∧ ∀ p ∈ B, ∃ q ∈ A, Both R p q :=
  maximal_family (Both R) (fun p => ⟨p,refl p,refl p⟩)
    (fun _ _ h => let ⟨k,hk,hl⟩ := h; ⟨k,hl,hk⟩) (fun p => p ∈ B) |>.imp
    fun _ h => ⟨fun _ m => h.1 _ m,h.2⟩

theorem anti_countable {R : P → P → Prop} (cc : ChainCondition R)
    {A : Set P} (h : Anti (Both R) A) : A.Countable := by
  rw [← le_aleph0_iff_set_countable,← lt_aleph_one_iff]
  by_contra! large
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (sizeW.le.trans large)
  obtain ⟨i,j,l,r,ri,rj⟩ := cc (fun i => (e i).val)
  exact h _ (e i).property _ (e j).property
    (fun eq => l.ne (e.injective (Subtype.ext eq))) ⟨r,ri,rj⟩

theorem thin {R : P → P → Prop} (cc : ChainCondition R) (refl : ∀ p, R p p)
    (trans : ∀ {p q r}, R p q → R q r → R p r) (B : Set P) :
    ∃ E : Set P, E.Countable ∧ ∀ h, (∃ b ∈ B, R h b) →
      ∃ k, R k h ∧ ∃ d ∈ E, d ∈ B ∧ R k d := by
  classical
  obtain ⟨A,sub,anti,m⟩ := antichain R refl {h | ∃ b ∈ B, R h b}
  choose f hf using fun a : A => show ∃ b ∈ B, R a.val b from sub a.property
  have : Countable A := (anti_countable cc anti).to_subtype
  refine ⟨range f,countable_range _,?_⟩
  intro h hh
  obtain ⟨a,ha,k,kh,ka⟩ := m h hh
  exact ⟨k,kh,f ⟨a,ha⟩,mem_range_self _,(hf _).1,trans ka (hf ⟨a,ha⟩).2⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set


theorem countable_hull {X : Type} {V : Set W} (stat : Stationary V)
    (seed : X) (ht : X → W) (F : X → X → X → W → Set X)
    (small : ∀ r d x i, (F r d x i).Countable) :
    ∃ δ ∈ V, ∃ E : Set X, E.Countable ∧ seed ∈ E ∧
      (∀ x ∈ E, ht x < δ) ∧
      ∀ r ∈ E, ∀ d ∈ E, ∀ x ∈ E, ∀ i < δ, F r d x i ⊆ E := by
  let grow (a : W) (E : Set X) := E ∪ ⋃ r ∈ E, ⋃ d ∈ E, ⋃ x ∈ E, ⋃ i ∈ Iic a, F r d x i
  let H (a : W) : ℕ → Set X := Nat.rec {seed} (fun _ => grow a)
  have sz (a : W) (n : ℕ) : (H a n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih =>
      exact ih.union (ih.biUnion fun _ _ => ih.biUnion fun _ _ =>
        ih.biUnion fun _ _ => (count_closed a).biUnion fun _ _ => small _ _ _ _)
  have inc (a : W) : Monotone (H a) := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have mono {a b : W} (l : a ≤ b) (n : ℕ) : H a n ⊆ H b n := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      change grow _ _ ⊆ grow _ _
      rintro y (m|m)
      · exact Or.inl (ih m)
      right
      obtain ⟨r,hr,h⟩ := mem_iUnion₂.mp m
      obtain ⟨d,hd,h⟩ := mem_iUnion₂.mp h
      obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp h
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨r,ih hr,mem_iUnion₂.mpr ⟨d,ih hd,mem_iUnion₂.mpr
        ⟨x,ih hx,mem_iUnion₂.mpr ⟨i,(mem_Iic.mp hi).trans l,h⟩⟩⟩⟩
  have bd (a : W) := boundW ((countable_iUnion (sz a)).image ht)
  choose g hg using bd
  obtain ⟨δ,hδ,l,cl⟩ := stat (ht seed) g
  let E := ⋃ a ∈ Iio δ, ⋃ n, H a n
  have low : E.Countable := (count_past δ).biUnion fun a _ => countable_iUnion (sz a)
  have add {a : W} (s : a < δ) (n : ℕ) : H a n ⊆ E :=
    fun _ m => mem_iUnion₂.mpr ⟨a,s,mem_iUnion.mpr ⟨n,m⟩⟩
  have finite_list (r d x : X) (hr : r ∈ E) (hd : d ∈ E) (hx : x ∈ E)
      (i : W) (hi : i < δ) : ∃ a < δ, i ≤ a ∧ ∃ n, r ∈ H a n ∧ d ∈ H a n ∧ x ∈ H a n := by
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hr
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp hd
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    obtain ⟨c,hc,h⟩ := mem_iUnion₂.mp hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    let j := max (max a b) (max c i)
    refine ⟨j,max_lt (max_lt ha hb) (max_lt hc hi),
      (le_max_right c i).trans (le_max_right _ _),max (max n m) k,?_,?_,?_⟩
    · exact inc j ((le_max_left n m).trans (le_max_left _ _))
        (mono ((le_max_left a b).trans (le_max_left _ _)) _ hn)
    · exact inc j ((le_max_right n m).trans (le_max_left _ _))
        (mono ((le_max_right a b).trans (le_max_left _ _)) _ hm)
    · exact inc j (le_max_right _ _) (mono ((le_max_left c i).trans (le_max_right _ _)) _ hk)
  refine ⟨δ,hδ,E,low,add l 0 (mem_singleton _),?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hx
    exact (hg a _ ⟨x,h,rfl⟩).trans (cl a ha)
  · intro r hr d hd x hx i hi y hy
    obtain ⟨a,ad,ia,n,hn,hm,hk⟩ := finite_list _ _ _ hr hd hx i hi
    exact add ad (n+1) (Or.inr (mem_iUnion₂.mpr ⟨r,hn,mem_iUnion₂.mpr ⟨d,hm,
      mem_iUnion₂.mpr ⟨x,hk,mem_iUnion₂.mpr ⟨i,ia,hy⟩⟩⟩⟩))

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {P : Type} [Preorder P] {T : Tower P} {E : Set P} {L : Set (Set P)}
  {n : ℕ} {p q r h k : P}


theorem ccc_steps (T : Tower P) (cc : ∀ n, ChainCondition (T.pre n)) :
    ProperSteps T := by
  classical
  intro V sv p X x ht f test
  choose H small dense using fun n => thin (cc n) (T.refl n) (T.trans n)
  let U (r : P) (y : X) := ⋃ n, ⋃ m, ⋃ j, H j (test r y n m)
  have su (r : P) (y : X) : (U r y).Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ => small _ _
  let op (r d a : P × X) (i : W) :=
    ((fun q => (q,x)) '' U r.1 a.2) ∪ range (fun m => (p,f r.1 d.1 a.2 i m))
  have so (r d a : P × X) (i : W) : (op r d a i).Countable :=
    ((su _ _).image _).union (countable_range _)
  obtain ⟨δ,hδ,Z,sz,pz,lt,closed⟩ :=
    countable_hull sv (p,x) (fun a => ht a.2) op so
  let E := Prod.fst '' Z
  let Y := Prod.snd '' Z
  let L := ⋃ r ∈ E, ⋃ y ∈ Y, ⋃ n, range (test r y n)
  have se : E.Countable := sz.image _
  have sy : Y.Countable := sz.image _
  have sl : L.Countable := se.biUnion fun _ _ => sy.biUnion fun _ _ =>
    countable_iUnion fun _ => countable_range _
  have all (n : ℕ) (h : P) : Master T E L n h := by
    intro B b k _ v
    obtain ⟨r,⟨r',hr,rfl⟩,l⟩ := mem_iUnion₂.mp b
    obtain ⟨y,⟨y',hy,rfl⟩,l⟩ := mem_iUnion₂.mp l
    obtain ⟨i,m,rfl⟩ := mem_iUnion.mp l
    obtain ⟨w,wk,d,hd,bd,wd⟩ := dense n _ k v
    have m : d ∈ U r'.1 y'.2 := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨n,hd⟩⟩⟩
    have dz := closed _ hr _ pz _ hy _ (lt _ pz) (Or.inl ⟨d,m,rfl⟩)
    exact ⟨w,wk,d,⟨_,dz,rfl⟩,bd,wd⟩
  refine ⟨δ,hδ,E,Y,L,se,sy,sl,⟨_,pz,rfl⟩,⟨_,pz,rfl⟩,?_,?_,?_,all _ _,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact lt _ hy
  · rintro _ ⟨r,hr,rfl⟩ _ ⟨d,hd,rfl⟩ _ ⟨y,hy,rfl⟩ i hi m
    exact ⟨_,closed _ hr _ hd _ hy _ hi (Or.inr (mem_range_self m)),rfl⟩
  · intro r hr y hy n m
    exact mem_iUnion₂.mpr ⟨r,hr,mem_iUnion₂.mpr ⟨y,hy,mem_iUnion.mpr ⟨n,mem_range_self _⟩⟩⟩
  · intro n h _ d _ hd
    obtain ⟨z,zd,zh,hz,_⟩ := T.splice _ _ _ hd
    exact ⟨z,hz,zh,pref _ _ zd,all _ _⟩

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {Q : ℕ → Type} [∀ n, Preorder (Q n)] {P : Type} [Preorder P]
  {F : Full Q P} {p q r h k : P} {n : ℕ} {s t : Q n}


theorem Full.early {m : ℕ} (l : n ≤ m) (a : F.pre m p q) : F.pre n p q :=
  (F.compare _ _ _).mpr fun j h => (F.compare _ _ _).mp a j (h.trans_le l)

theorem Full.proj (F : Full Q P) (n : ℕ) (l : p ≤ q) : F.pre n p q :=
  (F.limit _ _).mp l n

def Copies (F : Full Q P) (n : ℕ) (q p : P) :=
  ∀ j < n, ∀ h x, F.val p j h x → F.val q j h x

theorem Copies.eq (a : Copies F n q p) : F.pre n q p ∧ F.pre n p q := by
  constructor
  · rw [F.compare]
    intro j l h _ x y v w
    exact (Full.unique v (a _ l _ _ w)).le
  · rw [F.compare]
    intro j l h _ x y v w
    exact (Full.unique (a _ l _ _ v) w).le

def Agrees (F : Full Q P) (n : ℕ) (k q p : P) :=
  ∀ j ≥ n, ∀ h, F.pre n h k → ∀ x y, F.val q j h x → F.val p j h y → x = y

theorem agreement (d : ∀ j ≥ n, ∀ h, F.pre n h k → ∀ x, F.val p j h x → F.val q j h x) :
    Agrees F n k q p :=
  fun _ l _ hk _ _ v w => Full.unique v (d _ l _ hk _ w)

theorem Agrees.symm (a : Agrees F n k q p) : Agrees F n k p q :=
  fun j l h hk _ _ v w => (a j l h hk _ _ w v).symm

theorem Agrees.transfer {m : ℕ} (a : Agrees F n k q p) (hk : F.pre n h k)
    (hp : F.pre n h p) (hq : F.pre m h q) : F.pre m h p := by
  rw [F.compare]
  intro j l r rh x y v w
  rcases lt_or_ge j n with jn|jn
  · exact (F.compare _ _ _).mp hp j jn r rh x y v w
  · obtain ⟨b,br,u,vu⟩ := F.read j q r
    have bh := F.trans _ br rh
    have bk := F.trans _ (Full.early jn bh) hk
    rw [← a j jn b bk u y vu (Full.down br w)]
    exact (F.compare _ _ _).mp hq j l b bh x u (Full.down br v) vu

theorem paste (l : F.pre n h p) : ∃ r ≤ p, F.pre n r h ∧ F.pre n h r ∧
    ∀ z, F.pre n z r → z ≤ p → z ≤ r := by
  let G (j : ℕ) := F.val (if j < n then h else p) j
  obtain ⟨r,hr⟩ := F.realize G (fun j => F.name _ j)
  have left : Copies F n r h := by
    intro j jn k x v
    exact hr _ _ _ (by simp only [G,if_pos jn]; exact v)
  have right : Agrees F n r r p := by
    apply agreement
    intro j jn k _ x v
    exact hr _ _ _ (by simp only [G,if_neg jn.not_gt]; exact v)
  refine ⟨r,(F.limit _ _).mpr ?_,left.eq.1,left.eq.2,?_⟩
  · exact fun i => right.transfer (F.refl _ _) (F.trans _ left.eq.1 l) (F.refl _ _)
  · intro z zr zp
    exact (F.limit _ _).mpr (fun i => right.symm.transfer zr zr (F.proj i zp))

theorem stitch (F : Full Q P) (f : ℕ → P)
    (steps : ∀ n, f (n+1) ≤ f n ∧ F.pre n (f n) (f (n+1))) :
    ∃ q, ∀ n, q ≤ f n := by
  obtain ⟨q,hq⟩ := F.realize (fun j => F.val (f (j+1)) j) (fun _ => F.name _ _)
  have small (n : ℕ) : F.pre n q (f n) := by
    induction n with
    | zero => exact (F.compare _ _ _).mpr fun _ l => (Nat.not_lt_zero _ l).elim
    | succ n ih =>
      have e := F.trans _ ih (steps n).2
      rw [F.compare]
      intro j l h k x y v w
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
      · exact (Full.unique v (hq _ _ _ w)).le
      · exact (F.compare _ _ _).mp e j lt h k x y v w
  have down : Antitone f := antitone_nat_of_succ_le (fun i => (steps i).1)
  refine ⟨q,fun n => (F.limit _ _).mpr ?_⟩
  intro j
  exact F.trans j (Full.early (le_max_right n j) (small _)) (F.proj j (down (le_max_left n j)))

end OMA.S_mo_296938
end

noncomputable section
namespace OMA.S_mo_296938

open Cardinal Order Set

variable {Q : ℕ → Type} [∀ n, Preorder (Q n)] {P : Type} [Preorder P]
  {F : Full Q P} {p q r h k : P} {n : ℕ} {s t : Q n}


def Selected (F : Full Q P) (n : ℕ) (B : Set P) (h d : P) :=
  d ∈ B ∧ F.pre n h d

theorem select_anti (F : Full Q P) (n : ℕ) (p : P) (A : Set P)
    (dense : ∀ h, F.pre n h p → ∃ d ∈ A, F.pre n d h) :
    ∃ B : Set P, Anti (Both (F.pre n)) B ∧ (∀ h, ∃ k, F.pre n k h ∧ ∃ d, Selected F n B k d) ∧
      ∀ h d, F.pre n h p → Selected F n B h d → d ∈ A := by
  let C := {d | d ∈ A ∨ ¬ Both (F.pre n) d p}
  obtain ⟨B,sub,anti,hit⟩ := antichain _ (F.refl n) C
  refine ⟨B,anti,?_,?_⟩
  · intro h
    have b : ∃ t ∈ C, F.pre n t h := by
      by_cases e : Both (F.pre n) h p
      · obtain ⟨x,xh,xp⟩ := e
        obtain ⟨d,hd,dx⟩ := dense x xp
        exact ⟨d,Or.inl hd,F.trans _ dx xh⟩
      exact ⟨h,Or.inr e,F.refl _ _⟩
    obtain ⟨t,ct,th⟩ := b
    obtain ⟨d,bd,k,kt,kd⟩ := hit _ ct
    exact ⟨k,F.trans _ kt th,d,bd,kd⟩
  · rintro h d hp ⟨bd,hd⟩
    exact Or.resolve_right (sub bd) (fun bad => bad ⟨h,hd,hp⟩)

theorem select_lift {B : Set P}
    (dense : ∀ h, ∃ k, F.pre n k h ∧ ∃ d, Selected F n B k d) (j : ℕ) (h : P) :
    ∃ k, F.pre j k h ∧ ∃ d, Selected F n B k d := by
  obtain ⟨k,kh,d,bd,kd⟩ := dense h
  obtain ⟨y,yh,yk,_⟩ := paste kh
  exact ⟨y,F.proj j yh,d,bd,F.trans _ yk kd⟩

theorem mix_tail (F : Full Q P) (n : ℕ) (p : P) (A : Set P)
    (bound : ∀ d ∈ A, d ≤ p) (dense : ∀ h, F.pre n h p → ∃ d ∈ A, F.pre n d h) :
    ∃ q ≤ p, F.pre n p q ∧ ∀ h, F.pre n h q → ∃ k, F.pre n k h ∧
      ∃ d ∈ A, F.pre n k d ∧ ∀ z, F.pre n z k → (z ≤ q ↔ z ≤ d) := by
  obtain ⟨B,anti,all,good⟩ := select_anti F n p A dense
  let G (j : ℕ) (h : P) (x : Q j) := if j < n then F.val p j h x
    else ∃ d, Selected F n B h d ∧ F.val d j h x
  have ok (j : ℕ) : Table (F.pre j) (G j) := by
    by_cases l : j < n
    · simp only [G,if_pos l]
      exact F.name _ _
    have nj := le_of_not_gt l
    simp only [G,if_neg l]
    refine ⟨?_,?_,?_⟩
    · intro h
      obtain ⟨k,kh,d,bd,kd⟩ := select_lift all j h
      obtain ⟨u,uk,x,v⟩ := F.read j d k
      exact ⟨u,F.trans _ uk kh,x,d,⟨bd,F.trans _ (Full.early nj uk) kd⟩,v⟩
    · rintro h k s kh ⟨d,⟨bd,hd⟩,v⟩
      exact ⟨d,⟨bd,F.trans _ (Full.early nj kh) hd⟩,Full.down kh v⟩
    · rintro h s t ⟨d,⟨bd,hd⟩,v⟩ ⟨e,⟨be,he⟩,w⟩
      have eq : d = e := by_contra fun ne => anti _ bd _ be ne ⟨h,hd,he⟩
      subst e
      exact Full.unique v w
  obtain ⟨q,hq⟩ := F.realize G ok
  have left : Copies F n q p := by
    intro j l h s v
    exact hq j h s (by simp only [G,if_pos l]; exact v)
  have right (k d : P) (sel : Selected F n B k d) : Agrees F n k q d := by
    apply agreement
    intro j nj h hk x v
    exact hq _ _ _ (by simp only [G,if_neg nj.not_gt]; exact ⟨d,⟨sel.1,F.trans _ hk sel.2⟩,v⟩)
  refine ⟨q,(F.limit _ _).mpr ?_,left.eq.2,?_⟩
  · intro i
    rw [F.compare]
    intro j _ h hq' s t v w
    rcases lt_or_ge j n with jn|nj
    · exact (Full.unique v (left _ jn _ _ w)).le
    obtain ⟨k,kh,d,sel⟩ := select_lift all j h
    have kq := F.trans _ kh hq'
    have kp := F.trans _ (Full.early nj kq) left.eq.1
    have ad := good k d kp sel
    have agr := right _ _ sel
    have kd := agr.transfer (F.refl n k) sel.2 kq
    obtain ⟨b,bk,x,vx⟩ := F.read j d k
    have bh := F.trans _ bk kh
    rw [agr j nj _ (Full.early nj bk) _ _ (Full.down bh v) vx]
    exact Full.strength (bound d ad) (F.trans _ bk kd) vx (Full.down bh w)
  · intro h l
    obtain ⟨k,kh,d,sel⟩ := all h
    have kq := F.trans _ kh l
    have agr := right _ _ sel
    refine ⟨k,kh,d,good _ _ (F.trans _ kq left.eq.1) sel,sel.2,?_⟩
    intro z zk
    exact ⟨fun zq => (F.limit _ _).mpr (fun j =>
      agr.transfer zk (F.trans _ zk sel.2) (F.proj j zq)),
      fun zd => (F.limit _ _).mpr (fun j =>
      agr.symm.transfer zk (F.trans _ zk kq) (F.proj j zd))⟩

def Full.tower (F : Full Q P) : Tower P where
  pre := F.pre
  base := fun _ _ => (F.compare _ _ _).mpr fun _ l => (Nat.not_lt_zero _ l).elim
  refl := F.refl
  trans := fun n {_ _ _} => F.trans n
  shrink := fun {_ _ _ _} => Full.early
  limit := F.limit
  splice := fun _ _ _ => paste
  mix := mix_tail F
  fuse := stitch F

end OMA.S_mo_296938
end

open OMA.S_mo_296938
open Cardinal Order Set

theorem OMA.solution : type_of% @OMA.S_mo_296938.main := by
  intro S stat cost
  obtain ⟨c,pieces⟩ := partition stat
  have all (n : ℕ) : Nonempty (Guard S c n) := ⟨blank _ _ _⟩
  refine ⟨fun _ _ _ proper dist => strong_answer stat proper dist,
    Guard S c,(fun _ => guard_order),all,fun n => ⟨ccc cost c n,finite_keeps stat pieces n⟩,
    Realization.exists_full _,?_⟩
  intro P _ _ F
  have cc (n : ℕ) := product_cc F (ccc cost c n)
  exact ⟨⟨F.tower,rfl,ccc_steps _ cc⟩,
    fun n => ⟨cc n,product_keeps F (finite_keeps stat pieces n)⟩,destroys F pieces⟩
