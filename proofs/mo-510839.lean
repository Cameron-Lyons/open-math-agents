import OMAStatements.S_mo_510839

/-!
We first build formulas from predicates on assignments, verifying the
meaning of each syntactic operation on transitive domains. The elementary
membership and pair lemmas adapt my construction for MO 484007
(https://github.com/lefttosolve2/open-math-agents/pull/311933).
The formula reads the largest ordinal, splits it, and looks up a set.

The next steps find the fixed point and check that the graph and both
other function values fit in the indicated rank. The second part proves
the variation and finite choice lemmas separately. The last implication
uses just the two bounds in Detects, so the initial collection of ranks
need only be cofinal among the sets, without listing all closed ranks.
-/

namespace OMA.S_mo_510839

open ZFSet

def Trans (M : Set Z) := ∀ x ∈ M, ∀ y ∈ x, y ∈ M

abbrev Pred := (Z → Z) → Set Z → Env → Prop

def Valid (M : Set Z) (v : Env) := ∀ i, v i ∈ M

def Def (P : Pred) :=
  ∃ p : Fm, ∀ e M, Trans M → ∀ v, Valid M v → (val e M p v ↔ P e M v)


def tail (v : Env) : Env := fun i => v (i+1)

theorem stays {M : Set Z} {v : Env} {x : Z} (hv : Valid M v) (hx : x ∈ M) :
    Valid M (push x v) := by
  rintro (_|i)
  · exact hx
  · exact hv i

theorem dm (i j : ℕ) : Def (fun _ _ v => v i ∈ v j) :=
  ⟨.mem i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem de (i j : ℕ) : Def (fun _ _ v => v i = v j) :=
  ⟨.eq i j,fun _ _ _ _ _ => Iff.rfl⟩

variable {P Q : Pred}

theorem dn (h : Def P) : Def (fun e M v => ¬ P e M v) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.neg p,fun e M m v a => not_congr (hp e M m v a)⟩

theorem dc (h : Def P) (g : Def Q) : Def (fun e M v => P e M v ∧ Q e M v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨.conj p q,fun e M m v a => and_congr (hp e M m v a) (hq e M m v a)⟩

theorem equiv (h : Def P) (eq : ∀ e M, Trans M → ∀ v, Valid M v → (P e M v ↔ Q e M v)) : Def Q := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun e M m v a => (hp e M m v a).trans (eq e M m v a)⟩

theorem di (h : Def P) (g : Def Q) : Def (fun e M v => P e M v → Q e M v) :=
  equiv (dn (dc h (dn g))) fun _ _ _ _ _ => by simp

theorem dor (h : Def P) (g : Def Q) : Def (fun e M v => P e M v ∨ Q e M v) :=
  equiv (di (dn h) g) fun _ _ _ _ _ => by tauto

theorem diff (h : Def P) (g : Def Q) : Def (fun e M v => P e M v ↔ Q e M v) :=
  equiv (dc (di h g) (di g h)) fun _ _ _ _ _ => iff_iff_implies_and_implies.symm

variable {R : (Z → Z) → Set Z → Env → Z → Prop}

theorem dex (h : Def (fun e M v => R e M (tail v) (v 0))) :
    Def (fun e M v => ∃ x ∈ M, R e M v x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.ex p,fun e M m v a => ?_⟩
  rw [val]
  exact exists_congr fun x => and_congr_right fun hx => hp e M m _ (stays a hx)

theorem dall (h : Def (fun e M v => R e M (tail v) (v 0))) :
    Def (fun e M v => ∀ x ∈ M, R e M v x) := by
  refine equiv (dn (dex (R := fun e M v x => ¬ R e M v x) (dn h))) ?_
  intro e M m v hv
  simp

theorem dbex (i : ℕ) (h : Def (fun e M v => R e M (tail v) (v 0))) :
    Def (fun e M v => ∃ x ∈ v i, R e M v x) := by
  refine equiv (dex (R := fun e M v x => x ∈ v i ∧ R e M v x) (dc (dm 0 (i+1)) h)) ?_
  intro e M m v hv
  exact ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩, fun ⟨x,hx,f⟩ => ⟨x,m _ (hv i) _ hx,hx,f⟩⟩

theorem dbal (i : ℕ) (h : Def (fun e M v => R e M (tail v) (v 0))) :
    Def (fun e M v => ∀ x ∈ v i, R e M v x) := by
  refine equiv (dn (dbex (R := fun e M v x => ¬ R e M v x) i (dn h))) ?_
  intro e M m v hv
  simp

theorem dbase (i j : ℕ) : Def (fun _ _ v => base (v i) = v j) :=
  ⟨.card i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem dindex (i j : ℕ) : Def (fun _ _ v => index (v i) = v j) :=
  ⟨.idx i j,fun _ _ _ _ _ => Iff.rfl⟩

theorem denum (i j : ℕ) : Def (fun e _ v => e (v i) = v j) :=
  ⟨.enum i j,fun _ _ _ _ _ => Iff.rfl⟩

end OMA.S_mo_510839

namespace OMA.S_mo_510839

open ZFSet

theorem ds (i j : ℕ) : Def (fun _ _ v => v i ⊆ v j) := by
  simp only [ZFSet.subset_def]
  apply dbal
  apply dm

theorem du (i j k : ℕ) : Def (fun _ _ v => v i = ({v j, v k} : Z)) := by
  refine equiv (P := fun _ M v => ∀ x ∈ M, x ∈ v i ↔ x = v j ∨ x = v k) ?_ ?_
  · apply dall
    apply diff
    · apply dm
    · apply dor <;> apply de
  intro _ M m v a
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [mem_pair]
    refine ⟨fun hz => (h _ (m _ (a i) _ hz)).mp hz, fun hz => (h _ ?_).mpr hz⟩
    rcases hz with rfl|rfl
    · exact a _
    · exact a _
  · intro h z _
    rw [h,mem_pair]

theorem dp (i j k : ℕ) : Def (fun _ _ v => v i = pair (v j) (v k)) := by
  refine equiv (P := fun _ _ v => ∃ a ∈ v i, ∃ b ∈ v i,
    a = ({v j,v j} : Z) ∧ b = ({v j,v k} : Z) ∧ v i = ({a,b} : Z)) ?_ ?_
  · repeat' first | apply du | apply dc | apply dbex
  intro _ _ _ v _
  constructor
  · rintro ⟨a,_,b,_,rfl,rfl,h⟩
    simpa only [pair, pair_eq_singleton] using h
  · intro h
    refine ⟨{v j},?_,{v j,v k},?_,by simp,rfl,h⟩ <;> rw [h,pair,mem_pair] <;> simp

theorem dg (i j k : ℕ) : Def (fun _ _ v => pair (v i) (v j) ∈ v k) := by
  refine equiv (P := fun _ _ v => ∃ z ∈ v k, z = pair (v i) (v j)) ?_ ?_
  · apply dbex
    apply dp
  intro _ _ _ _ _
  simp

end OMA.S_mo_510839

namespace OMA.S_mo_510839

open ZFSet

def Largest (M : Set Z) (z : Z) := z.IsOrdinal ∧ ∀ x ∈ M, x.IsOrdinal → x ⊆ z

def Read (e : Z → Z) (M : Set Z) (y : Z) :=
  ∃ z ∈ M, Largest M z ∧
    ∃ k ∈ M, ∃ i ∈ M, ∃ g ∈ M, ∃ X ∈ M,
      base z = k ∧ index z = i ∧ e k = g ∧ pair i X ∈ g ∧ y ∈ X

theorem dord (i : ℕ) : Def (fun _ _ v => (v i).IsOrdinal) := by
  simp only [isOrdinal_iff_forall_mem_isTransitive,IsTransitive]
  repeat' first | apply ds | apply dc | apply dbal

theorem dlarge (i : ℕ) : Def (fun _ M v => Largest M (v i)) := by
  unfold Largest
  repeat' first | apply dord | apply ds | apply dc | apply di | apply dall

theorem dRead : Def (fun e M v => Read e M (v 0)) := by
  unfold Read
  repeat' first | apply dlarge | apply dbase | apply dindex | apply denum | apply dg | apply dm | apply dc | apply dex

theorem topRank (a : O) : Largest (V_ (Order.succ a)) a.toZFSet := by
  refine ⟨isOrdinal_toZFSet _,?_⟩
  intro x hx ho
  obtain ⟨c,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp ho
  apply Ordinal.toZFSet_subset_toZFSet_iff.mpr
  simpa only [mem_vonNeumann,Ordinal.rank_toZFSet,Order.lt_succ_iff] using
    (show c.toZFSet ∈ V_ (Order.succ a) from hx)

theorem largest_uni {M : Set Z} {x y : Z} (hx : x ∈ M) (hy : y ∈ M)
    (a : Largest M x) (b : Largest M y) : x = y :=
  ZFSet.ext fun _ => ⟨fun h => b.2 _ hx a.1 h,fun h => a.2 _ hy b.1 h⟩

end OMA.S_mo_510839

namespace OMA.S_mo_510839

open ZFSet Cardinal Order

theorem unbounded (a : O) : ∃ k, Good k ∧ a < k := by
  let f : O → O := ord ∘ preBeth
  let c := max (succ a) Ordinal.omega0
  let k := Ordinal.nfp f c
  have eq : (preBeth k).ord = k :=
    Ordinal.nfp_fp (isNormal_ord.comp isNormal_preBeth) _
  have ca : succ a ≤ k := (le_max_left _ _).trans (Ordinal.le_nfp f c)
  have co : Ordinal.omega0 ≤ k := (le_max_right _ _).trans (Ordinal.le_nfp f c)
  have he : k.card = preBeth k := (congrArg Ordinal.card eq.symm).trans (card_ord _)
  exact ⟨k,⟨by simpa only [Ordinal.card_omega0] using Ordinal.card_le_card co,
    by rw [he,eq],by rw [card_vonNeumann,he]⟩,(lt_succ a).trans_le ca⟩

theorem exists_enum {k : O} (h : Good k) : ∃ g, Enumerates k g := by
  have hc : #(k.toZFSet) = #(V_ k) := by
    rw [cardinalMk_coe_sort,cardinalMk_coe_sort,Ordinal.card_toZFSet,h.2.2]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let f := fun i : k.toZFSet => pair i.val (e i).val
  refine ⟨ZFSet.range f,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨i.property,(e i).property⟩
  · intro x hx
    let i : k.toZFSet := ⟨x,hx⟩
    refine ⟨(e i).val,mem_range_self i,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := mem_range.mp hz
    obtain ⟨h1,h2⟩ := pair_inj.mp hj
    have eq : j = i := Subtype.ext h1
    exact h2.symm.trans (congrArg (fun l => (e l).val) eq)
  · intro y hy
    obtain ⟨i,eq⟩ := e.surjective ⟨y,hy⟩
    exact ⟨i.val,i.property,mem_range.mpr ⟨i,by simp only [f,eq]⟩⟩

theorem hasSelection : ∃ e, Selection e := by
  have h (x : Z) : ∃ g, ((IsOrdinal x ∧ Good x.rank) → Enumerates x.rank g) ∧
      (¬ (IsOrdinal x ∧ Good x.rank) → g = ∅) := by
    by_cases p : IsOrdinal x ∧ Good x.rank
    · obtain ⟨g,hg⟩ := exists_enum p.2
      exact ⟨g,fun _ => hg,fun np => (np p).elim⟩
    · exact ⟨∅,fun q => (p q).elim,fun _ => rfl⟩
  exact Classical.axiomOfChoice h

end OMA.S_mo_510839

namespace OMA.S_mo_510839

open Cardinal ZFSet Order

noncomputable def label (k i : O) := k + Ordinal.omega0 + i

variable {k i : O} {e : Z → Z}

theorem card_label (hk : Good k) (hi : i < k) : (label k i).card = k.card := by
  have h : i.card ≤ k.card := Ordinal.card_le_card hi.le
  rw [label,Ordinal.card_add,Ordinal.card_add,Ordinal.card_omega0,
    Cardinal.add_eq_left hk.1 hk.1,Cardinal.add_eq_left hk.1 h]

theorem recover (hk : Good k) (hi : i < k) :
    base (label k i).toZFSet = k.toZFSet ∧ index (label k i).toZFSet = i.toZFSet := by
  simp only [base,index,Ordinal.rank_toZFSet,card_label hk hi,hk.2.1]
  simp only [label,Ordinal.add_sub_cancel,and_self]

theorem fit (hk : Good k) (hi : i < k) (se : Selection e) :
    Closed e (succ (label k i)) := by
  have lim := Ordinal.isSuccLimit_add k Ordinal.isSuccLimit_omega0
  have up : k + Ordinal.omega0 ≤ label k i := le_self_add
  constructor
  · exact mem_vonNeumann.mpr (by rw [rank_empty,lt_succ_iff];exact bot_le)
  intro x hx
  have h := lt_succ_iff.mp (mem_vonNeumann.mp hx)
  refine ⟨mem_vonNeumann.mpr ?_,mem_vonNeumann.mpr ?_,?_⟩
  · rw [base,Ordinal.rank_toZFSet,lt_succ_iff]
    exact (ord_card_le _).trans h
  · rw [index,Ordinal.rank_toZFSet,lt_succ_iff]
    exact (Ordinal.sub_le_self _ _).trans h
  by_cases q : IsOrdinal x ∧ Good x.rank
  · have hcard := Ordinal.card_le_card h
    rw [card_label hk hi] at hcard
    have hk' : x.rank ≤ k := by
      have := ord_strictMono.monotone hcard
      rwa [q.2.2.1,hk.2.1] at this
    have hp : e x ⊆ powerset (powerset (x.rank.toZFSet ∪ (V_ x.rank))) := by
      intro y hy
      have z := ((se x).1 q).1.1 hy
      unfold ZFSet.prod pairSep at z
      exact sep_subset z
    apply mem_vonNeumann_of_subset hp
    rw [mem_vonNeumann,rank_powerset,rank_powerset,rank_union,Ordinal.rank_toZFSet,
      rank_vonNeumann,max_self,lt_succ_iff]
    have less : x.rank < k + Ordinal.omega0 :=
      hk'.trans_lt (lt_add_of_pos_right k Ordinal.omega0_pos)
    exact (lim.succ_lt (lim.succ_lt less)).le.trans up
  · rw [(se x).2 q,mem_vonNeumann,rank_empty,lt_succ_iff]
    exact bot_le

theorem enum_at (se : Selection e) (hk : Good k) : Enumerates k (e k.toZFSet) := by
  have h := (se k.toZFSet).1 ⟨isOrdinal_toZFSet k,by rwa [Ordinal.rank_toZFSet]⟩
  rwa [Ordinal.rank_toZFSet] at h

end OMA.S_mo_510839

namespace OMA.S_mo_510839

open ZFSet Order

theorem decoded {e : Z → Z} (se : Selection e) (X : Z) :
    ∃ o, Closed e o ∧ ∀ y : Z, y ∈ X ↔ y ∈ V_ o ∧ Read e (V_ o) y := by
  obtain ⟨k,hk,hx⟩ := unbounded X.rank
  have et := enum_at se hk
  obtain ⟨t,ht,px⟩ := et.2 _ (mem_vonNeumann.mpr hx)
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
  let a := label k i
  let o := succ a
  have cl := fit hk hi se
  have z : a.toZFSet ∈ V_ o := mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact lt_succ _)
  have up : k < o := lt_succ_iff.mpr (le_trans (le_self_add (b := Ordinal.omega0)) le_self_add)
  have hX : X ∈ V_ o := mem_vonNeumann.mpr (hx.trans up)
  obtain ⟨hk',hi'⟩ := recover hk hi
  refine ⟨o,cl,?_⟩
  intro y
  constructor
  · intro hy
    have mk := (cl.2 _ z).1
    have mi := (cl.2 _ z).2.1
    rw [hk'] at mk
    rw [hi'] at mi
    exact ⟨(isTransitive_vonNeumann _).mem_trans hy hX,
      _,z,topRank a,_,mk,_,mi,_,(cl.2 _ mk).2.2,_,hX,hk',hi',rfl,px,hy⟩
  · rintro ⟨_,u,hu,top,_,_,_,_,_,_,Y,_,rfl,rfl,rfl,p,hy⟩
    have eq := largest_uni hu z top (topRank a)
    rw [eq,hk',hi'] at p
    have same := (et.1.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)).unique p px
    exact same ▸ hy

theorem uniform : ∃ p, ∀ e, Selection e → ∀ X, ∃ o, Defines p e o X := by
  obtain ⟨p,hp⟩ := dRead
  refine ⟨p,?_⟩
  intro e se X
  obtain ⟨o,cl,h⟩ := decoded se X
  refine ⟨o,cl,?_⟩
  intro y
  rw [h]
  apply and_congr_right
  intro hy
  exact (hp _ _ (fun _ hx _ hz => (isTransitive_vonNeumann o).mem_trans hz hx)
    (fun _ => y) (fun _ => hy)).symm

end OMA.S_mo_510839

namespace OMA.S_mo_510839

variable {U : Type} [Countable U] {a b : U}

theorem changes (ne : a ≠ b) (s : ℕ → U → U) (L : Set (Set U))
    (cov : ∀ x, ∃ D ∈ L, x ∈ D)
    (ok : ∀ D ∈ L, a ∈ D ∧ b ∈ D ∧ ∀ i x, x ∈ D → s i x ∈ D) (n : ℕ) :
    Variations s a L n := by
  classical
  have : Nonempty U := ⟨a⟩
  obtain ⟨u,hu⟩ := exists_surjective_nat U
  let f : Pairs U := fun i c y =>
    if n ≤ i ∧ y = u (i-n) then (if c then b else a) else s i y
  let g : Pairs U := fun i _ y =>
    if n ≤ i ∧ y = a then u (i-n) else s i y
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · intro i c
    exact ⟨u (i-n),fun y hy => by simp [f,hy]⟩
  · intro i c
    exact ⟨a,fun y hy => by simp [g,hy]⟩
  · intro i hi
    funext c y
    simp [f,g,hi.not_ge]
  · intro x
    obtain ⟨D,hD,hx⟩ := cov x
    obtain ⟨ha,hb,st⟩ := ok D hD
    obtain ⟨j,rfl⟩ := hu x
    refine ⟨D,hD,hx,?_,n+j,?_⟩
    · intro i c y hy
      unfold f
      split
      · cases c <;> simp [ha,hb]
      · exact st i y hy
    · intro y _
      by_cases eq : y = u j <;> simp [f,eq,ne]
  · intro D ha st
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j,rfl⟩ := hu x
    simpa [g] using st (n+j) false _ ha

end OMA.S_mo_510839

namespace OMA.S_mo_510839

variable {U I : Type}

theorem distinct {A : Type} [Finite A] (a : U) (D : A → Set U) (h : ∀ i, (D i).Infinite) :
    ∃ f : A → U, Function.Injective f ∧ ∀ i, f i ∈ D i := by
  classical
  suffices ∀ S : Set A, S.Finite →
      ∃ f : A → U, Set.InjOn f S ∧ ∀ i ∈ S, f i ∈ D i by
    obtain ⟨f,hf,hg⟩ := this _ Set.finite_univ
    exact ⟨f,fun i j e => hf (Set.mem_univ i) (Set.mem_univ j) e, fun i => hg i (Set.mem_univ i)⟩
  intro S hs
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => a,Set.injOn_empty _,by simp⟩
  | @insert i S hi hs ih =>
    obtain ⟨f,hf,hg⟩ := ih
    obtain ⟨x,hx,fresh⟩ := (h i).exists_notMem_finite (hs.image f)
    have diff (j) (hj : j ∈ S) : j ≠ i := fun e => hi (e ▸ hj)
    refine ⟨Function.update f i x,?_,?_⟩
    · intro j hj k hk eq
      rcases hj with rfl|hj <;> rcases hk with rfl|hk
      · rfl
      · rw [Function.update_self,Function.update_of_ne (diff _ hk)] at eq
        exact (fresh ⟨_,hk,eq.symm⟩).elim
      · rw [Function.update_self,Function.update_of_ne (diff _ hj)] at eq
        exact (fresh ⟨_,hj,eq⟩).elim
      · rw [Function.update_of_ne (diff _ hj),Function.update_of_ne (diff _ hk)] at eq
        exact hf hj hk eq
    · intro j hj
      rcases hj with rfl|hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (diff _ hj)]
        exact hg j hj

def RightAt (a : U) (R : I → U → U → Prop) (x : U) (s : I → U) :=
  ∀ i, (Total (R i) → R i x (s i)) ∧ (¬ Total (R i) → s i = a)

theorem anyRight (a : U) (R : I → U → U → Prop) (x : U) :
    ∃ s, RightAt a R x s := by
  refine Classical.axiomOfChoice (r := fun i (y : U) =>
    (Total (R i) → R i x y) ∧ (¬ Total (R i) → y = a)) ?_
  intro i
  by_cases e : Total (R i)
  · obtain ⟨y,p⟩ := e x
    exact ⟨y,fun _ => p,fun h => (h e).elim⟩
  · exact ⟨a,fun h => (e h).elim,fun _ => rfl⟩

theorem differentRight (a : U) (R : I → U → U → Prop) (x : U) (i j : I)
    (hi : Total (R i)) (hj : Total (R j)) (ne : ¬ (∀ y, R i x y ↔ R j x y)) :
    ∃ s, RightAt a R x s ∧ s i ≠ s j := by
  classical
  have hne : i ≠ j := by
    rintro rfl
    exact ne fun _ => Iff.rfl
  have e : ∃ y z, R i x y ∧ R j x z ∧ y ≠ z := by
    by_contra! h
    apply ne
    intro y
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := hj x
      exact (h _ _ hy hz).symm ▸ hz
    · intro hy
      obtain ⟨z,hz⟩ := hi x
      exact h _ _ hz hy ▸ hz
  obtain ⟨y,z,hy,hz,d⟩ := e
  obtain ⟨s,hs⟩ := anyRight a R x
  refine ⟨fun k => if k = i then y else if k = j then z else s k,?_,by simp [hne.symm,d]⟩
  intro k
  by_cases e : k = i
  · subst k
    simp [hi,hy]
  by_cases f : k = j
  · subst k
    simp [e,hj,hz]
  simpa only [if_neg e,if_neg f] using hs k

end OMA.S_mo_510839

namespace OMA.S_mo_510839

variable {U I : Type}

theorem avoidTwo (a b : U) (f : Fin 3 → U) (hf : Function.Injective f) :
    ∃ j, f j ≠ a ∧ f j ≠ b := by
  have e : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hf h)
  have g : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hf h)
  have h : f 1 ≠ f 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hf h)
  by_contra! bad
  have hl (i) : f i = a ∨ f i = b := or_iff_not_imp_left.mpr (bad i)
  rcases hl 0 with t|t <;> rcases hl 1 with u|u <;> rcases hl 2 with v|v <;> grind

/-- Separate each relevant pair at three reserved inputs. -/
theorem protect [Finite I] (a : U) (R : I → U → U → Prop) :
    ∃ s, FamilyOK a R s := by
  classical
  let D (i j : I) := {x | ¬ (∀ y, R i x y ↔ R j x y)}
  let P := {ij : I × I // Total (R ij.1) ∧ Total (R ij.2) ∧ (D ij.1 ij.2).Infinite}
  let A := P × Fin 3
  let S := fun q : A => D q.1.val.1 q.1.val.2
  obtain ⟨f,hf,hmem⟩ := distinct a S (fun q => q.1.property.2.2)
  have get (x : U) : ∃ s, RightAt a R x s ∧
      ∀ q : A, f q = x → s q.1.val.1 ≠ s q.1.val.2 := by
    by_cases h : ∃ q, f q = x
    · obtain ⟨q,rfl⟩ := h
      obtain ⟨s,hs,ht⟩ := differentRight a R (f q) _ _
        q.1.property.1 q.1.property.2.1 (hmem q)
      refine ⟨s,hs,?_⟩
      intro q' e
      rw [hf e]
      exact ht
    · obtain ⟨s,hs⟩ := anyRight a R x
      exact ⟨s,hs,fun q e => (h ⟨q,e⟩).elim⟩
  choose s hs dif using get
  refine ⟨fun i x => s x i,fun i => ⟨fun t x => (hs x i).1 t,fun t x => (hs x i).2 t⟩,?_⟩
  intro i j ti tj h x y
  let p : P := ⟨⟨i,j⟩,ti,tj,h⟩
  obtain ⟨m,hx,hy⟩ := avoidTwo x y (fun m => f (p,m))
    (fun _ _ he => congrArg Prod.snd (hf he))
  exact ⟨_,hx,hy,dif _ (p,m) rfl⟩

end OMA.S_mo_510839

open OMA.S_mo_510839

theorem OMA.solution : type_of% @OMA.S_mo_510839.main := by
  refine ⟨⟨hasSelection,uniform⟩,?_,?_⟩
  · intro U I _ a R
    exact protect a R
  intro U _ a b ne s L cov ok
  have allvar := changes ne s L cov ok
  refine ⟨allvar,?_⟩
  rintro ⟨test,⟨n,h⟩,spec⟩
  obtain ⟨f,g,hf,hg,ag,fr,gr⟩ := allvar n
  obtain ⟨D,hD,_,st,_⟩ := fr a
  have t := (h f g ag).mp ((spec f hf).1 ⟨D,hD,st⟩)
  obtain ⟨C,p,ha,u⟩ := (spec g hg).2 t
  exact p (gr C ha u)
