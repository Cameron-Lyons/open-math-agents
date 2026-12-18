import OMAStatements.S_mo_484007

/-!
We work directly with ZFSet. The language calculus at the start proves
definability in pure membership. First we express the construction of
ranks and the tests for a beth fixed point and high cofinality.

The main coding issue is the internal test for set elementarity. A frame
is a collection of assignments closed under changing a coordinate.
A node records a pair of truth sets for the two structures. A set of
nodes is checked by the five rules for the formula constructors, referring
only to nodes at strictly earlier membership labels. Foundation makes the
test sound even for arbitrary proposed sets of nodes. In V there is a full
set of such computations with natural number labels. This one-sided use
of absoluteness suffices. We never assume a target model has all external
subsets of its structures.

Finally we reflect one existential statement down along a hypothetical
extension, strictly decreasing the critical point.
-/

namespace OMA.S_mo_484007

open Cardinal ZFSet Order

variable {k a b c : O} {j : Z → Z}

theorem zmem {x y : O} : x.toZFSet ∈ V_ y ↔ x < y := by
  rw [mem_vonNeumann, Ordinal.rank_toZFSet]

theorem heights (h : Input k a b j) : a < b := by
  obtain ⟨u,hu,eq⟩ := h.2.2.1
  exact hu.trans (zmem.mp (eq ▸ h.2.1.1 _ (zmem.mpr h.1) : u.toZFSet ∈ V_ b))

theorem sizeBound {D : Z} (small : D.card < b.cof) (f : D → O) (hf : ∀ x, f x < b) :
    ∃ c < b, ∀ x, f x < c := by
  refine ⟨_, Ordinal.lift_iSup_add_one_lt_of_lt_cof ?_ hf, Ordinal.lt_iSup_add_one _⟩
  rw [← Ordinal.lift_cof, cardinalMk_coe_sort, lift_id', lift_lt]
  exact small

theorem smallSource (h : Input k a b j) (sm : preBeth a < b.cof) : Bounded a b j := by
  obtain ⟨c,hc,bd⟩ := sizeBound (b := b) (D := V_ a) (by rwa [card_vonNeumann])
    (fun x => (j x.val).rank) (fun x => mem_vonNeumann.mp (h.2.1.1 _ x.property))
  exact ⟨c,hc,fun x hx => mem_vonNeumann.mpr (bd ⟨x,hx⟩)⟩

theorem regularSource (h : Input k a b j) (big : b.card.IsInaccessible) :
    Bounded a b j := by
  have e : b.card.ord = b := by
    rw [show b.card = beth b by rw [← h.2.2.2, card_ord, h.2.2.2]]
    exact h.2.2.2
  apply smallSource h
  calc
    preBeth a < preBeth b := preBeth_strictMono (heights h)
    _ = b.card := (congrArg preBeth e.symm).trans big.preBeth_ord
    _ = b.cof := by simpa only [e] using big.isRegular.cof_ord.symm

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

abbrev Pred := Set Z → Env → Prop
abbrev Var := Env → Z

def Valid (M : Set Z) (v : Env) := ∀ i, v i ∈ M

def Def (P : Pred) :=
  ∃ p : Fm, ∀ M, Trans M → ∀ v, Valid M v → (val M p v ↔ P M v)

def VarAt (i : ℕ) : Var := fun v => v i

def tail (v : Env) : Env := fun i => v (i+1)

theorem stays {M : Set Z} {v : Env} {x : Z} (hv : Valid M v) (hx : x ∈ M) :
    Valid M (push x v) := by
  rintro (_|i)
  · exact hx
  · exact hv i

theorem dm (i j : ℕ) : Def (fun _ v => v i ∈ v j) :=
  ⟨.mem i j,fun _ _ _ _ => Iff.rfl⟩

theorem de (i j : ℕ) : Def (fun _ v => v i = v j) :=
  ⟨.eq i j,fun _ _ _ _ => Iff.rfl⟩

variable {P Q : Pred}

theorem dn (h : Def P) : Def (fun M v => ¬ P M v) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.neg p,fun M m v a => not_congr (hp M m v a)⟩

theorem dc (h : Def P) (g : Def Q) : Def (fun M v => P M v ∧ Q M v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨.conj p q,fun M m v a => and_congr (hp M m v a) (hq M m v a)⟩

theorem equiv (h : Def P) (eq : ∀ M, Trans M → ∀ v, Valid M v → (P M v ↔ Q M v)) : Def Q := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun M m v a => (hp M m v a).trans (eq M m v a)⟩

theorem di (h : Def P) (g : Def Q) : Def (fun M v => P M v → Q M v) :=
  equiv (dn (dc h (dn g))) fun _ _ _ _ => by simp

theorem dor (h : Def P) (g : Def Q) : Def (fun M v => P M v ∨ Q M v) :=
  equiv (di (dn h) g) fun _ _ _ _ => by tauto

theorem diff (h : Def P) (g : Def Q) : Def (fun M v => P M v ↔ Q M v) :=
  equiv (dc (di h g) (di g h)) fun _ _ _ _ => iff_iff_implies_and_implies.symm

variable {R : Set Z → Env → Z → Prop}

theorem dex (h : Def (fun M v => R M (tail v) (v 0))) :
    Def (fun M v => ∃ x ∈ M, R M v x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.ex p,fun M m v a => ?_⟩
  rw [val]
  exact exists_congr fun x => and_congr_right fun hx => hp M m _ (stays a hx)

theorem dall (h : Def (fun M v => R M (tail v) (v 0))) :
    Def (fun M v => ∀ x ∈ M, R M v x) := by
  refine equiv (dn (dex (R := fun M v x => ¬ R M v x) (dn h))) ?_
  intro M m v hv
  simp

theorem dbex (i : ℕ) (h : Def (fun M v => R M (tail v) (v 0))) :
    Def (fun M v => ∃ x ∈ v i, R M v x) := by
  refine equiv (dex (R := fun M v x => x ∈ v i ∧ R M v x) (dc (dm 0 (i+1)) h)) ?_
  intro M m v hv
  exact ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩, fun ⟨x,hx,f⟩ => ⟨x,m _ (hv i) _ hx,hx,f⟩⟩

theorem dbal (i : ℕ) (h : Def (fun M v => R M (tail v) (v 0))) :
    Def (fun M v => ∀ x ∈ v i, R M v x) := by
  refine equiv (dn (dbex (R := fun M v x => ¬ R M v x) i (dn h))) ?_
  intro M m v hv
  simp

theorem transfer {M : Set Z} {J : Z → Z} (tm : Trans M) (ej : ClassElem M J)
    (h : Def P) (v : Env) : P Set.univ v ↔ P M (J ∘ v) := by
  obtain ⟨p,hp⟩ := h
  exact (hp _ (fun _ _ _ _ => trivial) _ (fun _ => trivial)).symm.trans
    ((ej.2 p v).trans (hp _ tm _ (fun _ => ej.1 _)))

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

theorem ds (i j : ℕ) : Def (fun _ v => v i ⊆ v j) := by
  simp only [ZFSet.subset_def]
  apply dbal
  apply dm

theorem du (i j k : ℕ) : Def (fun _ v => v i = ({v j, v k} : Z)) := by
  refine equiv (P := fun M v => ∀ x ∈ M, x ∈ v i ↔ x = v j ∨ x = v k) ?_ ?_
  · apply dall
    apply diff
    · apply dm
    · apply dor <;> apply de
  intro M m v a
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

theorem dp (i j k : ℕ) : Def (fun _ v => v i = pair (v j) (v k)) := by
  refine equiv (P := fun _ v => ∃ a ∈ v i, ∃ b ∈ v i,
    a = ({v j,v j} : Z) ∧ b = ({v j,v k} : Z) ∧ v i = ({a,b} : Z)) ?_ ?_
  · repeat' first | apply du | apply dc | apply dbex
  intro _ _ v _
  constructor
  · rintro ⟨a,_,b,_,rfl,rfl,h⟩
    simpa only [pair, pair_eq_singleton] using h
  · intro h
    refine ⟨{v j},?_,{v j,v k},?_,by simp,rfl,h⟩ <;> rw [h,pair,mem_pair] <;> simp

theorem dg (i j k : ℕ) : Def (fun _ v => pair (v i) (v j) ∈ v k) := by
  refine equiv (P := fun _ v => ∃ z ∈ v k, z = pair (v i) (v j)) ?_ ?_
  · apply dbex
    apply dp
  intro _ _ _ _
  simp

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet Order

def Func (D E g : Z) :=
  (∀ x ∈ D, ∃ y ∈ E, pair x y ∈ g) ∧
    ∀ x ∈ D, ∀ y ∈ E, ∀ z ∈ E, pair x y ∈ g → pair x z ∈ g → y = z

def Code (D E g : Z) (f : Z → Z) := (∀ x ∈ D, f x ∈ E) ∧
  ∀ x ∈ D, ∀ y ∈ E, pair x y ∈ g ↔ f x = y

def graph (D E : Z) (f : Z → Z) := pairSep (fun x y => f x = y) D E

theorem graph_code {D E : Z} {f : Z → Z} (hf : ∀ x ∈ D, f x ∈ E) :
    Code D E (graph D E f) f := by
  refine ⟨hf,?_⟩
  intro x hx y hy
  rw [graph,mem_pairSep]
  constructor
  · rintro ⟨u,_,v,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  · exact fun h => ⟨_,hx,_,hy,rfl,h⟩

theorem graph_exact {D E : Z} {f : Z → Z} (hf : ∀ x ∈ D, f x ∈ E) :
    IsFunc D E (graph D E f) := by
  constructor
  · intro u hu
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp hu
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  · intro x hx
    refine ⟨f x,((graph_code hf).2 x hx _ (hf x hx)).mpr rfl,?_⟩
    intro y hy
    obtain ⟨a,_,b,_,e,t⟩ := mem_pairSep.mp hy
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact t.symm

theorem code_func {D E g : Z} {f : Z → Z} (c : Code D E g f) : Func D E g := by
  refine ⟨fun x hx => ⟨_,c.1 x hx,(c.2 _ hx _ (c.1 x hx)).mpr rfl⟩,?_⟩
  intro x hx y hy z hz p q
  exact ((c.2 _ hx _ hy).mp p).symm.trans ((c.2 _ hx _ hz).mp q)

theorem func_code {D E g : Z} (h : Func D E g) : ∃ f, Code D E g f := by
  classical
  choose u hu hu' using h.1
  refine ⟨fun x => if hx : x ∈ D then u x hx else ∅,?_,?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact hu x hx
  · intro x hx y hy
    simp only [dif_pos hx]
    exact ⟨h.2 x hx _ (hu x hx) _ hy (hu' x hx), fun e => e ▸ hu' x hx⟩

theorem df (i j k : ℕ) : Def (fun _ v => Func (v i) (v j) (v k)) := by
  unfold Func
  repeat' first | apply dg | apply de | apply dc | apply di | apply dbal | apply dbex

theorem doOrd (i : ℕ) : Def (fun _ v => (v i).IsOrdinal) := by
  simp only [isOrdinal_iff_forall_mem_isTransitive,IsTransitive]
  repeat' first | apply ds | apply dc | apply dbal

theorem delem {M : Set Z} {J : Z → Z} (tm : Trans M) (ej : ClassElem M J) (a : O) :
    (J a.toZFSet).IsOrdinal :=
  (transfer tm ej (doOrd 0) (fun _ => a.toZFSet)).mp (isOrdinal_toZFSet _)

theorem covers {M : Set Z} {J : Z → Z} (tm : Trans M) (ej : ClassElem M J) (a : O) :
    a.toZFSet ∈ M := by
  have ge : a ≤ (J a.toZFSet).rank := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      refine le_of_forall_lt fun b h => (ih b h).trans_lt (rank_lt_of_mem ?_)
      exact (ej.2 (.mem 0 1) (push b.toZFSet (fun _ => a.toZFSet))).mp
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  rcases ge.eq_or_lt with h|h
  · rw [h,(delem tm ej a).toZFSet_rank_eq]
    exact ej.1 _
  · exact tm _ (ej.1 _) _ ((IsOrdinal.rank_lt_iff_mem (isOrdinal_toZFSet _)
      (delem tm ej a)).mp (by rwa [Ordinal.rank_toZFSet]))

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

def Stage (M : Set Z) (g b y : Z) :=
  ∀ z ∈ M, z ∈ y ↔ ∃ a ∈ b, ∃ x ∈ M, pair a x ∈ g ∧ z ⊆ x

def Stack (M : Set Z) (g b : Z) :=
  ∀ a ∈ b, (∃ x ∈ M, pair a x ∈ g) ∧
    ∀ x ∈ M, pair a x ∈ g → Stage M g a x

def Level (M : Set Z) (b y : Z) :=
  ∃ g ∈ M, Stack M g b ∧ Stage M g b y

theorem dst (i j k : ℕ) : Def (fun M v => Stage M (v i) (v j) (v k)) := by
  unfold Stage
  repeat' first | apply dg | apply ds | apply dm | apply diff | apply dc | apply dbex | apply dall | apply dex

theorem dstk (i j : ℕ) : Def (fun M v => Stack M (v i) (v j)) := by
  unfold Stack
  repeat' first | apply dst | apply dg | apply di | apply dc | apply dbal | apply dall | apply dex

theorem dl (i j : ℕ) : Def (fun M v => Level M (v i) (v j)) := by
  unfold Level
  repeat' first | apply dst | apply dstk | apply dc | apply dex

theorem graph_iff {D E x y : Z} {f : Z → Z} :
    pair x y ∈ graph D E f ↔ x ∈ D ∧ y ∈ E ∧ f x = y := by
  simp only [graph,mem_pairSep,pair_inj]
  constructor
  · rintro ⟨_,hx,_,hy,⟨rfl,rfl⟩,t⟩
    exact ⟨hx,hy,t⟩
  · rintro ⟨hx,hy,t⟩
    exact ⟨_,hx,_,hy,⟨rfl,rfl⟩,t⟩

theorem actualLevel (b : O) : Level Set.univ b.toZFSet (V_ b) := by
  let g := graph b.toZFSet (V_ b) fun x => V_ x.rank
  have spec (a : O) (ha : a < b) : pair a.toZFSet (V_ a) ∈ g :=
    graph_iff.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,
      vonNeumann_mem_of_lt ha,by rw [Ordinal.rank_toZFSet]⟩
  have st (a : O) (ha : a ≤ b) : Stage Set.univ g a.toZFSet (V_ a) := by
    intro z _
    rw [mem_vonNeumann']
    constructor
    · rintro ⟨c,hc,h⟩
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hc,_,trivial,spec c (hc.trans_le ha),h⟩
    · rintro ⟨w,hw,u,_,hu,h⟩
      obtain ⟨c,hc,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      have e := (graph_iff.mp hu).2.2
      rw [Ordinal.rank_toZFSet] at e
      exact ⟨c,hc,e.symm ▸ h⟩
  refine ⟨g,trivial,?_,st b le_rfl⟩
  intro w hw
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
  refine ⟨⟨_,trivial,spec a ha⟩,?_⟩
  intro x _ hx
  have e := (graph_iff.mp hx).2.2
  rw [Ordinal.rank_toZFSet] at e
  exact e ▸ st a ha.le

theorem level_unique {M : Set Z} {b : O} (tm : Trans M) (h : ∀ x ∈ V_ b, x ∈ M)
    {y : Z} (hy : y ∈ M) (l : Level M b.toZFSet y) : y = V_ b := by
  obtain ⟨g,_,hg,st⟩ := l
  suffices ∀ a : O, a ≤ b → ∀ u ∈ M, Stage M g a.toZFSet u → u = V_ a from
    this b le_rfl y hy st
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha u hu hs
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨w,hw,x,hx,hp,f⟩ := (hs z (tm _ hu _ hz)).mp hz
      obtain ⟨c,hc,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      have hcb := hc.trans_le ha
      have e := ih c hc hcb.le _ hx
        ((hg _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hcb)).2 x hx hp)
      exact mem_vonNeumann'.mpr ⟨c,hc,e ▸ f⟩
    · intro hz
      apply (hs z (h _ (vonNeumann_subset_of_le ha hz))).mpr
      obtain ⟨c,hc,hsub⟩ := mem_vonNeumann'.mp hz
      have hcb := hc.trans_le ha
      obtain ⟨⟨x,hx,hp⟩,rest⟩ := hg _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hcb)
      have e := ih c hc hcb.le _ hx (rest _ hx hp)
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hc,x,hx,hp,e.symm ▸ hsub⟩

theorem hasLevel {M : Set Z} {J : Z → Z} (tm : Trans M) (ej : ClassElem M J)
    {b : O} (h : ∀ x ∈ V_ b, x ∈ M) : (V_ b) ∈ M ∧ Level M b.toZFSet (V_ b) := by
  have d : Def (fun N _ => ∀ a ∈ N, IsOrdinal a → ∃ y ∈ N, Level N a y) := by
    apply dall
    apply di
    · apply doOrd
    · apply dex
      apply dl
  have hv : ∀ a ∈ (Set.univ : Set Z), IsOrdinal a → ∃ y ∈ (Set.univ : Set Z),
      Level Set.univ a y := by
    intro a _ ha
    obtain ⟨c,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp ha
    exact ⟨_,trivial,actualLevel c⟩
  obtain ⟨y,hy,l⟩ := (transfer tm ej d (fun _ => ∅)).mp hv b.toZFSet
    (covers tm ej b) (isOrdinal_toZFSet _)
  obtain rfl := level_unique tm h hy l
  exact ⟨hy,l⟩

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet Cardinal Order

def Lim (b : Z) := (∃ x ∈ b, x = x) ∧ ∀ x ∈ b, ∃ y ∈ b, x ∈ y

def Big (M : Set Z) (b Y : Z) :=
  Lim b ∧ (∃ w ∈ b, Lim w) ∧
  ∀ D ∈ Y, ∀ g ∈ M, ¬ (Func b D g ∧
    ∀ x ∈ b, ∀ y ∈ b, ∀ z ∈ D, pair x z ∈ g → pair y z ∈ g → x = y)

theorem dLim (i : ℕ) : Def (fun _ v => Lim (v i)) := by
  unfold Lim
  repeat' first | apply dm | apply de | apply dc | apply dbal | apply dbex

theorem dBig (i j : ℕ) : Def (fun M v => Big M (v i) (v j)) := by
  unfold Big
  repeat' first | apply dLim | apply df | apply dg | apply de | apply dc | apply dn | apply di | apply dbex | apply dbal | apply dall

theorem limit_iff {b : O} : Lim b.toZFSet ↔ IsSuccLimit b := by
  constructor
  · rintro ⟨⟨x,hx,_⟩,h⟩
    obtain ⟨c,hc,_⟩ := Ordinal.mem_toZFSet_iff.mp hx
    refine isSuccLimit_iff_of_orderBot.mpr ⟨ne_bot_of_gt hc, isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro a ha
    obtain ⟨y,hy,h⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    obtain ⟨d,hd,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact (succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp h)).trans_lt hd
  · intro h
    refine ⟨⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (bot_lt_iff_ne_bot.mpr h.ne_bot),rfl⟩,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (h.succ_lt ha),
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ a)⟩

theorem fixed_limit {b : O} (h : (beth b).ord = b) : IsSuccLimit b :=
  h ▸ isSuccLimit_ord (aleph0_le_beth b)

theorem fixed_big {b : O} (M : Set Z) (h : (beth b).ord = b) : Big M b.toZFSet (V_ b) := by
  have hw : Ordinal.omega0 < b := by
    refine lt_of_lt_of_eq (omega0_lt_ord.mpr ?_) h
    rw [← beth_zero]
    exact beth_strictMono (bot_lt_iff_ne_bot.mpr (fixed_limit h).ne_bot)
  refine ⟨limit_iff.mpr (fixed_limit h),⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hw,
    limit_iff.mpr Ordinal.isSuccLimit_omega0⟩,?_⟩
  rintro D hD g _ ⟨hf,inj⟩
  obtain ⟨f,hf⟩ := func_code hf
  let e : b.toZFSet ↪ D :=
    ⟨fun x => ⟨f x.val,hf.1 _ x.property⟩,by
      intro u v huv
      have he : f u.val = f v.val := congrArg Subtype.val huv
      have hfv := hf.1 _ v.property
      exact Subtype.ext (inj _ u.property _ v.property _ hfv
        ((hf.2 _ u.property _ hfv).mpr he) ((hf.2 _ v.property _ hfv).mpr rfl))⟩
  have hle := Cardinal.mk_le_of_injective e.injective
  rw [cardinalMk_coe_sort,cardinalMk_coe_sort,lift_le,Ordinal.card_toZFSet] at hle
  have hc : b.card = beth b := (congrArg Ordinal.card h.symm).trans (card_ord _)
  have hd := (card_mono (subset_vonNeumann_self D))
  rw [card_vonNeumann] at hd
  exact (hd.trans_lt ((preBeth_le_beth _).trans_lt (beth_strictMono
    (mem_vonNeumann.mp hD)))).not_ge (hc ▸ hle)

theorem big_fixed {b : O} (h : Big Set.univ b.toZFSet (V_ b)) : (beth b).ord = b := by
  have low (a : O) (ha : a < b) : preBeth a < b.card := by
    rw [← card_vonNeumann]
    by_contra! le
    have le' : #(b.toZFSet) ≤ #(V_ a) := by
      rw [cardinalMk_coe_sort,cardinalMk_coe_sort,lift_le,Ordinal.card_toZFSet]
      exact le
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le'
    classical
    let f : Z → Z := fun x => if hx : x ∈ b.toZFSet then (e ⟨x,hx⟩).val else ∅
    have hh : ∀ x ∈ b.toZFSet, f x ∈ V_ a := by
      intro x hx
      simpa only [f,dif_pos hx] using (e ⟨x,hx⟩).property
    have c := graph_code hh
    apply h.2.2 _ (vonNeumann_mem_of_lt ha) _ (Set.mem_univ _)
    refine ⟨code_func c,?_⟩
    intro x hx y hy z hz px py
    have eq := ((c.2 x hx z hz).mp px).trans ((c.2 y hy z hz).mp py).symm
    simp only [f,dif_pos hx,dif_pos hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  have hw : Ordinal.omega0 < b := by
    obtain ⟨w,hw,l⟩ := h.2.1
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
    exact (Ordinal.omega0_le_of_isSuccLimit (limit_iff.mp l)).trans_lt ha
  have ha : ℵ₀ < b.card := by
    have he := Ordinal.card_le_card_vonNeumann (Ordinal.omega0 : O)
    rw [Ordinal.card_omega0,card_vonNeumann] at he
    exact he.trans_lt (low _ hw)
  have hsq : (Ordinal.omega0 : O)^2 < b.card.ord := by
    rwa [lt_ord,pow_two,Ordinal.card_mul,Ordinal.card_omega0,aleph0_mul_aleph0]
  apply le_antisymm _ ((ord_strictMono.comp beth_strictMono).le_apply)
  change (beth b).ord ≤ b
  rw [ord_le,← preBeth_of_omega0_sq_le (hsq.le.trans (ord_card_le b))]
  exact (isNormal_preBeth.le_iff_forall_le (limit_iff.mp h.1)).mpr
    (fun a ha => (low a ha).le)

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet Cardinal Order

def High (M : Set Z) (t b : Z) :=
  ∀ g ∈ M, Func t b g → ∃ z ∈ b, ∀ x ∈ t, ∀ y ∈ b, pair x y ∈ g → y ∈ z

theorem dHigh (i j : ℕ) : Def (fun M v => High M (v i) (v j)) := by
  unfold High
  repeat' first | apply df | apply dg | apply dm | apply di | apply dbex | apply dbal | apply dall

theorem cof_high {t b : O} (M : Set Z) (h : t.card < b.cof) :
    High M t.toZFSet b.toZFSet := by
  intro g _ hg
  obtain ⟨f,hf⟩ := func_code hg
  have hv (x : t.toZFSet) : (f x.val).rank < b := by
    simpa only [Ordinal.rank_toZFSet] using rank_lt_of_mem (hf.1 _ x.property)
  obtain ⟨c,hc,bd⟩ := sizeBound (D := t.toZFSet) (b := b) (by rwa [Ordinal.card_toZFSet])
    (fun x => (f x.val).rank) hv
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hc,?_⟩
  intro x hx y hy hp
  apply (IsOrdinal.rank_lt_iff_mem ((isOrdinal_toZFSet b).mem hy)
    (isOrdinal_toZFSet c)).mp
  rw [Ordinal.rank_toZFSet, ← (hf.2 _ hx _ hy).mp hp]
  exact bd ⟨x,hx⟩

theorem high_cof {t b : O} (hb : 0 < b) (h : High Set.univ t.toZFSet b.toZFSet) :
    t.card < b.cof := by
  by_contra! le
  obtain ⟨S,hs,hi⟩ := Order.exists_cof_eq (Set.Iio b)
  rw [Ordinal.cof_Iio,← Ordinal.lift_cof] at hi
  have he : Nonempty (S ↪ t.toZFSet) := by
    apply (Cardinal.le_def _ _).mp
    rw [hi,cardinalMk_coe_sort,Ordinal.card_toZFSet,lift_le]
    exact le
  obtain ⟨e⟩ := he
  have : Nonempty (Set.Iio b) := ⟨⟨0,hb⟩⟩
  have : Nonempty S := hs.nonempty.to_subtype
  let f : S → O := fun i => i.val.val
  classical
  let g : Z → Z := fun x => if hx : x ∈ t.toZFSet then
      (f (Function.invFun e ⟨x,hx⟩)).toZFSet else ∅
  have mem (x) (hx : x ∈ t.toZFSet) : g x ∈ b.toZFSet := by
    simp only [g,dif_pos hx,Ordinal.toZFSet_mem_toZFSet_iff]
    exact (Function.invFun e ⟨x,hx⟩).val.property
  have c := graph_code mem
  obtain ⟨z,hz,u⟩ := h _ (Set.mem_univ _) (code_func c)
  obtain ⟨d,hd,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  obtain ⟨z,hz,hdz⟩ := hs ⟨d,hd⟩
  let i : S := ⟨z,hz⟩
  apply (show d ≤ f i from hdz).not_gt
  have hu := u _ (e i).property _ (mem _ (e i).property)
    ((c.2 _ (e i).property _ (mem _ (e i).property)).mpr rfl)
  simpa only [g,dif_pos (e i).property,Subtype.coe_eta,Function.leftInverse_invFun e.injective i,
    Ordinal.toZFSet_mem_toZFSet_iff] using hu

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

def Reads {I : Z} (D r : Z) (u : I → Z) :=
  (∀ i, u i ∈ D) ∧ ∀ (i : I), ∀ y ∈ D, pair i.val y ∈ r ↔ u i = y

def Change (I D r s i x : Z) :=
  pair i x ∈ s ∧ ∀ k ∈ I, ¬ k = i → ∀ y ∈ D, pair k y ∈ r → pair k y ∈ s

def Frame (I D L : Z) :=
  (∀ r ∈ L, Func I D r) ∧
  ∀ r ∈ L, ∀ i ∈ I, ∀ x ∈ D, ∃ s ∈ L, Change I D r s i x

theorem dchange (i d r s k x : ℕ) :
    Def (fun _ v => Change (v i) (v d) (v r) (v s) (v k) (v x)) := by
  unfold Change
  repeat' first | apply dg | apply de | apply dc | apply dn | apply di | apply dbal

theorem dframe (i d l : ℕ) : Def (fun _ v => Frame (v i) (v d) (v l)) := by
  unfold Frame
  repeat' first | apply dchange | apply df | apply dc | apply dbal | apply dbex

variable {I D E L r s x : Z} {u v : I → Z}

theorem Reads.get (h : Reads D r u) (i : I) : pair i.val (u i) ∈ r :=
  (h.2 _ _ (h.1 i)).mpr rfl

theorem Reads.unique (h : Reads D r u) (h' : Reads D r v) : u = v :=
  funext fun i => (h.2 _ _ (h'.1 i)).mp (h'.get i)

theorem func_reads (h : Func I D r) : ∃ u : I → Z, Reads D r u := by
  obtain ⟨f,hf⟩ := func_code h
  exact ⟨fun i => f i.val,fun i => hf.1 _ i.property,fun i => hf.2 _ i.property⟩

theorem full_reads (h : ∀ i, u i ∈ D) : ∃ r ∈ funs I D, Reads D r u := by
  classical
  let f : Z → Z := fun x => if hx : x ∈ I then u ⟨x,hx⟩ else ∅
  have hf (x : Z) (hx : x ∈ I) : f x ∈ D := by
    simpa only [f,dif_pos hx] using h ⟨x,hx⟩
  refine ⟨_,mem_funs.mpr (graph_exact hf),h,?_⟩
  intro i y hy
  simpa only [f,dif_pos i.property,Subtype.coe_eta] using
    (graph_code hf).2 _ i.property y hy

theorem read_write (hu : Reads D r u) {i : I} (hx : x ∈ D) (hs : Func I D s)
    (h : Change I D r s i.val x) : Reads D s (write u i x) := by
  have hs' (k : I) : write u i x k ∈ D ∧ pair k.val (write u i x k) ∈ s := by
    by_cases e : k = i
    · subst k
      simpa only [write,if_true] using And.intro hx h.1
    · simp only [write,if_neg e]
      exact ⟨hu.1 k,h.2 _ k.property (fun eq => e (Subtype.ext eq)) _ (hu.1 k) (hu.get k)⟩
  refine ⟨fun k => (hs' k).1,?_⟩
  intro k y hy
  refine ⟨hs.2 _ k.property _ (hs' k).1 _ hy (hs' k).2,?_⟩
  rintro rfl
  exact (hs' k).2

theorem full_frame (I D : Z) : Frame I D (funs I D) := by
  constructor
  · intro r hr
    obtain ⟨sub,h⟩ := mem_funs.mp hr
    constructor
    · intro x hx
      obtain ⟨y,hy,_⟩ := h x hx
      exact ⟨_,(pair_mem_prod.mp (sub hy)).2,hy⟩
    · intro x hx y _ z _ hy hz
      exact (h x hx).unique hy hz
  · intro r hr i hi x hx
    classical
    have h := mem_funs.mp hr
    let s := pairSep (fun k y => if k = i then y = x else pair k y ∈ r) I D
    have mem {k y : Z} : pair k y ∈ s ↔ k ∈ I ∧ y ∈ D ∧
        (if k = i then y = x else pair k y ∈ r) := by
      simp only [s,mem_pairSep,pair_inj]
      constructor
      · rintro ⟨_,a,_,b,⟨rfl,rfl⟩,c⟩
        exact ⟨a,b,c⟩
      · rintro ⟨a,b,c⟩
        exact ⟨_,a,_,b,⟨rfl,rfl⟩,c⟩
    refine ⟨s,mem_funs.mpr ⟨?_,?_⟩,mem.mpr ⟨hi,hx,by simp⟩,?_⟩
    · intro z hz
      obtain ⟨k,hk,y,hy,rfl,_⟩ := mem_pairSep.mp hz
      exact pair_mem_prod.mpr ⟨hk,hy⟩
    · intro k hk
      by_cases e : k = i
      · subst k
        exact ⟨x,mem.mpr ⟨hi,hx,by simp⟩,fun y hy => by simpa using (mem.mp hy).2.2⟩
      obtain ⟨y,hy,uniq⟩ := h.2 k hk
      exact ⟨y,mem.mpr ⟨hk,(pair_mem_prod.mp (h.1 hy)).2,by simpa [e] using hy⟩,
        fun z hz => uniq _ (by simpa [e] using (mem.mp hz).2.2)⟩
    · intro k hk ne y hy h
      exact mem.mpr ⟨hk,hy,by simpa [ne] using h⟩

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

def EqualRow (D L X i j : Z) :=
  ∀ r ∈ L, r ∈ X ↔ ∃ x ∈ D, pair i x ∈ r ∧ pair j x ∈ r

def MemberRow (D L X i j : Z) :=
  ∀ r ∈ L, r ∈ X ↔ ∃ x ∈ D, ∃ y ∈ D, pair i x ∈ r ∧ pair j y ∈ r ∧ x ∈ y

def NegRow (L X A : Z) := ∀ r ∈ L, r ∈ X ↔ r ∉ A

def AndRow (L X A B : Z) := ∀ r ∈ L, r ∈ X ↔ r ∈ A ∧ r ∈ B

def SomeRow (I D L X A i : Z) :=
  ∀ r ∈ L, r ∈ X ↔ ∃ x ∈ D, ∃ s ∈ L, Change I D r s i x ∧ s ∈ A

theorem deqrow (d l u i j : ℕ) :
    Def (fun _ v => EqualRow (v d) (v l) (v u) (v i) (v j)) := by
  unfold EqualRow
  repeat' first | apply dg | apply dm | apply dc | apply diff | apply dbal | apply dbex

theorem dmemrow (d l u i j : ℕ) :
    Def (fun _ v => MemberRow (v d) (v l) (v u) (v i) (v j)) := by
  unfold MemberRow
  repeat' first | apply dg | apply dm | apply dc | apply diff | apply dbal | apply dbex

theorem dnegrow (l u a : ℕ) : Def (fun _ v => NegRow (v l) (v u) (v a)) := by
  unfold NegRow
  repeat' first | apply dm | apply dn | apply diff | apply dbal

theorem dandrow (l u a b : ℕ) : Def (fun _ v => AndRow (v l) (v u) (v a) (v b)) := by
  unfold AndRow
  repeat' first | apply dm | apply dc | apply diff | apply dbal

theorem dexrow (k d l u a i : ℕ) :
    Def (fun _ v => SomeRow (v k) (v d) (v l) (v u) (v a) (v i)) := by
  unfold SomeRow
  repeat' first | apply dchange | apply dm | apply dc | apply diff | apply dbal | apply dbex

variable {I D L X A B : Z} {p q : Formula I}

def Table (D L X : Z) (p : Formula I) :=
  ∀ r ∈ L, ∀ u : I → Z, Reads D r u → (r ∈ X ↔ holds D p u)

def truth (D L : Z) (p : Formula I) :=
  L.sep (fun r => ∃ u : I → Z, Reads D r u ∧ holds D p u)

theorem truth_table (D L : Z) (p : Formula I) : Table D L (truth D L p) p := by
  intro r hr u hu
  rw [truth,mem_sep]
  refine ⟨?_,fun h => ⟨hr,u,hu,h⟩⟩
  rintro ⟨_,v,hv,h⟩
  exact (hv.unique hu) ▸ h

theorem row_iff {F : Z → Prop} (fr : Frame I D L)
    (h : ∀ r ∈ L, ∀ u : I → Z, Reads D r u → (holds D p u ↔ F r)) :
    Table D L X p ↔ ∀ r ∈ L, r ∈ X ↔ F r := by
  constructor
  · intro ht r hr
    obtain ⟨u,hu⟩ := func_reads (fr.1 _ hr)
    exact (ht _ hr _ hu).trans (h _ hr _ hu)
  · intro t r hr u hu
    exact (t _ hr).trans (h _ hr _ hu).symm

theorem eq_iff (fr : Frame I D L) (i j : I) :
    Table D L X (.eq i j) ↔ EqualRow D L X i.val j.val := by
  apply row_iff fr
  intro r _ u hu
  rw [holds]
  constructor
  · intro e
    exact ⟨_,hu.1 j,(hu.2 i _ (hu.1 j)).mpr e,hu.get j⟩
  · rintro ⟨x,hx,a,b⟩
    exact ((hu.2 i _ hx).mp a).trans ((hu.2 j _ hx).mp b).symm

theorem mem_iff (fr : Frame I D L) (i j : I) :
    Table D L X (.mem i j) ↔ MemberRow D L X i.val j.val := by
  apply row_iff fr
  intro r _ u hu
  rw [holds]
  constructor
  · intro e
    exact ⟨_,hu.1 i,_,hu.1 j,hu.get i,hu.get j,e⟩
  · rintro ⟨x,hx,y,hy,a,b,e⟩
    rwa [(hu.2 i _ hx).mp a,(hu.2 j _ hy).mp b]

theorem neg_iff (fr : Frame I D L) (hp : Table D L A p) :
    Table D L X (.neg p) ↔ NegRow L X A := by
  apply row_iff fr
  intro r hr u hu
  exact not_congr (hp r hr u hu).symm

theorem and_iff (fr : Frame I D L) (hp : Table D L A p) (hq : Table D L B q) :
    Table D L X (.conj p q) ↔ AndRow L X A B := by
  apply row_iff fr
  intro r hr u hu
  exact and_congr (hp r hr u hu).symm (hq r hr u hu).symm

theorem ex_iff (fr : Frame I D L) (i : I) (hp : Table D L A p) :
    Table D L X (.ex i p) ↔ SomeRow I D L X A i.val := by
  apply row_iff fr
  intro r hr u hu
  rw [holds]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨s,hs,hs'⟩ := fr.2 r hr _ i.property x hx
    exact ⟨x,hx,s,hs,hs',(hp _ hs _ (read_write hu hx (fr.1 _ hs) hs')).mpr h⟩
  · rintro ⟨x,hx,s,hs,k,h⟩
    exact ⟨x,hx,(hp _ hs _ (read_write hu hx (fr.1 _ hs) k)).mp h⟩

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

def Node (G m X Y : Z) := pair m (pair X Y) ∈ G

def Prev (K G m X Y : Z) := ∃ n ∈ m, n ∈ K ∧ Node G n X Y

def Step (I D E L R K G m X Y : Z) :=
  (∃ i ∈ I, ∃ j ∈ I, EqualRow D L X i j ∧ EqualRow E R Y i j) ∨
  (∃ i ∈ I, ∃ j ∈ I, MemberRow D L X i j ∧ MemberRow E R Y i j) ∨
  (∃ A ∈ K, ∃ B ∈ K, Prev K G m A B ∧ NegRow L X A ∧ NegRow R Y B) ∨
  (∃ A ∈ K, ∃ B ∈ K, ∃ C ∈ K, ∃ F ∈ K, Prev K G m A B ∧ Prev K G m C F ∧
    AndRow L X A C ∧ AndRow R Y B F) ∨
  (∃ A ∈ K, ∃ B ∈ K, ∃ i ∈ I, Prev K G m A B ∧ SomeRow I D L X A i ∧ SomeRow I E R Y B i)

def Rules (I D E L R K G : Z) :=
  ∀ m ∈ K, ∀ X ∈ K, ∀ Y ∈ K, Node G m X Y → Step I D E L R K G m X Y

theorem dnode (g m x y : ℕ) : Def (fun _ v => Node (v g) (v m) (v x) (v y)) := by
  refine equiv (P := fun M v => ∃ p ∈ M, p = pair (v x) (v y) ∧ pair (v m) p ∈ v g) ?_ ?_
  · apply dex
    apply dc
    · apply dp
    · apply dg
  intro M h v a
  constructor
  · rintro ⟨p,_,rfl,hp⟩
    exact hp
  · intro hn
    have t := h _ (a g) _ hn
    refine ⟨_,?_,rfl,hn⟩
    exact h _ (h _ t ({v m,pair (v x) (v y)} : Z) (by simp [pair])) _ (by simp)

theorem dprev (k g m x y : ℕ) :
    Def (fun _ v => Prev (v k) (v g) (v m) (v x) (v y)) := by
  unfold Prev
  repeat' first | apply dnode | apply dm | apply dc | apply dbex

set_option maxHeartbeats 900000 in
theorem dstep (i d e l r k g m x y : ℕ) :
    Def (fun _ v => Step (v i) (v d) (v e) (v l) (v r) (v k) (v g) (v m) (v x) (v y)) := by
  unfold Step
  repeat' first | apply dprev | apply deqrow | apply dmemrow | apply dnegrow | apply dandrow | apply dexrow | apply dbex | apply dc | apply dor

theorem drules (i d e l r k g : ℕ) :
    Def (fun _ v => Rules (v i) (v d) (v e) (v l) (v r) (v k) (v g)) := by
  unfold Rules
  repeat' first | apply dbal | apply di | apply dnode | apply dstep

variable {I D E L R K G m X Y : Z}

/-- Each recorded pair of truth sets interprets a common formula. -/
theorem sound (l : Frame I D L) (r : Frame I E R) (h : Rules I D E L R K G)
    (hm : m ∈ K) (hx : X ∈ K) (hy : Y ∈ K) (n : Node G m X Y) :
    ∃ p : Formula I, Table D L X p ∧ Table E R Y p := by
  induction m using ZFSet.inductionOn generalizing X Y with
  | _ m ih =>
    have sub {A B : Z} (ha : A ∈ K) (hb : B ∈ K) (pr : Prev K G m A B) :
        ∃ p : Formula I, Table D L A p ∧ Table E R B p := by
      obtain ⟨u,hu,hk,e⟩ := pr
      exact ih u hu hk ha hb e
    rcases h _ hm _ hx _ hy n with ha|ha|ha|ha|ha
    · obtain ⟨i,hi,j,hj,s,t⟩ := ha
      exact ⟨.eq ⟨i,hi⟩ ⟨j,hj⟩,(eq_iff l _ _).mpr s,(eq_iff r _ _).mpr t⟩
    · obtain ⟨i,hi,j,hj,s,t⟩ := ha
      exact ⟨.mem ⟨i,hi⟩ ⟨j,hj⟩,(mem_iff l _ _).mpr s,(mem_iff r _ _).mpr t⟩
    · obtain ⟨A,a,B,b,pr,s,t⟩ := ha
      obtain ⟨p,u,v⟩ := sub a b pr
      exact ⟨.neg p,(neg_iff l u).mpr s,(neg_iff r v).mpr t⟩
    · obtain ⟨A,a,B,b,C,c,F,f,pr,pr',s,t⟩ := ha
      obtain ⟨p,u,v⟩ := sub a b pr
      obtain ⟨q,w,z⟩ := sub c f pr'
      exact ⟨.conj p q,(and_iff l u w).mpr s,(and_iff r v z).mpr t⟩
    · obtain ⟨A,a,B,b,i,hi,pr,s,t⟩ := ha
      obtain ⟨p,u,v⟩ := sub a b pr
      exact ⟨.ex ⟨i,hi⟩ p,(ex_iff l _ u).mpr s,(ex_iff r _ v).mpr t⟩

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

variable {I D E L R : Z}

def depth : Formula I → ℕ
  | .eq _ _ | .mem _ _ => 0
  | .neg p | .ex _ p => depth p + 1
  | .conj p q => max (depth p) (depth q) + 1

noncomputable def stamp (p : Formula I) := (depth p : O).toZFSet

noncomputable def pool (L R : Z) :=
  (powerset L ∪ powerset R) ∪ (Ordinal.omega0 : O).toZFSet

theorem left_in (D L R : Z) (p : Formula I) : truth D L p ∈ pool L R :=
  mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_powerset.mpr sep_subset))))

theorem right_in (E L R : Z) (p : Formula I) : truth E R p ∈ pool L R :=
  mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_powerset.mpr sep_subset))))

theorem stamp_in (L R : Z) (p : Formula I) : stamp p ∈ pool L R :=
  mem_union.mpr (Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)))

/-- The full family of pairs of truth sets, labelled by formula depth. -/
noncomputable def book (I D E L R : Z) : Z :=
  let K := pool L R
  (prod K (prod K K)).sep fun z =>
    ∃ p : Formula I, z = pair (stamp p) (pair (truth D L p) (truth E R p))

theorem recorded (D E L R : Z) (p : Formula I) :
    Node (book I D E L R) (stamp p) (truth D L p) (truth E R p) := by
  simp only [Node, book, mem_sep, pair_mem_prod]
  exact ⟨⟨stamp_in L R p,left_in D L R p,right_in E L R p⟩,p,rfl⟩

theorem earlier (D E L R : Z) (p q : Formula I) (h : depth p < depth q) :
    Prev (pool L R) (book I D E L R) (stamp q) (truth D L p) (truth E R p) := by
  refine ⟨stamp p,Ordinal.toZFSet_mem_toZFSet_iff.mpr ?_,stamp_in L R p,recorded D E L R p⟩
  exact_mod_cast h

theorem complete (l : Frame I D L) (r : Frame I E R) :
    Rules I D E L R (pool L R) (book I D E L R) := by
  intro m _ X _ Y _ n
  simp only [Node, book, mem_sep] at n
  obtain ⟨p,e⟩ := n.2
  rw [pair_inj,pair_inj] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  cases p with
  | eq i j =>
    exact Or.inl ⟨_,i.property,_,j.property,
      (eq_iff l i j).mp (truth_table _ _ _),(eq_iff r i j).mp (truth_table _ _ _)⟩
  | mem i j =>
    exact Or.inr (Or.inl ⟨_,i.property,_,j.property,
      (mem_iff l i j).mp (truth_table _ _ _),(mem_iff r i j).mp (truth_table _ _ _)⟩)
  | neg p =>
    refine Or.inr (Or.inr (Or.inl ⟨_,left_in D L R p,_,right_in E L R p,
      earlier _ _ _ _ _ _ ?_,(neg_iff l (truth_table _ _ p)).mp (truth_table _ _ _),
      (neg_iff r (truth_table _ _ p)).mp (truth_table _ _ _)⟩))
    exact Nat.lt_succ_self _
  | conj p q =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_,left_in D L R p,_,right_in E L R p,
      _,left_in D L R q,_,right_in E L R q,earlier _ _ _ _ _ _ ?_,earlier _ _ _ _ _ _ ?_,
      (and_iff l (truth_table _ _ p) (truth_table _ _ q)).mp (truth_table _ _ _),
      (and_iff r (truth_table _ _ p) (truth_table _ _ q)).mp (truth_table _ _ _)⟩)))
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact Nat.lt_succ_of_le (le_max_right _ _)
  | ex i p =>
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,left_in D L R p,_,right_in E L R p,
      _,i.property,earlier _ _ _ _ _ _ ?_,(ex_iff l i (truth_table _ _ p)).mp (truth_table _ _ _),
      (ex_iff r i (truth_table _ _ p)).mp (truth_table _ _ _)⟩)))
    exact Nat.lt_succ_self _

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

def Along (I D E g r s : Z) :=
  ∀ i ∈ I, ∀ x ∈ D, ∀ y ∈ E, pair i x ∈ r → pair i y ∈ s → pair x y ∈ g

def MatchAt (I D E g L R X Y : Z) :=
  ∀ r ∈ L, ∀ s ∈ R, Along I D E g r s → (r ∈ X ↔ s ∈ Y)

/-- No set-coded calculation of satisfaction distinguishes matching assignments. -/
def Pres (M : Set Z) (D E g : Z) :=
  ∀ I ∈ M, ∀ L ∈ M, ∀ R ∈ M, ∀ K ∈ M, ∀ G ∈ M,
    Frame I D L → Frame I E R → Rules I D E L R K G →
      ∀ m ∈ K, ∀ X ∈ K, ∀ Y ∈ K, Node G m X Y → MatchAt I D E g L R X Y

theorem dalong (i d e g r s : ℕ) :
    Def (fun _ v => Along (v i) (v d) (v e) (v g) (v r) (v s)) := by
  unfold Along
  repeat' first | apply dg | apply di | apply dbal

theorem dmatch (i d e g l r x y : ℕ) :
    Def (fun _ v => MatchAt (v i) (v d) (v e) (v g) (v l) (v r) (v x) (v y)) := by
  unfold MatchAt
  repeat' first | apply dalong | apply dm | apply diff | apply di | apply dbal

set_option maxHeartbeats 900000 in
theorem dpres (d e g : ℕ) : Def (fun M v => Pres M (v d) (v e) (v g)) := by
  unfold Pres
  repeat' first | apply dframe | apply drules | apply dnode | apply dmatch | apply di | apply dbal | apply dall

variable {D E g : Z} {j : Z → Z}

theorem elem_pres (M : Set Z) (c : Code D E g j) (ej : SetElem D E j) :
    Pres M D E g := by
  intro I _ L _ R _ K _ G _ l r rules m hm X hx Y hy nd a ha b hb hab
  obtain ⟨p,hp,hq⟩ := sound l r rules hm hx hy nd
  obtain ⟨u,hu⟩ := func_reads (l.1 _ ha)
  obtain ⟨v,hv⟩ := func_reads (r.1 _ hb)
  have eq : j ∘ u = v := by
    funext i
    exact (c.2 _ (hu.1 i) _ (hv.1 i)).mp
      (hab _ i.property _ (hu.1 i) _ (hv.1 i) (hu.get i) (hv.get i))
  rw [hp _ ha u hu,hq _ hb v hv,ej.2 I p u hu.1,eq]

theorem pres_elem (c : Code D E g j) (h : Pres Set.univ D E g) : SetElem D E j := by
  refine ⟨c.1,?_⟩
  intro I p u hu
  obtain ⟨r,hr,r'⟩ := full_reads hu
  have hv (i : I) : (j ∘ u) i ∈ E := c.1 _ (hu i)
  obtain ⟨s,hs,s'⟩ := full_reads hv
  have a : Along I D E g r s := by
    intro i hi x hx y hy px py
    apply (c.2 _ hx _ hy).mpr
    rw [← (r'.2 ⟨i,hi⟩ _ hx).mp px,← (s'.2 ⟨i,hi⟩ _ hy).mp py]
    rfl
  have w := h I trivial _ trivial _ trivial _ trivial _ trivial (full_frame I D)
    (full_frame I E) (complete (full_frame I D) (full_frame I E)) _
    (stamp_in _ _ p) _ (left_in D _ _ p) _ (right_in E _ _ p)
    (recorded D E _ _ p) r hr s hs a
  exact ((truth_table _ _ p r hr u r').symm.trans w).trans (truth_table _ _ p s hs _ s')

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet Cardinal Order

def Data (M : Set Z) (t k a b h D E g : Z) :=
  t ∈ k ∧ k ∈ a ∧ a ∈ h ∧ h ∈ b ∧ IsOrdinal b ∧
  Level M a D ∧ Level M b E ∧ Big M b E ∧ High M t b ∧ g ∈ E ∧
  Func D E g ∧ Pres M D E g ∧ pair k h ∈ g ∧ ∀ x ∈ k, pair x x ∈ g

def Witness (M : Set Z) (t k : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, ∃ h ∈ M, ∃ D ∈ M, ∃ E ∈ M, ∃ g ∈ M, Data M t k a b h D E g

set_option maxHeartbeats 700000 in
theorem ddata (t k a b h d e g : ℕ) :
    Def (fun M v => Data M (v t) (v k) (v a) (v b) (v h) (v d) (v e) (v g)) := by
  unfold Data
  repeat' first | apply dm | apply doOrd | apply dl | apply dBig | apply dHigh | apply df | apply dpres | apply dg | apply dc | apply dbal

theorem dwit (t k : ℕ) : Def (fun M v => Witness M (v t) (v k)) := by
  unfold Witness
  repeat' first | apply ddata | apply dex

theorem dbelow : Def (fun M v => ∃ x ∈ v 0, Witness M (v 1) x) := by
  apply dbex
  apply dwit

variable {k t a b : O} {j : Z → Z}

theorem graph_inside (h : Input k a b j) (bd : Bounded a b j) :
    graph (V_ a) (V_ b) j ∈ V_ b := by
  obtain ⟨c,hc,f⟩ := bd
  have lim := fixed_limit h.2.2.2
  have sub : graph (V_ a) (V_ b) j ⊆ powerset (powerset ((V_ a) ∪ (V_ c))) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl,e⟩ := mem_pairSep.mp hz
    have : pair x y ∈ graph (V_ a) (V_ c) j :=
      graph_iff.mpr ⟨hx,e ▸ f x hx,e⟩
    unfold graph pairSep at this
    exact sep_subset this
  apply mem_vonNeumann_of_subset sub
  rw [mem_vonNeumann,rank_powerset,rank_powerset,rank_union,rank_vonNeumann,rank_vonNeumann]
  exact lim.succ_lt (lim.succ_lt (max_lt (heights h) hc))

theorem graph_bounded {g : Z} (c : Code (V_ a) (V_ b) g j) (hg : g ∈ V_ b) :
    Bounded a b j := by
  refine ⟨_,mem_vonNeumann.mp hg,?_⟩
  intro x hx
  have hp := (c.2 x hx _ (c.1 x hx)).mpr rfl
  have h1 : j x ∈ ({x,j x} : Z) := mem_pair.mpr (Or.inr rfl)
  have h2 : ({x,j x} : Z) ∈ pair x (j x) := mem_pair.mpr (Or.inr rfl)
  exact mem_vonNeumann.mpr ((rank_lt_of_mem h1).trans
    ((rank_lt_of_mem h2).trans (rank_lt_of_mem hp)))

theorem of_case {M : Set Z} {J : Z → Z} (tm : Trans M) (ej : ClassElem M J)
    (inc : ∀ x ∈ V_ b, x ∈ M) (p : Case t k a b j) :
    Witness M t.toZFSet k.toZFSet := by
  obtain ⟨h,crit,tk,cf,bd⟩ := p
  obtain ⟨u,au,eq⟩ := h.2.2.1
  have ub : u < b := zmem.mp (eq ▸ h.2.1.1 _ (zmem.mpr h.1) : u.toZFSet ∈ V_ b)
  have ab := heights h
  have g := graph_code h.2.1.1
  have m := graph_inside h bd
  obtain ⟨ma,la⟩ := hasLevel tm ej (b := a) (fun x hx => inc _ (vonNeumann_subset_of_le ab.le hx))
  obtain ⟨mb,lb⟩ := hasLevel tm ej inc
  refine ⟨_,covers tm ej a,_,covers tm ej b,_,covers tm ej u,_,ma,_,mb,_,inc _ m,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr tk,Ordinal.toZFSet_mem_toZFSet_iff.mpr h.1,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr au,Ordinal.toZFSet_mem_toZFSet_iff.mpr ub,
    isOrdinal_toZFSet b,la,lb,fixed_big _ h.2.2.2,cof_high _ cf,m,code_func g,
    elem_pres _ g h.2.1,(g.2 _ (zmem.mpr h.1) _ (zmem.mpr ub)).mpr eq,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  have ia := hi.trans h.1
  exact (g.2 _ (zmem.mpr ia) _ (zmem.mpr (ia.trans ab))).mpr (crit i hi)

end OMA.S_mo_484007

namespace OMA.S_mo_484007

open ZFSet

variable {t k a b : O} {j : Z → Z}

theorem to_case (w : Witness Set.univ t.toZFSet k.toZFSet) :
    ∃ a b j, Case t k a b j := by
  obtain ⟨a,_,b,_,u,_,D,hd,E,he,g,_,tk,ka,au,ub,bo,la,lb,big,high,hg,funG,pr,eq,crit⟩ := w
  obtain ⟨β,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp bo
  obtain ⟨η,hη,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ub
  obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp au
  obtain rfl := level_unique (fun _ _ _ _ => trivial) (fun _ _ => trivial) hd la
  obtain rfl := level_unique (fun _ _ _ _ => trivial) (fun _ _ => trivial) he lb
  obtain ⟨f,c⟩ := func_code funG
  have hk := Ordinal.toZFSet_mem_toZFSet_iff.mp ka
  have ht := Ordinal.toZFSet_mem_toZFSet_iff.mp tk
  have jump := (c.2 _ (zmem.mpr hk) _ (zmem.mpr hη)).mp eq
  refine ⟨α,β,f,⟨hk,pres_elem c pr,⟨η,hα,jump⟩,big_fixed big⟩,?_,ht,
    high_cof (lt_trans (bot_le.trans_lt hk) (hα.trans hη)) high,graph_bounded c hg⟩
  intro i hi
  have ia := hi.trans hk
  exact (c.2 _ (zmem.mpr ia) _ (zmem.mpr (ia.trans (hα.trans hη)))).mp
    (crit _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi))

/-- An extension yields an instance at a strictly smaller critical point. -/
theorem decrease (p : Case t k a b j) (e : Extends a b j) :
    ∃ i < k, ∃ a b j, Case t i a b j := by
  obtain ⟨M,J,tm,ej,inc,agree⟩ := e
  have w := of_case tm ej inc p
  have htk := p.2.2.1
  have hka := p.1.1
  obtain ⟨u,hu,eq⟩ := p.1.2.2.1
  have jt : J t.toZFSet = t.toZFSet :=
    (agree _ (zmem.mpr (htk.trans hka))).trans (p.2.1 _ htk)
  have jk : J k.toZFSet = u.toZFSet := (agree _ (zmem.mpr hka)).trans eq
  have refl := transfer tm ej dbelow (push k.toZFSet (fun _ => t.toZFSet))
  change (∃ x ∈ k.toZFSet, Witness Set.univ t.toZFSet x) ↔
    ∃ x ∈ J k.toZFSet, Witness M (J t.toZFSet) x at refl
  rw [jt,jk] at refl
  obtain ⟨x,hx,h⟩ := refl.mpr ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (hka.trans hu),w⟩
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact ⟨i,hi,to_case h⟩

theorem counter (p : Case t k a b j) :
    ∃ c d e f, Case t c d e f ∧ ¬ Extends d e f := by
  induction k using WellFoundedLT.induction generalizing a b j with
  | ind k ih =>
    by_cases h : Extends a b j
    · obtain ⟨i,hi,a,b,j,q⟩ := decrease p h
      exact ih i hi q
    · exact ⟨_,_,_,_,p,h⟩

end OMA.S_mo_484007

open OMA.S_mo_484007
open Cardinal ZFSet

theorem OMA.solution : type_of% @OMA.S_mo_484007.main := by
  refine ⟨fun _ _ _ _ h => ⟨smallSource h,regularSource h⟩,?_⟩
  intro t
  constructor
  · rintro ⟨k,a,b,j,p⟩
    exact counter p
  · rintro ⟨k,a,b,j,p,_⟩
    exact ⟨k,a,b,j,p⟩
