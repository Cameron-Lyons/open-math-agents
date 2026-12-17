import OMAStatements.S_mo_365877

namespace OMA.S_mo_365877

variable {A : Type} {M N K : Model A} {n m : ℕ} {p : Fm A} {s : Set A} {v w : A → A}

theorem finiteVars (p : Fm A) : (vars p).Finite := by
  induction p with
  | eq x y => exact (Set.finite_singleton y).insert x
  | atom r xs => exact List.finite_toSet xs
  | neg p ih => exact ih
  | both p q h g => exact h.union g
  | ex u p ih => exact ih.sdiff
  | sub f p ih => exact ih.image f.run

theorem valid.down (h : valid M s v) {t : Set A} (ht : t ⊆ s) : valid M t v :=
  fun x hx => h x (ht hx)

theorem valid.up (h : valid M s v) (inc : M.dom ⊆ N.dom) : valid N s v :=
  fun x hx => inc (h x hx)

theorem valid.rename {f : Change A} (h : valid M (vars (Fm.sub f p)) v) :
    valid M (vars p) (v ∘ f.run) := fun x hx => h _ ⟨x,hx,rfl⟩

theorem valid.bind {u : Block A} (h : valid M (vars (Fm.ex u p)) v)
    (e : ∀ x, x ∉ u.val → w x = v x) (g : valid M u.val w) : valid M (vars p) w := by
  intro x hx
  by_cases hu : x ∈ u.val
  · exact g x hu
  rw [e x hu]
  exact h x ⟨hx,hu⟩

theorem changeEnv (M : Model A) (p : Fm A) (h : ∀ x ∈ vars p, v x = w x) :
    sat M p v ↔ sat M p w := by
  classical
  induction p generalizing v w with
  | eq a b =>
    exact iff_of_eq (congrArg₂ Eq (h a (Or.inl rfl)) (h b (Or.inr rfl)))
  | atom r xs => exact iff_of_eq (congrArg (M.rel r) (List.map_congr_left h))
  | neg p ih => exact not_congr (ih h)
  | both p q ih jh =>
    exact and_congr (ih (fun _ hx => h _ (Or.inl hx))) (jh (fun _ hx => h _ (Or.inr hx)))
  | sub f p ih => exact ih (fun x hx => h _ ⟨x,hx,rfl⟩)
  | ex u p ih =>
    have dir (a b : A → A) (eq : ∀ x ∈ vars p \ u.val, a x = b x)
        (ha : sat M (.ex u p) a) : sat M (.ex u p) b := by
      obtain ⟨t,ht,hv,hs⟩ := ha
      let z (x) := if x ∈ u.val then t x else b x
      refine ⟨z,fun x hx => if_neg hx,?_,(ih (v := t) (w := z) ?_).mp hs⟩
      · intro x hx
        exact (show z x = t x from if_pos hx).symm ▸ hv x hx
      · intro x hx
        by_cases e : x ∈ u.val
        · exact (if_pos e).symm
        · exact (ht x e).trans ((eq x ⟨hx,e⟩).trans (if_neg e).symm)
    exact ⟨dir v w h,dir w v (fun x hx => (h x hx).symm)⟩

theorem closed.any (h : closed p) (M : Model A) (v : A → A) : sat M p v ↔ holds M p :=
  changeEnv M p (fun _ hx => False.elim ((show _ ∈ (∅ : Set A) from h ▸ hx).elim))

theorem closed.valid (h : closed p) (M : Model A) (v : A → A) : valid M (vars p) v := by
  unfold closed at h
  rw [h]
  exact fun _ hx => hx.elim

theorem agrees.lower (h : agrees n M N) (le : m ≤ n) : agrees m M N :=
  fun p d => h p (d.trans le)

theorem agrees.middle (h : agrees n M K) (g : agrees n N K) (inc : M.dom ⊆ N.dom) :
    agrees n M N := fun p d v hv => (h p d v hv).trans (g p d v (hv.up inc)).symm

theorem sameTheory.lower (h : sameTheory n M N) (le : m ≤ n) : sameTheory m M N :=
  fun p c d => h p c (d.trans le)

theorem sameTheory.flip (h : sameTheory n M N) : sameTheory n N M :=
  fun p c d => (h p c d).symm

theorem sameTheory.chain (h : sameTheory n M N) (g : sameTheory n N K) : sameTheory n M K :=
  fun p c d => (h p c d).trans (g p c d)

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {A : Type} {M N K : Model A} {n : ℕ}

/-- One extra level of correctness at the earlier rank guarantees
agreement to that extra level with an intermediate rank. -/
theorem between (h : agrees (n+1) M K) (g : agrees n N K)
    (mn : M.dom ⊆ N.dom) (nk : N.dom ⊆ K.dom) : agrees (n+1) M N := by
  intro p
  induction p with
  | eq x y => exact fun _ _ _ => Iff.rfl
  | atom r l =>
    exact fun _ v hv => ((h.lower (Nat.le_succ n)).middle g mn) (.atom r l)
      (Nat.zero_le _) v hv
  | neg p ih => exact fun d v hv => not_congr (ih d v hv)
  | sub f p ih => exact fun d v hv => ih d _ hv.rename
  | both p q ih jh =>
    intro d v hv
    have le : max (depth p) (depth q) ≤ n+1 := d
    exact and_congr (ih (le_trans (le_max_left _ _) le) v (hv.down Set.subset_union_left))
      (jh (le_trans (le_max_right _ _) le) v (hv.down Set.subset_union_right))
  | ex u p _ =>
    intro d v hv
    have dp : depth p ≤ n := Nat.le_of_succ_le_succ d
    constructor
    · rintro ⟨t,e,ht,st⟩
      exact ⟨t,e,ht.up mn,((h.lower (Nat.le_succ n)).middle g mn p dp t
        (hv.bind e ht)).mp st⟩
    · rintro ⟨t,e,ht,st⟩
      apply (h (.ex u p) d v hv).mpr
      exact ⟨t,e,ht.up nk,(g p dp t ((hv.up mn).bind e ht)).mp st⟩

theorem atNames (h : ∀ p, depth p ≤ n → vars p ⊆ M.dom → (holds M p ↔ holds N p)) :
    agrees n M N := by
  classical
  intro p d v hv
  let f : Change A := ⟨fun x => if x ∈ vars p then v x else x,by
    apply (finiteVars p).subset
    intro x hx
    by_contra no
    exact hx (if_neg no)⟩
  have e (x) (hx : x ∈ vars p) : (id ∘ f.run) x = v x := if_pos hx
  have inc : vars (.sub f p) ⊆ M.dom := by
    rintro _ ⟨x,hx,rfl⟩
    exact (show f.run x = v x from e x hx).symm ▸ hv x hx
  exact (changeEnv M p e).symm.trans ((h (.sub f p) d inc).trans (changeEnv N p e))

def signed (b : Prop) (p : Fm A) [Decidable b] : Fm A := if b then p else p.neg

theorem signedFacts {p : Fm A} {b : Prop} [Decidable b] :
    vars (signed b p) = vars p ∧ depth (signed b p) = depth p ∧
    ∀ M, holds M (signed b p) ↔ (holds M p ↔ b) := by
  by_cases hb : b
  · rw [signed,if_pos hb]
    exact ⟨rfl,rfl,fun M => by simp [hb]⟩
  rw [signed,if_neg hb]
  exact ⟨rfl,rfl,fun M => by change ¬holds M p ↔ _;simp [hb]⟩

theorem agreeByPositive (h : ∀ p, depth p ≤ n → vars p ⊆ M.dom → holds M p → holds N p) :
    agrees n M N := by
  apply atNames
  intro p d hp
  refine ⟨h p d hp,?_⟩
  intro hn
  by_contra hm
  exact h (.neg p) d hp hm hn

theorem allSentences (h : ∀ p, closed p → holds M p → holds N p) (p) (c : closed p) :
    holds M p ↔ holds N p := by
  refine ⟨h p c,?_⟩
  intro hn
  by_contra hm
  exact h (.neg p) c hm hn

end OMA.S_mo_365877

namespace OMA.S_mo_365877

open scoped Classical

variable {A I : Type} [LinearOrder I] {L : Library I A} {M : Model A}
  {n : ℕ} {Γ : Set (Fm A)}

theorem onlyClosed (L : Library I A) (sent : ∀ p ∈ Γ, closed p)
    (good : ∀ F : Finset (Fm A), (↑F : Set (Fm A)) ⊆ Γ →
      ∃ N, ok L.T L.small N ∧ ∀ p ∈ F, holds N p) :
    ok L.T L.small (L.build ∅ Γ) ∧ models (L.build ∅ Γ) Γ := by
  have fs : possible L.T L.small Γ := by
    intro F hf
    obtain ⟨N,hN,h⟩ := good F hf
    exact ⟨N,hN,id,fun p hp => ⟨(sent p (hf hp)).valid N id,h p hp⟩⟩
  have hh := L.compact ∅ Γ L.empty (fun p hp => (sent p hp).subset)
    (fun _ h => h.elim) fs
  exact ⟨hh.1,hh.2.2.2⟩

theorem noHit (D : Search L) (n : ℕ) (M : Model A) (h : ok L.T L.small M) :
    ¬ ∃ k, D.seen n k M := by
  intro ex
  let k := Nat.find ex
  have hk : D.seen n k M := Nat.find_spec ex
  have e := (D.sound n k M h hk).symm.trans (D.diagonal n k M h hk
    (fun j lt => Nat.find_min ex lt))
  exact (iff_not_self e)

theorem canChooseBit (D : Search L) (n : ℕ) (b : Prop) (p : Fm A)
    (c : closed p) (d : depth p ≤ n) (h : ok L.T L.small M) (t : holds M p) :
    ∃ N, ok L.T L.small N ∧ holds N p ∧ (holds N (D.test n) ↔ b) := by
  by_contra no
  have bad (N) (good : ok L.T L.small N) (hN : holds N p) :
      holds N (D.test n) ↔ ¬b := by
    have ne : ¬ (holds N (D.test n) ↔ b) := fun e => no ⟨N,good,hN,e⟩
    tauto
  exact noHit D n M h (D.complete n p (¬b) c d bad M h t)

def asks (D : Search L) (n : ℕ) (M : Model A) (b : Prop) : Set (Fm A) :=
  {p | (closed p ∧ depth p ≤ n ∧ holds M p) ∨ p = signed b (D.test n)}

private theorem finitePart (D : Search L) (b : Prop) (F : Finset (Fm A))
    (h : (↑F : Set (Fm A)) ⊆ asks D n M b) :
    ∃ p, closed p ∧ depth p ≤ n ∧ holds M p ∧
      ∀ N, holds N p → (holds N (D.test n) ↔ b) → ∀ q ∈ F, holds N q := by
  induction F using Finset.induction_on with
  | empty =>
    let a : Fm A := .atom 0 []
    have c : closed a := Set.eq_empty_of_forall_notMem (fun _ => List.not_mem_nil)
    refine ⟨.neg (.both a (.neg a)),?_,Nat.zero_le _,?_,fun _ _ _ _ hq =>
      (Finset.notMem_empty _ hq).elim⟩
    · change vars a ∪ vars a = ∅
      rw [show vars a = ∅ from c,Set.union_empty]
    · exact fun e => e.2 e.1
  | @insert q F _ ih =>
    obtain ⟨p,hp,dp,tp,use⟩ := ih (fun z hz => h (Finset.mem_insert_of_mem hz))
    have qmem := h (Finset.mem_insert_self q F)
    rcases qmem with ⟨cq,dq,tq⟩|eq
    · refine ⟨.both p q,?_,max_le dp dq,⟨tp,tq⟩,?_⟩
      · change vars p ∪ vars q = ∅
        rw [show vars p = ∅ from hp,show vars q = ∅ from cq,Set.union_empty]
      intro N hn bit z hz
      rcases Finset.mem_insert.mp hz with rfl|h'
      · exact hn.2
      · exact use N hn.1 bit z h'
    · refine ⟨p,hp,dp,tp,?_⟩
      intro N hn bit z hz
      rcases Finset.mem_insert.mp hz with rfl|h'
      · rw [eq]
        exact (signedFacts.2.2 N).mpr bit
      · exact use N hn bit z h'

def turn (D : Search L) (n : ℕ) (M : Model A) (b : Prop) : Model A :=
  L.build ∅ (asks D n M b)

theorem turn_ok (D : Search L) (n : ℕ) (b : Prop) (h : ok L.T L.small M) :
    ok L.T L.small (turn D n M b) ∧ sameTheory n M (turn D n M b) ∧
    (holds (turn D n M b) (D.test n) ↔ b) := by
  have c : ∀ p ∈ asks D n M b, closed p := by
    rintro p (⟨h,_⟩|e)
    · exact h
    · rw [e]
      unfold closed
      rw [signedFacts.1]
      exact D.closedTest n
  have h' := onlyClosed L c (by
    intro F hf
    obtain ⟨p,cp,d,t,u⟩ := finitePart D b F hf
    obtain ⟨N,hN,a,v⟩ := canChooseBit D n b p cp d h t
    exact ⟨N,hN,u N a v⟩)
  refine ⟨h'.1,?_,(signedFacts.2.2 _).mp (h'.2 _ (Or.inr rfl))⟩
  intro p cp d
  constructor
  · exact fun t => h'.2 p (Or.inl ⟨cp,d,t⟩)
  · intro ht
    by_contra no
    exact h'.2 p.neg (Or.inl ⟨cp,d,no⟩) ht

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {I A B : Type} [LinearOrder I] {L : Library I A} (D : Search L)

theorem enough (k : ℕ) : k+1 ≤ budget D k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (Nat.succ_le_succ ih).trans (le_max_left _ _)

theorem more (k : ℕ) : budget D k ≤ budget D (k+1) :=
  (Nat.le_succ _).trans (le_max_left _ _)

def walk (b : ℕ → Prop) : ℕ → Model A
  | 0 => L.base
  | n+1 => turn D (budget D n) (walk b n) (b n)

variable (b : ℕ → Prop)

theorem walk_ok (n : ℕ) : ok L.T L.small (walk D b n) := by
  induction n with
  | zero => exact L.base_ok
  | succ n ih => exact (turn_ok D (budget D n) (b n) ih).1

theorem freeze {n m : ℕ} (le : n ≤ m) :
    sameTheory (budget D n) (walk D b n) (walk D b m) := by
  induction m,le using Nat.le_induction with
  | base => exact fun _ _ _ => Iff.rfl
  | succ m hm ih =>
    have h := (turn_ok D (budget D m) (b m) (walk_ok D b m)).2.1
    exact ih.chain (h.lower (monotone_nat_of_le_succ (more D) hm))

def settled : Set (Fm A) := {p | closed p ∧ ∃ k, ∀ m ≥ k, holds (walk D b m) p}

def target : Model A := L.build ∅ (settled D b)

theorem target_facts : ok L.T L.small (target D b) ∧ models (target D b) (settled D b) := by
  classical
  apply onlyClosed L (fun _ h => h.1)
  intro F hf
  have hh : ∃ k, ∀ m ≥ k, ∀ p ∈ F, holds (walk D b m) p := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,fun _ _ p h => (Finset.notMem_empty p h).elim⟩
    | @insert p F _ ih =>
      obtain ⟨i,hi⟩ := ih (fun _ h => hf (Finset.mem_insert_of_mem h))
      obtain ⟨j,hj⟩ := (hf (Finset.mem_insert_self p F)).2
      refine ⟨max i j,?_⟩
      intro m hm q hq
      rcases Finset.mem_insert.mp hq with rfl|h
      · exact hj m ((le_max_right _ _).trans hm)
      · exact hi m ((le_max_left _ _).trans hm) q h
  obtain ⟨k,hk⟩ := hh
  exact ⟨_,walk_ok D b k,hk k le_rfl⟩

theorem target_match (k : ℕ) :
    sameTheory (budget D k) (walk D b k) (target D b) := by
  intro p c d
  have forward (q : Fm A) (cq : closed q) (dq : depth q ≤ budget D k)
      (h : holds (walk D b k) q) : holds (target D b) q :=
    (target_facts D b).2 q ⟨cq,k,fun m le => (freeze D b le q cq dq).mp h⟩
  refine ⟨forward p c d,?_⟩
  intro ht
  by_contra h
  exact forward p.neg c d h ht

theorem target_message (k : ℕ) : holds (target D b) (message D k) ↔ b k := by
  have h := target_match D b (k+1) (message D k) (D.closedTest _) (le_max_right _ _)
  exact h.symm.trans (turn_ok D (budget D k) (b k) (walk_ok D b k)).2.2

theorem samePrefix {c : ℕ → Prop} {n : ℕ} (h : ∀ i < n, b i ↔ c i) :
    walk D b n = walk D c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),propext (h n (Nat.lt_succ_self n))]

variable (S : Source I B)

def bits (i : I) (k : ℕ) := holds (S.rank i) (S.bit k)
def want (i : I) := target D (bits S i)

theorem want_more {i j : I} {n : ℕ} (h : agrees n (S.rank i) (S.rank j)) :
    sameTheory (n+1) (want D S i) (want D S j) := by
  have e : walk D (bits S i) n = walk D (bits S j) n := by
    apply samePrefix
    intro k hk
    exact h _ ((S.cost k).trans hk) id ((S.sentence k).valid _ _)
  have g := target_match D (bits S i) n
  rw [e] at g
  exact (g.flip.chain (target_match D (bits S j) n)).lower (enough D n)

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {I A B : Type} [LinearOrder I] {L : Library I A}

def old (m : I → Model A) (i : I) : Set A := {x | ∃ j, j < i ∧ x ∈ (m j).dom}

structure Stage (D : Search L) (S : Source I B) (m : I → Model A) (i : I) : Prop where
  good : ok L.T L.small (m i)
  exactTheory : ∀ p, closed p → (holds (want D S i) p ↔ holds (m i) p)
  includes : old m i ⊆ (m i).dom
  grows : ∃ x ∈ (m i).dom, x ∉ old m i
  matchAt : ∀ j < i, ∀ n, agrees n (S.rank j) (S.rank i) → agrees n (m j) (m i)

/-- One finite demand transmitted from stage i to the new stage k. -/
structure Need (S : Source I B) (m : I → Model A) (k : I) where
  i : I
  n : ℕ
  p : Fm A
  earlier : i < k
  key : agrees n (S.rank i) (S.rank k)
  cost : depth p ≤ n
  scope : vars p ⊆ (m i).dom
  fact : holds (m i) p

variable {D : Search L} {S : Source I B} {m : I → Model A} {k : I}

def Prior (D : Search L) (S : Source I B) (m : I → Model A) (k : I) :=
  ∀ i, i < k → Stage D S m i

theorem Prior.incl (pr : Prior D S m k) {i j : I} (le : i ≤ j) (lt : j < k) :
    (m i).dom ⊆ (m j).dom := by
  rcases le.eq_or_lt with rfl|h
  · exact Set.Subset.rfl
  exact fun x hx => (pr j lt).includes ⟨i,h,hx⟩

theorem Prior.link (pr : Prior D S m k) {i j : I} (le : i ≤ j) (lt : j < k)
    {n} (a : agrees n (S.rank i) (S.rank j)) : agrees n (m i) (m j) := by
  rcases le.eq_or_lt with rfl|h
  · exact fun _ _ _ _ => Iff.rfl
  exact (pr j lt).matchAt _ h n a

def meets (N : Model A) (v : A → A) (p : Fm A) := valid N (vars p) v ∧ sat N p v

theorem meets.keep {N : Model A} {p : Fm A} {v w : A → A}
    (h : meets N v p) (eq : ∀ a ∈ vars p, w a = v a) : meets N w p :=
  ⟨fun a ha => (eq a ha).symm ▸ h.1 a ha,(changeEnv _ p eq).mpr h.2⟩

/-- Quantify all parameters. The rank cost of this move is one,
even for an unbounded finite number of names. -/
theorem singleNeed (pr : Prior D S m k) (d : Need S m k) :
    ∃ v, meets (want D S k) v d.p := by
  let q := Fm.ex ⟨vars d.p,finiteVars d.p⟩ d.p
  have c : closed q := Set.sdiff_self
  have left : holds (m d.i) q := ⟨id,fun _ _ => rfl,d.scope,d.fact⟩
  have right := (want_more D S d.key q c (Nat.succ_le_succ d.cost)).mp
    (((pr d.i d.earlier).exactTheory q c).mpr left)
  obtain ⟨v,_,hv,hs⟩ := right
  exact ⟨v,hv,hs⟩

/-- Combine the last two demands in stage order. Restoring any
bound variables leaves untouched all names through the earlier stage. -/
theorem mergeNeeds (pr : Prior D S m k) (d e : Need S m k) (le : d.i ≤ e.i) :
    ∃ f : Need S m k, ∀ (N : Model A) v, meets N v f.p →
      ∃ w, meets N w d.p ∧ meets N w e.p ∧ ∀ x ∈ (m d.i).dom, w x = v x := by
  have inc := pr.incl le e.earlier
  rcases le_or_gt d.n e.n with low|high
  · have r := d.key.middle (e.key.lower low) (S.mono _ _ le)
    have t := (pr.link le e.earlier r d.p d.cost id d.scope).mp d.fact
    let f : Need S m k :=
      ⟨e.i,e.n,.both d.p e.p,e.earlier,e.key,max_le (d.cost.trans low) e.cost,
        Set.union_subset (d.scope.trans inc) e.scope,⟨t,e.fact⟩⟩
    refine ⟨f,?_⟩
    intro N v h
    exact ⟨v,⟨h.1.down Set.subset_union_left,h.2.1⟩,
      ⟨h.1.down Set.subset_union_right,h.2.2⟩,fun _ _ => rfl⟩
  · let u : Block A := ⟨vars e.p \ (m d.i).dom,(finiteVars e.p).sdiff⟩
    let q := Fm.ex u e.p
    have sq : vars q ⊆ (m d.i).dom := by
      rintro x ⟨hx,hn⟩
      exact Classical.byContradiction (fun no => hn ⟨hx,no⟩)
    have tq : holds (m e.i) q :=
      ⟨id,fun _ _ => rfl,fun _ hx => e.scope hx.1,e.fact⟩
    have cq : depth q ≤ e.n + 1 := Nat.succ_le_succ e.cost
    have r := between (d.key.lower high) e.key (S.mono _ _ le) (S.mono _ _ e.earlier.le)
    have t := (pr.link le e.earlier r q cq id sq).mpr tq
    let f : Need S m k :=
      ⟨d.i,d.n,.both d.p q,d.earlier,d.key,max_le d.cost (cq.trans high),
        Set.union_subset d.scope sq,⟨d.fact,t⟩⟩
    refine ⟨f,?_⟩
    intro N v h
    have prior : meets N v d.p := ⟨h.1.down Set.subset_union_left,h.2.1⟩
    have vq : valid N (vars (.ex u e.p)) v := h.1.down Set.subset_union_right
    obtain ⟨w,eq,hw,sw⟩ := (show sat N (.ex u e.p) v from h.2.2)
    have same (x) (hx : x ∈ (m d.i).dom) : w x = v x := eq x (fun c => c.2 hx)
    exact ⟨w,prior.keep (fun x hx => same x (d.scope hx)),⟨vq.bind eq hw,sw⟩,same⟩

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {I A B : Type} [LinearOrder I] {L : Library I A}
  {D : Search L} {S : Source I B} {m : I → Model A} {k : I}

theorem realizeFinite (pr : Prior D S m k) (F : Finset (Need S m k)) :
    ∃ v, ∀ d ∈ F, meets (want D S k) v d.p := by
  classical
  generalize hc : F.card = n
  induction n using Nat.strongRecOn generalizing F with
  | ind n ih =>
    by_cases ne : F.Nonempty
    · obtain ⟨e,he,maxe⟩ := F.exists_max_image Need.i ne
      by_cases ne' : (F.erase e).Nonempty
      · obtain ⟨d,hd,maxd⟩ := (F.erase e).exists_max_image Need.i ne'
        have le := maxe d (Finset.mem_erase.mp hd).2
        obtain ⟨f,hf⟩ := mergeNeeds pr d e le
        let G := insert f ((F.erase e).erase d)
        have lt : G.card < n := by
          have h1 := Finset.card_erase_lt_of_mem he
          have h2 := Finset.card_erase_lt_of_mem hd
          have h3 : G.card ≤ ((F.erase e).erase d).card + 1 := Finset.card_insert_le _ _
          omega
        obtain ⟨v,hv⟩ := ih _ lt G rfl
        obtain ⟨w,dw,ew,eq⟩ := hf _ v (hv f (Finset.mem_insert_self _ _))
        refine ⟨w,?_⟩
        intro z hz
        by_cases ze : z = e
        · exact ze.symm ▸ ew
        by_cases zd : z = d
        · exact zd.symm ▸ dw
        have z' := Finset.mem_erase.mpr ⟨ze,hz⟩
        have zv := hv z (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨zd,z'⟩))
        exact zv.keep (fun x hx => eq x (pr.incl (maxd z z') d.earlier (z.scope hx)))
      obtain ⟨v,ev⟩ := singleNeed pr e
      refine ⟨v,?_⟩
      intro z hz
      by_cases ze : z = e
      · exact ze.symm ▸ ev
      · exact (ne' ⟨z,Finset.mem_erase.mpr ⟨ze,hz⟩⟩).elim
    exact ⟨id,fun z hz => (ne ⟨z,hz⟩).elim⟩

def diagram (D : Search L) (S : Source I B) (m : I → Model A) (k : I) : Set (Fm A) :=
  {p | (closed p ∧ holds (want D S k) p) ∨ ∃ d : Need S m k, d.p = p}

theorem diagramPossible (pr : Prior D S m k) :
    possible L.T L.small (diagram D S m k) := by
  classical
  intro F hf
  have pick : ∃ E : Finset (Need S m k), ∀ p ∈ F,
      (closed p ∧ holds (want D S k) p) ∨ ∃ d ∈ E, d.p = p := by
    induction F using Finset.induction_on with
    | empty => exact ⟨∅,fun p hp => (Finset.notMem_empty p hp).elim⟩
    | @insert p F _ ih =>
      obtain ⟨E,hE⟩ := ih (fun _ h => hf (Finset.mem_insert_of_mem h))
      rcases hf (Finset.mem_insert_self p F) with hp|⟨d,rfl⟩
      · refine ⟨E,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|h
        · exact Or.inl hp
        · exact hE q h
      · refine ⟨insert d E,?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|h
        · exact Or.inr ⟨d,Finset.mem_insert_self _ _,rfl⟩
        rcases hE q h with yes|⟨e,he,eq⟩
        · exact Or.inl yes
        · exact Or.inr ⟨e,Finset.mem_insert_of_mem he,eq⟩
  obtain ⟨E,hE⟩ := pick
  obtain ⟨v,hv⟩ := realizeFinite pr E
  refine ⟨want D S k,(target_facts D (bits S k)).1,v,?_⟩
  intro p hp
  rcases hE p hp with ⟨c,t⟩|⟨d,hd,rfl⟩
  · exact ⟨c.valid _ _,(c.any _ _).mpr t⟩
  · exact hv d hd

theorem diagramScope (p : Fm A) (hp : p ∈ diagram D S m k) : vars p ⊆ old m k := by
  rcases hp with ⟨c,_⟩|⟨d,rfl⟩
  · rw [show vars p = ∅ from c]
    exact Set.empty_subset _
  · exact fun _ hx => ⟨d.i,d.earlier,d.scope hx⟩

theorem diagramDistinct (pr : Prior D S m k) (x : A) (hx : x ∈ old m k)
    (y : A) (hy : y ∈ old m k) (ne : x ≠ y) : Fm.neg (.eq x y) ∈ diagram D S m k := by
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨j,hj,hy⟩ := hy
  have lt := max_lt hi hj
  have sx := pr.incl (le_max_left _ _) lt hx
  have sy := pr.incl (le_max_right _ _) lt hy
  refine Or.inr ⟨⟨max i j,0,.neg (.eq x y),lt,S.absolute _ _ lt.le,le_rfl,?_,ne⟩,rfl⟩
  rintro z (eq|eq)
  · exact (show z = x from eq).symm ▸ sx
  · exact (show z = y from eq).symm ▸ sy

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {I A B : Type} [LinearOrder I] {L : Library I A}
  {D : Search L} {S : Source I B} {m : I → Model A} {k : I}

theorem makeStage (pr : Prior D S m k)
    (eq : m k = L.build (old m k) (diagram D S m k)) : Stage D S m k := by
  have bound : L.small (old m k) :=
    L.bounded k (fun j => (m j).dom) (fun j lt => (pr j lt).good.1)
  have h := L.compact _ _ bound diagramScope (diagramDistinct pr) (diagramPossible pr)
  rw [← eq] at h
  obtain ⟨good,inc,grow,all⟩ := h
  refine ⟨good,allSentences (fun p c t => all p (Or.inl ⟨c,t⟩)),inc,grow,?_⟩
  intro i lt n a
  apply agreeByPositive
  intro p d sc hp
  exact all p (Or.inr ⟨⟨i,n,p,lt,a,d,sc,hp⟩,rfl⟩)

private theorem diagramMono {m' : I → Model A} (e : ∀ j < k, m j = m' j) :
    diagram D S m k ⊆ diagram D S m' k := by
  rintro p (h|⟨d,rfl⟩)
  · exact Or.inl h
  · have sc := d.scope
    have fact := d.fact
    rw [e d.i d.earlier] at sc fact
    exact Or.inr ⟨⟨d.i,d.n,d.p,d.earlier,d.key,d.cost,sc,fact⟩,rfl⟩

variable [WellFoundedLT I]

def step (D : Search L) (S : Source I B) (i : I) (g : ∀ j, j < i → Model A) :=
  let m (j : I) := if h : j < i then g j h else L.base
  L.build (old m i) (diagram D S m i)

def series (D : Search L) (S : Source I B) : I → Model A :=
  wellFounded_lt.fix (C := fun _ => Model A) (step D S)

theorem series_eq (D : Search L) (S : Source I B) (i : I) :
    series D S i = L.build (old (series D S) i) (diagram D S (series D S) i) := by
  let f (j : I) := if _ : j < i then series D S j else L.base
  have e (j) (lt : j < i) : f j = series D S j := dif_pos lt
  have old_eq : old f i = old (series D S) i := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨j,lt,h⟩
      rw [e j lt] at h
      exact ⟨j,lt,h⟩
    · rintro ⟨j,lt,h⟩
      exact ⟨j,lt,by rw [e j lt];exact h⟩
  have dg : diagram D S f i = diagram D S (series D S) i :=
    Set.Subset.antisymm (diagramMono e) (diagramMono (fun j lt => (e j lt).symm))
  have hi : series D S i = L.build (old f i) (diagram D S f i) :=
    wellFounded_lt.fix_eq (C := fun _ => Model A) (step D S) i
  rw [hi,old_eq,dg]

theorem series_ok (D : Search L) (S : Source I B) (i : I) :
    Stage D S (series D S) i := by
  have wf : WellFounded (fun x y : I => x < y) := wellFounded_lt
  induction i using wf.induction with
  | h i ih => exact makeStage ih (series_eq D S i)

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {I A B : Type} [LinearOrder I] {L : Library I A}
  {D : Search L} {S : Source I B} {m : I → Model A}
  (h : ∀ i, Stage D S m i)

include h

theorem dom_mono {i j : I} (le : i ≤ j) : (m i).dom ⊆ (m j).dom := by
  rcases le.eq_or_lt with rfl|lt
  · exact Set.Subset.rfl
  exact fun x hx => (h j).includes ⟨i,lt,hx⟩

theorem links {i j : I} (le : i ≤ j) {n} (a : agrees n (S.rank i) (S.rank j)) :
    agrees n (m i) (m j) := by
  rcases le.eq_or_lt with rfl|lt
  · exact fun _ _ _ _ => Iff.rfl
  exact (h j).matchAt i lt n a

theorem proper : ¬ L.small (joinModel m).dom := by
  choose f hf fresh using (fun i => (h i).grows)
  intro small
  apply L.big _ small f (fun i => ⟨i,hf i⟩)
  intro i j eq
  rcases lt_trichotomy i j with l|e|g
  · exact (fresh j ⟨i,l,eq ▸ hf i⟩).elim
  · exact e
  · exact (fresh i ⟨j,g,eq.symm ▸ hf j⟩).elim

theorem captureBlock (i : I) {u : Set A} (hu : u.Finite) (v : A → A)
    (hv : valid (joinModel m) u v) : ∃ j, i ≤ j ∧ valid (m j) u v := by
  induction u,hu using Set.Finite.induction_on with
  | empty => exact ⟨i,le_rfl,fun _ hx => hx.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨j,ij,vj⟩ := ih (hv.down (Set.subset_insert _ _))
    obtain ⟨k,hk⟩ := hv a (Set.mem_insert _ _)
    refine ⟨max j k,ij.trans (le_max_left _ _),?_⟩
    rintro x (e|hx)
    · rw [show x = a from e]
      exact dom_mono h (le_max_right _ _) hk
    · exact dom_mono h (le_max_left _ _) (vj _ hx)

theorem stableAtom (i : I) (r : ℕ) (xs : List A) (v : A → A)
    (hv : valid (m i) (vars (.atom r xs)) v) :
    sat (m i) (.atom r xs) v ↔ sat (joinModel m) (.atom r xs) v := by
  constructor
  · intro t
    refine ⟨i,?_,t⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hv x hx
  · rintro ⟨j,hj,t⟩
    have vj : valid (m j) (vars (.atom r xs)) v :=
      fun x hx => hj _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rcases le_total i j with le|ge
    · exact (links h le (S.absolute i j le) _ le_rfl v hv).mpr t
    · exact (links h ge (S.absolute j i ge) _ le_rfl v vj).mp t

/-- If the source rank is correct through n blocks, so is the
corresponding target stage in the union. -/
theorem union_agrees (n : ℕ) (i : I) (hi : agrees n (S.rank i) S.all) :
    agrees n (m i) (joinModel m) := by
  intro p
  induction p generalizing i with
  | eq x y => exact fun _ _ _ => Iff.rfl
  | atom r xs => exact fun _ v hv => stableAtom h i r xs v hv
  | neg p ih => exact fun d v hv => not_congr (ih i hi d v hv)
  | sub f p ih => exact fun d v hv => ih i hi d _ hv.rename
  | both p q ih jh =>
    intro d v hv
    have le : max (depth p) (depth q) ≤ n := d
    exact and_congr (ih i hi (le_trans (le_max_left _ _) le) v (hv.down Set.subset_union_left))
      (jh i hi (le_trans (le_max_right _ _) le) v (hv.down Set.subset_union_right))
  | ex u p ih =>
    intro d v hv
    have dp : depth p ≤ n := (Nat.le_succ _).trans d
    constructor
    · rintro ⟨t,e,ht,st⟩
      exact ⟨t,e,fun x hx => ⟨i,ht x hx⟩,(ih i hi dp t (hv.bind e ht)).mp st⟩
    · rintro ⟨t,e,ht,st⟩
      obtain ⟨j,ij,tj⟩ := captureBlock h i u.property t ht
      obtain ⟨k,jk,hk⟩ := S.reflect n j
      have ik := ij.trans jk
      have tk := tj.up (dom_mono h jk)
      have r := links h ik (hi.middle hk (S.mono _ _ ik))
      apply (r (.ex u p) d v hv).mpr
      exact ⟨t,e,tk,(ih k hk dp t ((hv.up (dom_mono h ik)).bind e tk)).mpr st⟩

end OMA.S_mo_365877

namespace OMA.S_mo_365877

variable {I A B : Type} [LinearOrder I] [WellFoundedLT I] {L : Library I A}

omit [WellFoundedLT I] in
private theorem sameInputs (D : Search L) (S S' : Source I B) (m m' : I → Model A)
    (i : I) (e : S.bit = S'.bit) (r : ∀ j ≤ i, S.rank j = S'.rank j)
    (h : ∀ j < i, m j = m' j) :
    old m i ⊆ old m' i ∧ diagram D S m i ⊆ diagram D S' m' i := by
  have wantEq : want D S i = want D S' i := by
    apply congrArg (target D)
    funext n
    unfold bits
    rw [e,r i le_rfl]
  constructor
  · rintro x ⟨j,hj,hx⟩
    exact ⟨j,hj,by rw [← h j hj];exact hx⟩
  rintro p (⟨c,t⟩|⟨d,rfl⟩)
  · exact Or.inl ⟨c,wantEq ▸ t⟩
  have key := d.key
  rw [r _ d.earlier.le,r _ le_rfl] at key
  have scope := d.scope
  have fact := d.fact
  rw [h _ d.earlier] at scope fact
  exact Or.inr ⟨⟨d.i,d.n,d.p,d.earlier,key,d.cost,scope,fact⟩,rfl⟩

/-- The stage never consults the full source or a later rank. -/
theorem causal (D : Search L) (S S' : Source I B) (i : I) (e : S.bit = S'.bit)
    (r : ∀ j ≤ i, S.rank j = S'.rank j) : series D S i = series D S' i := by
  have wf : WellFounded (fun x y : I => x < y) := wellFounded_lt
  induction i using wf.induction with
  | h i ih =>
    have same (j) (lt : j < i) := ih j lt (fun z hz => r z (hz.trans lt.le))
    have a := sameInputs D S S' _ _ i e r same
    have b := sameInputs D S' S _ _ i e.symm (fun j hj => (r j hj).symm)
      (fun j hj => (same j hj).symm)
    rw [series_eq D S i,series_eq D S' i,Set.Subset.antisymm a.1 b.1,Set.Subset.antisymm a.2 b.2]

variable [Nonempty I]

theorem joinAxioms (D : Search L) (S : Source I B) : models (joinModel (series D S)) L.T := by
  intro p hp
  obtain ⟨i,_,hi⟩ := S.reflect (depth p) (Classical.arbitrary I)
  have h := series_ok D S
  exact (union_agrees h _ i hi p le_rfl id ((L.sentences p hp).valid _ _)).mp
    ((h i).good.2 p hp)

theorem readBit (D : Search L) (S : Source I B) (n : ℕ) :
    holds (joinModel (series D S)) (message D n) ↔ holds S.all (S.bit n) := by
  let k := max (depth (message D n)) (depth (S.bit n))
  obtain ⟨i,_,hi⟩ := S.reflect k (Classical.arbitrary I)
  have h := series_ok D S
  have c : closed (message D n) := D.closedTest _
  have a := union_agrees h k i hi (message D n) (le_max_left _ _) id (c.valid _ _)
  have b := (h i).exactTheory _ c
  have t := target_message D (bits S i) n
  have u := hi (S.bit n) (le_max_right _ _) id ((S.sentence n).valid _ _)
  exact a.symm.trans (b.symm.trans (t.trans u))

end OMA.S_mo_365877

open OMA.S_mo_365877

theorem OMA.solution : type_of% @OMA.S_mo_365877.main := by
  intro I A _ _ _ L D B
  refine ⟨fun n => D.closedTest _,series D,causal D,?_⟩
  intro S
  have h := series_ok D S
  refine ⟨fun i => (h i).good,?_,fun i j lt => (h j).matchAt i lt,proper h,
    joinAxioms D S,readBit D S⟩
  intro i j lt
  refine ⟨dom_mono h lt.le,?_⟩
  intro eq
  obtain ⟨x,hx,hn⟩ := (h j).grows
  exact hn ⟨i,lt,eq.symm ▸ hx⟩
