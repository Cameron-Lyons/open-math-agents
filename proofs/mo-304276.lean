import OMAStatements.S_mo_304276
import Mathlib.Order.Disjointed
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Interval.Finset.Nat

namespace OMA.S_mo_304276

open Filter

variable {B : Type} [CompleteBooleanAlgebra B] {T : Tower B} {F : Filter Ray}

theorem Below.refl (p : Cond T) : Below p p := fun _ => le_rfl

theorem Below.trans {p q r : Cond T} (h : Below p q) (k : Below q r) :
    Below p r := fun n => le_trans (h n) (k n)

theorem Cond.early (p : Cond T) {i j : ℕ} (h : i ≤ j) : p.val j ≤ p.val i :=
  (T.extensive i _).trans_eq (p.projects h)

theorem Cond.self (p : Cond T) (i : ℕ) : T.pr i (p.val i) = p.val i :=
  p.projects le_rfl

theorem Tower.increase {a : B} {n m : ℕ} (h : n ≤ m) (e : T.pr n a = a) :
    T.pr m a = a := by
  exact (congrArg (T.pr m) e.symm).trans ((T.fixed h a).trans e)

theorem Tower.meet {a b : B} {n : ℕ} (e : T.pr n a = a) (d : T.pr n b = b) :
    T.pr n (a ⊓ b) = a ⊓ b := (T.pull _ _ _ d).trans (congrArg (· ⊓ b) e)

theorem Tower.nz {n : ℕ} {a : B} (h : a ≠ ⊥) : T.pr n a ≠ ⊥ :=
  fun he => h (bot_unique ((T.extensive n a).trans_eq he))

/-- Restrict a thread by a positive piece of its prefix. -/
theorem restrict (p : Cond T) (n : ℕ) (a : B) (ha : T.pr n a = a)
    (hp : p.val n ⊓ a ≠ ⊥) :
    ∃ q, Below q p ∧ ∀ k ≥ n, q.val k ≤ a := by
  let v := fun i => T.pr i (p.val (max n i) ⊓ a)
  have tail (i k : ℕ) (hn : n ≤ k) (hi : i ≤ k) :
      v i = T.pr i (p.val k ⊓ a) := by
    have h : max n i ≤ k := max_le hn hi
    have hh := T.pull (max n i) (p.val k) a (Tower.increase (le_max_left _ _) ha)
    rw [p.projects h] at hh
    dsimp [v]
    rw [← hh, T.nested (le_max_right _ _)]
  have pos (i : ℕ) : v i ≠ ⊥ := by
    apply Tower.nz
    intro h
    have e := T.pull n (p.val (max n i)) a ha
    rw [p.projects (le_max_left _ _), h, T.zero] at e
    exact hp e.symm
  have proj : ∀ {i j : ℕ}, i ≤ j → T.pr i (v j) = v i := by
    intro i j h
    rw [tail i (max n j) (le_max_left _ _) (le_trans h (le_max_right _ _))]
    exact T.nested h _
  refine ⟨⟨v,pos,proj⟩,?_,?_⟩
  · intro i
    exact (T.mono i inf_le_left).trans_eq (p.projects (le_max_right n i))
  · intro k hk
    change v k ≤ a
    rw [tail k k hk le_rfl, T.pull _ _ _ (Tower.increase hk ha)]
    exact inf_le_right

theorem Below.of_tail {p q : Cond T} (n : ℕ)
    (h : ∀ k ≥ n, p.val k ≤ q.val k) : Below p q := by
  intro i
  have hi := T.mono i (h (max n i) (le_max_left _ _))
  rwa [p.projects (le_max_right _ _), q.projects (le_max_right _ _)] at hi

theorem overlaps (a : B) (v : ℕ → B) (ha : a ≠ ⊥) (h : a ≤ ⨆ i, v i) :
    ∃ i, a ⊓ v i ≠ ⊥ := by
  by_contra! he
  have hh := inf_iSup_eq a v
  rw [inf_eq_left.mpr h] at hh
  exact ha (bot_unique (hh.le.trans (iSup_le fun i => (he i).le)))

theorem ev_all [CountableInterFilter F] {P : Ray → ℕ → Prop}
    (h : ∀ n, ∀ᶠ x in F, P x n) : ∀ᶠ x in F, ∀ n, P x n :=
  eventually_countable_forall.mpr h

end OMA.S_mo_304276

namespace OMA.S_mo_304276

open Filter

variable {B : Type} [CompleteBooleanAlgebra B] {T : Tower B} {F : Filter Ray}
variable {S : Sections T F} {root : Cond T} (H : Interpretation S root)

abbrev Node (root : Cond T) := {p : Cond T // Below p root}

def topNode (root : Cond T) : Node root := ⟨root, Below.refl _⟩

theorem absZero (n : ℕ) (p : Node root) {u : Event B} (hu : u ∈ S.event n)
    (he : ∀ᶠ x in F, u x = ⊥) (hs : H.sat n p.val u) : False :=
  H.possible n p.val p.property
    (H.inclusion _ _ _ _ p.property hu (S.const n _ (T.zero n)) (he.mono fun _ h => h.le) hs)

theorem conflict (n : ℕ) (p : Node root) {u : Event B} (hu : u ∈ S.event n)
    (h : H.sat n p.val u) (k : H.sat n p.val (fun x => (u x)ᶜ)) : False :=
  absZero H n p (S.both n _ _ hu (S.neg n _ hu))
    (Eventually.of_forall fun _ => inf_compl_eq_bot) (H.conj _ _ _ _ p.property h k)

structure Least (n : ℕ) (p : Node root) (u : Event B) : Prop where
  mem : u ∈ S.event n
  forced : H.sat n p.val u
  below : ∀ v, v ∈ S.event n → H.sat n p.val v → ∀ᶠ x in F, u x ≤ v x

/-- Take an essential infimum of all the events forced by p. -/
theorem has_least (n : ℕ) (p : Node root) : ∃ u, Least H n p u := by
  let A : Set (Event B) :=
    {a | ∃ u, u ∈ S.event n ∧ H.sat n p.val u ∧ a = (fun x => (u x)ᶜ)}
  have hne : A.Nonempty :=
    ⟨_,(fun _ => p.val.val n),S.const n _ (p.val.self n),H.condition n _ p.property,rfl⟩
  have hsub : A ⊆ S.event n := by
    rintro _ ⟨u,hu,_,rfl⟩
    exact S.neg _ _ hu
  obtain ⟨a,ha,hb⟩ := S.ccc _ A hne hsub
  choose u hm hs he using fun i : ℕ =>
    (show ∃ v, v ∈ S.event n ∧ H.sat n p.val v ∧ a i = (fun x => (v x)ᶜ) from ha i)
  refine ⟨_,S.all _ u hm,H.countable n _ u p.property hs,?_⟩
  intro v hv ht
  have hh := hb _ (show (fun x => (v x)ᶜ) ∈ A from ⟨v,hv,ht,rfl⟩)
  apply hh.mono
  intro x hx
  apply compl_le_compl_iff_le.mp
  rw [compl_iInf]
  simp_rw [he] at hx
  exact hx

noncomputable def support (n : ℕ) (p : Node root) : Event B :=
  Classical.choose (has_least H n p)

theorem least (n : ℕ) (p : Node root) : Least H n p (support H n p) :=
  Classical.choose_spec (has_least H n p)

theorem support_pos (n : ℕ) (p : Node root) : ∃ᶠ x in F, support H n p x ≠ ⊥ :=
  not_eventually.mp (fun h => absZero H n p (least H n p).mem h (least H n p).forced)

theorem support_below (n : ℕ) (p : Node root) :
    ∀ᶠ x in F, support H n p x ≤ p.val.val n :=
  (least H n p).below _ (S.const n _ (p.val.self n)) (H.condition n _ p.property)

theorem support_same (n : ℕ) (p : Node root) :
    ∀ᶠ x in F, T.pr n (support H (n+1) p x) = support H n p x := by
  have a := least H n p
  have b := least H (n+1) p
  have hm := S.project n _ b.mem
  have h1 := b.below _ (S.lift n _ a.mem) ((H.same _ _ _ p.property a.mem).mp a.forced)
  have h2 := a.below _ hm ((H.same _ _ _ p.property hm).mpr
    (H.inclusion _ _ _ _ p.property b.mem (S.lift n _ hm)
      (Eventually.of_forall fun x => T.extensive n _) b.forced))
  exact (h1.and h2).mono fun x h =>
    le_antisymm ((T.mono n h.1).trans_eq (S.supported _ _ a.mem x)) h.2

end OMA.S_mo_304276

namespace OMA.S_mo_304276

open Filter

variable {B : Type} [CompleteBooleanAlgebra B] {T : Tower B} {F : Filter Ray}
variable {S : Sections T F} {root : Cond T} (H : Interpretation S root)

theorem transfer (n : ℕ) (p : Node root) {u : Event B} (hu : u ∈ S.event 0)
    (h : H.sat 0 p.val u) : H.sat n p.val u := by
  have both : u ∈ S.event n ∧ H.sat n p.val u := by
    induction n with
    | zero => exact ⟨hu,h⟩
    | succ n ih =>
      exact ⟨S.lift _ _ ih.1,(H.same _ _ _ p.property ih.1).mp ih.2⟩
  exact both.2

theorem digits_neg (i : ℕ) :
    (fun x => ((bit i false : Event B) x)ᶜ) = bit i true := by
  funext x
  cases e : x i <;> simp [bit,e]

def decided (n : ℕ) (p : Node root) : Prop := ∃ b, H.sat 0 p.val (bit n b)

theorem decide (n : ℕ) (p : Node root) :
    ∃ q : Node root, Below q.val p.val ∧ decided H n q := by
  by_cases hh : H.sat 0 p.val (bit n false)
  · exact ⟨p,Below.refl _,false,hh⟩
  obtain ⟨q,hq,h⟩ := H.extend 0 _ _ p.property (S.digits 0 n false) hh
  rw [digits_neg] at h
  exact ⟨⟨q,hq.trans p.property⟩,hq,true,h⟩

/-- Only countably many deciding extensions are needed to cover the support. -/
theorem covering (n : ℕ) (p : Node root) :
    ∃ q : ℕ → Node root, (∀ j, Below (q j).val p.val ∧ decided H n (q j)) ∧
      ∀ᶠ x in F, support H n p x ≤ T.pr n (⨆ j, support H (n+1) (q j) x) := by
  let A : Set (Event B) :=
    {a | ∃ r : Node root, Below r.val p.val ∧ decided H n r ∧ a = support H (n+1) r}
  have hne : A.Nonempty := by
    obtain ⟨q,hq,hd⟩ := decide H n p
    exact ⟨_,q,hq,hd,rfl⟩
  have hsub : A ⊆ S.event (n+1) := by
    rintro _ ⟨r,_,_,rfl⟩
    exact (least H _ r).mem
  obtain ⟨a,ha,hb⟩ := S.ccc _ A hne hsub
  choose q hq hd he using fun i : ℕ =>
    (show ∃ r : Node root, Below r.val p.val ∧ decided H n r ∧
      a i = support H (n+1) r from ha i)
  let v := fun x => ⨆ i, a i x
  have hm : v ∈ S.event (n+1) := S.sup _ a fun i => hsub (ha i)
  have hs : H.sat (n+1) p.val v := by
    by_contra h
    obtain ⟨r,hr,hc⟩ := H.extend _ _ _ p.property hm h
    let r' : Node root := ⟨r,hr.trans p.property⟩
    obtain ⟨t,ht,hd'⟩ := decide H n r'
    have hub := hb (support H (n+1) t) ⟨t,ht.trans hr,hd',rfl⟩
    have hl := least H (n+1) t
    exact conflict H _ t hm
      (H.inclusion _ _ _ _ t.property hl.mem hm hub hl.forced)
      (H.stronger _ _ _ _ r'.property ht hc)
  refine ⟨q,fun i => ⟨hq i,hd i⟩,?_⟩
  have hh := (least H (n+1) p).below _ hm hs
  apply ((support_same H n p).and hh).mono
  intro x hx
  rw [← hx.1]
  apply T.mono
  simpa only [v,he] using hx.2

noncomputable def child (n : ℕ) (p : Node root) : ℕ → Node root :=
  Classical.choose (covering H n p)

theorem child_le (n : ℕ) (p : Node root) (i : ℕ) :
    Below (child H n p i).val p.val :=
  ((Classical.choose_spec (covering H n p)).1 i).1

theorem child_bit (n : ℕ) (p : Node root) (i : ℕ) :
    decided H n (child H n p i) :=
  ((Classical.choose_spec (covering H n p)).1 i).2

theorem child_cover (n : ℕ) (p : Node root) :
    ∀ᶠ x in F, support H n p x ≤ T.pr n (⨆ i, support H (n+1) (child H n p i) x) :=
  (Classical.choose_spec (covering H n p)).2

theorem reads_bit (n : ℕ) (p : Node root) (hd : decided H n p) :
    ∀ᶠ x in F, support H (n+1) p x ≠ ⊥ → H.sat 0 p.val (bit n (x n)) := by
  obtain ⟨b,h⟩ := hd
  have hl := (least H (n+1) p).below _ (S.digits (n+1) n b)
    (transfer H (n+1) p (S.digits 0 n b) h)
  apply hl.mono
  intro x hx ht
  have he : x n = b := by
    by_contra he
    simp only [bit,if_neg he] at hx
    exact ht (bot_unique hx)
  rw [he]
  exact h

end OMA.S_mo_304276

namespace OMA.S_mo_304276

open Filter

variable {B : Type} [CompleteBooleanAlgebra B] {T : Tower B} {F : Filter Ray}
variable {S : Sections T F} {root : Cond T} (H : Interpretation S root)

theorem fixed_piece {a : ℕ → B} (n : ℕ) (h : ∀ i, T.pr n (a i) = a i) (i : ℕ) :
    T.pr n (disjointed a i) = disjointed a i := by
  refine le_antisymm ?_ (T.extensive _ _)
  rw [disjointed_apply,sdiff_eq]
  refine le_inf ((T.mono _ inf_le_left).trans_eq (h i)) ?_
  apply le_compl_iff_disjoint_right.mpr
  rw [Finset.disjoint_sup_right]
  intro j hj
  rw [disjoint_iff, ← T.pull _ _ _ (h j)]
  rw [← sdiff_eq, disjoint_iff.mp
    (disjoint_sdiff_self_left.mono_right (Finset.le_sup (f := a) hj)),T.zero]

noncomputable def nd : ℕ → ℕ → Node root
  | 0, _ => topNode root
  | n+1, i => child H n (nd n i.unpair.1) i.unpair.2

theorem nd_le (n i : ℕ) :
    Below (nd H (n+1) i).val (nd H n i.unpair.1).val := by
  rw [nd]
  exact child_le H _ _ _

theorem nd_choice (n i : ℕ) :
    decided H n (nd H (n+1) i) := by
  rw [nd]
  exact child_bit H _ _ _

structure Good (x : Ray) : Prop where
  start : support H 0 (topNode root) x ≠ ⊥
  inside : ∀ n i, support H n (nd H n i) x ≤ (nd H n i).val.val n
  children : ∀ n i, support H n (nd H n i) x ≤
    T.pr n (⨆ j, support H (n+1) (nd H (n+1) (Nat.pair i j)) x)
  agrees : ∀ n i, support H (n+1) (nd H (n+1) i) x ≠ ⊥ →
    H.sat 0 (nd H (n+1) i).val (bit n (x n))

theorem pick_ray [CountableInterFilter F] : ∃ x, Good H x := by
  have hi : ∀ᶠ x in F, ∀ n i, support H n (nd H n i) x ≤ (nd H n i).val.val n :=
    ev_all fun n => ev_all fun i => support_below H n _
  have hc : ∀ᶠ x in F, ∀ n i, support H n (nd H n i) x ≤
      T.pr n (⨆ j, support H (n+1) (nd H (n+1) (Nat.pair i j)) x) := by
    apply ev_all
    intro n
    apply ev_all
    intro i
    simpa only [nd,Nat.unpair_pair] using child_cover H n (nd H n i)
  have ha : ∀ᶠ x in F, ∀ n i, support H (n+1) (nd H (n+1) i) x ≠ ⊥ →
        H.sat 0 (nd H (n+1) i).val (bit n (x n)) :=
    ev_all fun n => ev_all fun i => reads_bit H n _ (nd_choice H n i)
  obtain ⟨x,h0,h1,h2,h3⟩ :=
    ((support_pos H 0 (topNode root)).and_eventually (hi.and (hc.and ha))).exists
  exact ⟨x, h0,h1,h2,h3⟩

end OMA.S_mo_304276

namespace OMA.S_mo_304276

open Filter

variable {B : Type} [CompleteBooleanAlgebra B] {T : Tower B} {F : Filter Ray}
variable {S : Sections T F} {root : Cond T} (H : Interpretation S root)

variable (x : Ray)

/-- Split overlaps before extending a given slice to the next level. -/
noncomputable def piece : ℕ → ℕ → B
  | 0 => disjointed (fun _ : ℕ => support H 0 (topNode root) x)
  | n+1 => disjointed (fun i : ℕ =>
      support H (n+1) (nd H (n+1) i) x ⊓ piece n i.unpair.1)

theorem separate (n : ℕ) : Pairwise (fun i j => Disjoint (piece H x n i) (piece H x n j)) := by
  cases n <;> rw [piece] <;> exact disjoint_disjointed _

theorem part_parent (n i : ℕ) : piece H x (n+1) i ≤ piece H x n i.unpair.1 := by
  rw [piece]
  exact (disjointed_le _ i).trans inf_le_right

theorem part_support (n i : ℕ) :
    piece H x n i ≤ support H n (nd H n i) x := by
  cases n with
  | zero =>
    rw [piece,nd]
    exact disjointed_le _ i
  | succ n =>
    rw [piece]
    exact (disjointed_le _ i).trans inf_le_left

theorem part_fixed (n i : ℕ) : T.pr n (piece H x n i) = piece H x n i := by
  induction n generalizing i with
  | zero =>
    rw [piece]
    exact fixed_piece _ (fun _ => S.supported _ _ (least H _ _).mem x) i
  | succ n ih =>
    rw [piece]
    apply fixed_piece
    intro j
    exact Tower.meet (S.supported _ _ (least H _ _).mem x)
      (Tower.increase (Nat.le_succ n) (ih _))

noncomputable def front (n : ℕ) : B := ⨆ i, piece H x n i

theorem covered (n : ℕ) : (⨆ i : ℕ,
    support H (n+1) (nd H (n+1) i) x ⊓ piece H x n i.unpair.1) = front H x (n+1) := by
  unfold front
  rw [piece, iSup_disjointed]

theorem front_fixed (n : ℕ) : T.pr n (front H x n) = front H x n := by
  rw [front,T.join]
  exact iSup_congr fun i => part_fixed H x n i

theorem front_next (hx : Good H x) (n : ℕ) :
    T.pr n (front H x (n+1)) = front H x n := by
  apply le_antisymm
  · rw [front,T.join]
    refine iSup_le fun i => ?_
    exact ((T.mono _ (part_parent H x n i)).trans_eq (part_fixed H x n _)).trans
      (le_iSup (piece H x n) i.unpair.1)
  · refine iSup_le fun i => ?_
    let f := fun j => support H (n+1) (nd H (n+1) (Nat.pair i j)) x
    have hh : piece H x n i ≤ T.pr n (⨆ j, f j) :=
      (part_support H x n i).trans (hx.children _ _)
    have hp : piece H x n i ≤ T.pr n ((⨆ j, f j) ⊓ piece H x n i) := by
      rw [T.pull _ _ _ (part_fixed H x n i)]
      exact le_inf hh le_rfl
    refine hp.trans (T.mono _ ?_)
    rw [iSup_inf_eq, ← covered]
    refine iSup_le fun j => ?_
    apply le_iSup_of_le (Nat.pair i j)
    simp only [Nat.unpair_pair, f, le_refl]

theorem front_projects (hx : Good H x) (n m : ℕ) (h : n ≤ m) :
    T.pr n (front H x m) = front H x n := by
  induction m,h using Nat.le_induction with
  | base => exact front_fixed H x n
  | succ k hk ih =>
    rw [← T.nested hk, front_next H x hx, ih]

theorem front_pos (hx : Good H x) (n : ℕ) : front H x n ≠ ⊥ := by
  have h : front H x 0 ≠ ⊥ := by
    rw [front,piece,iSup_disjointed,iSup_const]
    exact hx.start
  intro he
  apply h
  rw [← front_projects H x hx 0 n (Nat.zero_le _), he,T.zero]

noncomputable def thread (hx : Good H x) : Cond T :=
  ⟨front H x,front_pos H x hx,fun h => front_projects H x hx _ _ h⟩

theorem thread_le (hx : Good H x) : Below (thread H x hx) root := by
  intro n
  exact iSup_le fun i => ((part_support H x n i).trans
    (hx.inside n i)).trans ((nd H n i).property n)

end OMA.S_mo_304276

namespace OMA.S_mo_304276

open Filter

variable {B : Type} [CompleteBooleanAlgebra B] {T : Tower B} {F : Filter Ray}
variable {S : Sections T F} {root : Cond T} (H : Interpretation S root)

variable (x : Ray)

theorem ancestor (n k : ℕ) (h : n ≤ k) (j : ℕ) :
    ∃ i, piece H x k j ≤ piece H x n i ∧
      Below (nd H k j).val (nd H n i).val := by
  induction k,h using Nat.le_induction generalizing j with
  | base => exact ⟨j,le_rfl,Below.refl _⟩
  | succ k _ ih =>
    obtain ⟨i,hi,hh⟩ := ih j.unpair.1
    exact ⟨i,(part_parent H x k j).trans hi,(nd_le H k j).trans hh⟩

theorem under_piece (hx : Good H x) (n i k : ℕ) (h : n ≤ k) :
    front H x k ⊓ piece H x n i ≤ (nd H n i).val.val k := by
  rw [front, iSup_inf_eq]
  refine iSup_le fun j => ?_
  obtain ⟨a,ha,hp⟩ := ancestor H x n k h j
  by_cases he : a = i
  · subst a
    exact inf_le_left.trans (((part_support H x k j).trans
      (hx.inside k j)).trans (hp k))
  · exact (disjoint_iff_inf_le.mp ((separate H x n he).mono_left ha)).trans bot_le

theorem refine_thread (hx : Good H x) (n : ℕ) (p : Cond T)
    (hp : Below p (thread H x hx)) :
    ∃ (i : ℕ) (r : Cond T), piece H x n i ≠ ⊥ ∧ Below r p ∧ Below r (nd H n i).val := by
  obtain ⟨i,hi⟩ := overlaps _ (piece H x n) (p.positive n) (hp n)
  obtain ⟨r,hr,hv⟩ := restrict p n _ (part_fixed H x n i) hi
  refine ⟨i,r,(fun h => hi (bot_unique (inf_le_right.trans_eq h))),hr,?_⟩
  apply Below.of_tail n
  intro k hk
  exact (le_inf ((hr k).trans (hp k)) (hv k hk)).trans (under_piece H x hx n i k hk)

theorem fixed_bit (hx : Good H x) (n : ℕ) :
    H.sat 0 (thread H x hx) (bit n (x n)) := by
  by_contra h
  have hm := S.digits 0 n (x n)
  obtain ⟨p,hp,ht⟩ := H.extend _ _ _ (thread_le H x hx) hm h
  obtain ⟨i,r,hi,hr,hle⟩ := refine_thread H x hx (n+1) p hp
  have hd := hx.agrees n i (fun he => hi (bot_unique ((part_support H x _ _).trans_eq he)))
  have hpr := hp.trans (thread_le H x hx)
  exact conflict H _ ⟨r,hr.trans hpr⟩ hm
    (H.stronger _ _ _ _ (nd H _ i).property hle hd)
    (H.stronger _ _ _ _ hpr hr ht)

theorem singleton_contradiction (hx : Good H x) (h : ∀ᶠ y in F, y ≠ x) : False := by
  let u := fun n => (bit n (x n) : Event B)
  have hm := S.all 0 u (fun n => S.digits 0 _ _)
  have hh := H.countable 0 _ u (thread_le H x hx) (fixed_bit H x hx)
  apply absZero H 0 ⟨_,thread_le H x hx⟩ hm _ hh
  apply h.mono
  intro y hy
  have he : ∃ i, y i ≠ x i := by
    by_contra! he
    exact hy (funext he)
  obtain ⟨i,hi⟩ := he
  apply bot_unique
  apply iInf_le_of_le i
  simp [u,bit,hi]

end OMA.S_mo_304276

open OMA.S_mo_304276

theorem OMA.solution : type_of% @OMA.S_mo_304276.main := by
  intro B _ T F _ single S root h
  obtain ⟨H⟩ := h
  obtain ⟨x,hx⟩ := pick_ray H
  exact singleton_contradiction H x hx (single x)
