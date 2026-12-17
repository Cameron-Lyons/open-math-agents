import OMAStatements.S_mo_369529

namespace OMA.S_mo_369529

variable {A : Type}

def ranks (r : Rel A) (x : A) (b : O) (g : Graph A) :=
  (∀ y, r y x → ∃ i < b, g y i) ∧
  ∀ y, r y x → ∀ z, r z y → ∀ i < b, g y i → ∀ j < b, g z j → j < i

def fits (G : Set (Graph A)) (r : Rel A) (x : A) (b : O) :=
  ∃ g ∈ G, ranks r x b g

def short (G : Set (Graph A)) (r : Rel A) (x : A) (v : O) :=
  ∃ b < v, fits G r x b

def progressive (P : Page) (d v : O) :=
  ∀ r ∈ P.orders, ∀ x,
    (∀ y, r y x → short (P.codes d) r y v) → short (P.codes d) r x v

open Fm

def someOrd (i : ℕ) (p : Fm) := neg (ord i (neg p))
def someGraph (p : Fm) := neg (graph (neg p))

def rankForm (x b : ℕ) : Fm :=
  both
    (point 2 (imp (before 2 x) (someOrd 2 (both (lt 2 b) (edge 2 2)))))
    (point 2 (imp (before 2 x) (point 3 (imp (before 3 2)
      (ord 2 (imp (lt 2 b) (imp (edge 2 2)
        (ord 3 (imp (lt 3 b) (imp (edge 3 3) (lt 3 2)))))))))))

def fitForm (x b : ℕ) := someGraph (rankForm x b)

def shortForm (x : ℕ) := someOrd 0 (both (lt 0 1) (fitForm x 0))

def sentence :=
  someOrd 1 (order (point 1
    (imp (point 0 (imp (before 0 1) (shortForm 0))) (shortForm 1))))

/-- Point 0 lies below the parameter at 1 and ordinal 0 is the
least possible target length for the cut at point 0. -/
def cell :=
  both (before 0 1) (both (fitForm 0 0)
    (ord 1 (imp (lt 1 0) (neg (fitForm 0 1)))))

theorem sentenceClosed : boundVars [] [] false false sentence = true := by
  decide

variable {d : O} {E : Set (Rel A)} {G : Set (Graph A)}
  {x : ℕ → A} {o : ℕ → O} {g : Graph A} {r : Rel A}

theorem eval_someOrd (i : ℕ) (p : Fm) :
    eval d E G (someOrd i p) x o g r ↔
    ∃ b < d, eval d E G p x (Function.update o i b) g r := by
  simp [someOrd,eval]

theorem eval_someGraph (p : Fm) :
    eval d E G (someGraph p) x o g r ↔ ∃ h ∈ G, eval d E G p x o h r := by
  simp [someGraph,eval]

theorem eval_fit (a b : ℕ) (ha : a < 2) (hb : b < 2) (hd : o b < d) :
    eval d E G (fitForm a b) x o g r ↔ fits G r (x a) (o b) := by
  have a2 : a ≠ 2 := ha.ne
  have b2 : b ≠ 2 := hb.ne
  have b3 : b ≠ 3 := by omega
  simp only [fitForm,eval_someGraph,rankForm,eval,eval_someOrd,Function.update_self,
    Function.update_of_ne a2,Function.update_of_ne b2,Function.update_of_ne b3,
    Function.update_of_ne (show (2:ℕ) ≠ 3 by decide)]
  unfold fits ranks
  refine exists_congr fun h => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨allY,mon⟩
    exact ⟨fun y hy => by
      obtain ⟨i,_,hi,t⟩ := allY y hy
      exact ⟨i,hi,t⟩,
      fun y hy z hz i hi t j hj u =>
        mon y hy z hz i (hi.trans hd) hi t j (hj.trans hd) hj u⟩
  · rintro ⟨allY,mon⟩
    exact ⟨fun y hy => by
      obtain ⟨i,hi,t⟩ := allY y hy
      exact ⟨i,hi.trans hd,hi,t⟩,
      fun y hy z hz i _ hi t j _ hj u => mon y hy z hz i hi t j hj u⟩

theorem eval_short (a : ℕ) (ha : a < 2) (hd : o 1 < d) :
    eval d E G (shortForm a) x o g r ↔ short G r (x a) (o 1) := by
  simp only [shortForm,eval_someOrd,eval,Function.update_self,
    Function.update_of_ne (show (1:ℕ) ≠ 0 by decide)]
  constructor
  · rintro ⟨b,hb,bv,e⟩
    exact ⟨b,bv,(eval_fit a 0 ha (by decide)
      (o := Function.update o 0 b) (by simpa using hb)).mp e⟩
  · rintro ⟨b,bv,e⟩
    have hb := bv.trans hd
    exact ⟨b,hb,bv,(eval_fit a 0 ha (by decide)
      (o := Function.update o 0 b) (by simpa using hb)).mpr e⟩

theorem eval_sentence (P : Page) :
    P.satisfies d sentence ↔ ∃ v < d, progressive P d v := by
  unfold Page.satisfies sentence
  rw [eval_someOrd]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have e : Function.update (fun _ : ℕ => (0:O)) 1 v 1 < d := by simpa using hv
  simp only [eval, eval_short 0 (by decide) e,eval_short 1 (by decide) e,
    Function.update_self,Function.update_of_ne (show (1:ℕ) ≠ 0 by decide),progressive]

def column (P : Page) (d : O) (r : Rel P.Pt) (a : P.Pt) : Graph P.Pt :=
  fun y b => b < d ∧ eval d P.orders (P.codes d) cell
    (Function.update (fun _ => a) 0 y) (fun _ => b) (fun _ _ => False) r

theorem column_iff (P : Page) (s : Rel P.Pt) (a y : P.Pt) (b : O) :
    column P d s a y b ↔ b < d ∧ s y a ∧ fits (P.codes d) s y b ∧
      ∀ j < b, ¬ fits (P.codes d) s y j := by
  unfold column
  refine and_congr_right fun hb => ?_
  simp only [cell,eval,Function.update_self,Function.update_of_ne (show (1:ℕ) ≠ 0 by decide),
    Function.update_of_ne (show (0:ℕ) ≠ 1 by decide)]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact eval_fit 0 0 (by decide) (by decide) (o := fun _ => b) hb
  constructor
  · intro h j hj e
    have jd := hj.trans hb
    exact h j jd hj ((eval_fit 0 1 (by decide) (by decide)
      (o := Function.update (fun _ => b) 1 j) (by simpa using jd)).mpr e)
  · intro h j jd hj e
    exact h j hj ((eval_fit 0 1 (by decide) (by decide)
      (o := Function.update (fun _ => b) 1 j) (by simpa using jd)).mp e)

end OMA.S_mo_369529

namespace OMA.S_mo_369529

open Ordinal

variable {A : Type} {r : Rel A} {x : A} {G : Set (Graph A)} {b v d : O}

theorem fits.mono {H : Set (Graph A)} (h : fits G r x b) (sub : G ⊆ H) :
    fits H r x b := by
  obtain ⟨g,hg,p⟩ := h
  exact ⟨g,sub hg,p⟩

theorem fits.accessible [IsStrictTotalOrder A r] (h : fits G r x b) : Acc r x := by
  obtain ⟨g,_,allY,mon⟩ := h
  have aux (i : O) : ∀ y, r y x → i < b → g y i → Acc r y := by
    induction i using (wellFounded_lt (α := O)).induction with
    | h i ih =>
      intro y hy hi t
      refine Acc.intro y ?_
      intro z hz
      have zx : r z x := Trans.trans hz hy
      obtain ⟨j,hj,u⟩ := allY z zx
      exact ih j (mon y hy z hz i hi t j hj u) z zx hj u
  refine Acc.intro x ?_
  intro y hy
  obtain ⟨i,hi,t⟩ := allY y hy
  exact aux i y hy hi t

theorem fits.lower [IsWellOrder A r] (h : fits G r x b) : typein r x ≤ b := by
  obtain ⟨g,_,allY,mon⟩ := h
  have aux (i : O) : ∀ y, r y x → i < b → g y i → typein r y ≤ i := by
    induction i using (wellFounded_lt (α := O)).induction with
    | h i ih =>
      intro y hy hi t
      by_contra e
      have iy := lt_of_not_ge e
      obtain ⟨z,ez⟩ := typein_surj r (iy.trans (typein_lt_type r y))
      have zy := (typein_lt_typein r).mp (ez.trans_lt iy)
      have zx : r z x := Trans.trans zy hy
      obtain ⟨j,hj,u⟩ := allY z zx
      have ji := mon y hy z zy i hi t j hj u
      exact (not_le_of_gt ji) (ez ▸ ih j ji z zx hj u)
  by_contra e
  have bx := lt_of_not_ge e
  obtain ⟨y,ey⟩ := typein_surj r (bx.trans (typein_lt_type r x))
  have yx := (typein_lt_typein r).mp (ey.trans_lt bx)
  obtain ⟨i,hi,t⟩ := allY y yx
  exact (not_le_of_gt hi) (ey ▸ aux i y yx hi t)

theorem allCuts (P : Page) (h : progressive P d v) (s : Rel P.Pt) (hs : s ∈ P.orders)
    [IsWellOrder P.Pt s] (y : P.Pt) : short (P.codes d) s y v := by
  induction y using (IsWellFounded.wf (r := s)).induction with
  | h a ih => exact h s hs a ih

theorem fromProgress (P : Page) (h : progressive P d v) : P.bound ≤ v := by
  apply Ordinal.iSup_le
  rintro ⟨r,hr,wo⟩
  let _ := wo
  change type r ≤ v
  by_contra e
  obtain ⟨x,ex⟩ := typein_surj r (lt_of_not_ge e)
  obtain ⟨b,hb,k⟩ := allCuts P h r hr x
  exact (not_le_of_gt hb) (ex ▸ k.lower)

theorem typeBound (P : Page) (s : Rel P.Pt) (hs : s ∈ P.orders)
    [wo : IsWellOrder P.Pt s] : type s ≤ P.bound := by
  unfold Page.bound
  exact Ordinal.le_iSup (fun r : {r : Rel P.Pt // r ∈ P.orders ∧ IsWellOrder P.Pt r} =>
    @type _ r.val r.property.2) ⟨s,hs,wo⟩

end OMA.S_mo_369529

namespace OMA.S_mo_369529

open Ordinal

theorem stage_mono (a : O) : Monotone (stage a) := by
  intro b c bc
  exact add_le_add_right (mul_le_mul_right bc omega0) _

theorem stage_step (a b : O) : stage a (Order.succ b) = stage a b + omega0 := by
  unfold stage
  rw [mul_succ,← add_assoc]

theorem below_stage (a b : O) : b ≤ stage a b := by
  apply le_trans _ le_add_self
  simpa using mul_le_mul_left (one_lt_omega0.le) b

variable (P : Page) (r : Rel P.Pt) [IsWellOrder P.Pt r]

/-- If all earlier cuts have codes, the formula for the least
target length recovers the actual rank of each earlier point. -/
theorem readColumn (x : P.Pt) (d : O) (bd : typein r x ≤ d)
    (h : ∀ y, r y x → fits (P.codes d) r y (typein r y)) :
    ranks r x (typein r x) (column P d r x) := by
  have key (y) (hy : r y x) (i) : column P d r x y i ↔ i = typein r y := by
    rw [column_iff]
    constructor
    · rintro ⟨_,_,f,m⟩
      exact le_antisymm (le_of_not_gt fun lt => m _ lt (h _ hy)) f.lower
    · rintro rfl
      exact ⟨((typein_lt_typein r).mpr hy).trans_le bd,hy,h y hy,
        fun j hj k => (not_le_of_gt hj) k.lower⟩
  constructor
  · intro y hy
    exact ⟨_,(typein_lt_typein r).mpr hy,(key y hy _).mpr rfl⟩
  · intro y hy z hz i _ a j _ b
    rw [(key y hy i).mp a,(key z (Trans.trans hz hy) j).mp b]
    exact (typein_lt_typein r).mpr hz

theorem early (hr : r ∈ P.orders) (x : P.Pt) :
    fits (P.codes (stage P.ht (Order.succ (typein r x)))) r x (typein r x) := by
  induction x using (IsWellFounded.wf (r := r)).induction with
  | h x ih =>
    rw [stage_step]
    let d := stage P.ht (typein r x)
    have hd : P.ht + omega0 ≤ d := le_self_add
    refine ⟨column P d r x,P.define d hd r hr x cell,
      readColumn P r x d (below_stage _ _) ?_⟩
    intro y hy
    have le := Order.succ_le_of_lt ((typein_lt_typein r).mpr hy)
    exact (ih y hy).mono (P.mono (stage_mono P.ht le))

theorem padded (hr : r ∈ P.orders) : stage P.ht (type r) ≤ P.bound := by
  obtain ⟨s,hs,wo,le⟩ := P.pad r hr inferInstance
  let _ := wo
  exact le.trans (typeBound P s hs)

theorem shortAt (hr : r ∈ P.orders) {d : O} (hd : P.bound ≤ d) (x : P.Pt) :
    short (P.codes d) r x P.bound := by
  refine ⟨typein r x,(typein_lt_type r x).trans_le (typeBound P r hr),?_⟩
  have le := Order.succ_le_of_lt (typein_lt_type r x)
  exact (early P r hr x).mono (P.mono
    ((stage_mono P.ht le).trans ((padded P r hr).trans hd)))

end OMA.S_mo_369529

namespace OMA.S_mo_369529

variable {A : Type} {r u : Rel A} {x : A} {G : Set (Graph A)} {v d : O}

theorem onCut (x y z : A) (h : r y x ∨ y = x) :
    tailOrder u r x z y ↔ r z y := by simp [tailOrder,h]

theorem shorter (h : short G (tailOrder u r x) x v) : short G r x v := by
  obtain ⟨b,hb,g,hg,allY,mon⟩ := h
  refine ⟨b,hb,g,hg,fun y hy => allY y ((onCut x x y (Or.inr rfl)).mpr hy),?_⟩
  intro y hy z hz
  exact mon y ((onCut x x y (Or.inr rfl)).mpr hy) z ((onCut x y z (Or.inl hy)).mpr hz)

/-- The well-ordered cut can occur even in an ill-founded order. -/
theorem wellTail [IsStrictTotalOrder A r] (w : WellFounded u) (h : Acc r x) :
    WellFounded (tailOrder u r x) := by
  have inheritAcc (z) (hz : r z x ∨ z = x) (az : Acc r z) : Acc (tailOrder u r x) z := by
    induction az with
    | intro z _ ih =>
      refine Acc.intro z ?_
      intro t ht
      have tz := (onCut x z t hz).mp ht
      apply ih t tz
      left
      rcases hz with zx | rfl
      · exact Trans.trans tz zx
      · exact tz
  have inside (z) (hz : r z x ∨ z = x) : Acc (tailOrder u r x) z := by
    refine inheritAcc z hz ?_
    rcases hz with hz | rfl
    · exact h.inv hz
    · exact h
  refine WellFounded.intro ?_
  intro z
  induction z using w.induction with
  | h z ih =>
    by_cases hz : r z x ∨ z = x
    · exact inside z hz
    refine Acc.intro z ?_
    intro t ht
    rw [tailOrder,if_neg hz] at ht
    exact ht.elim (inside t) (ih t)

theorem atBound (P : Page) (hd : P.bound ≤ d) : progressive P d P.bound := by
  intro s hs x ih
  let _ := P.strict s hs
  have ax : Acc s x := by
    refine Acc.intro x ?_
    intro y hy
    obtain ⟨_,_,k⟩ := ih y hy
    exact k.accessible
  let r := tailOrder P.base s x
  have hr : r ∈ P.orders := P.cut s hs x
  let _ := P.strict r hr
  let _ : IsWellFounded P.Pt r := ⟨wellTail P.base_wf ax⟩
  let _ : IsWellOrder P.Pt r := IsWellOrder.mk
  exact shorter (shortAt P r hr hd x)

theorem page_iff (P : Page) : P.satisfies d sentence ↔ P.bound < d := by
  rw [eval_sentence]
  exact ⟨fun ⟨_,lt,h⟩ => (fromProgress P h).trans_lt lt,
    fun lt => ⟨P.bound,lt,atBound P lt.le⟩⟩

end OMA.S_mo_369529

open OMA.S_mo_369529

theorem OMA.solution : type_of% @OMA.S_mo_369529.main := by
  refine ⟨sentence,sentenceClosed,?_⟩
  intro pages d
  exact ⟨fun h P hp a => (page_iff P).mp (h P hp a),
    fun h P hp a => (page_iff P).mpr (h P hp a)⟩
