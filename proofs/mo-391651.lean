import OMAStatements.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

theorem bad [NoMaxOrder T] [Nonempty S] (m : World S T) : ¬ Literal m := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty S›
  obtain ⟨d,hd⟩ := exists_gt (m.typ y)
  obtain ⟨x,hx⟩ := h d
  have no : y ∉ m.el x := fun hy => ((hx y).mp hy).2 hy
  exact no ((hx y).mpr ⟨hd,no⟩)

theorem Hierarchy.lt (h : Hierarchy m) (mem : y ∈ m.el x) : m.typ y < m.typ x :=
  (h.rank x _).mp le_rfl _ mem

omit [LinearOrder T] in
theorem IsOrd.down (hx : IsOrd m x) (mem : y ∈ m.el x) : IsOrd m y :=
  ⟨hx.2 _ mem,fun _ hz => hx.2 _ (hx.1 _ mem _ hz)⟩

variable [WellFoundedLT T]

theorem rankInduction {P : S → Prop} (x : S)
    (step : ∀ y, (∀ z, m.typ z < m.typ y → P z) → P y) : P x := by
  suffices ∀ t, ∀ y, m.typ y = t → P y from this _ x rfl
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro y hy
    exact step y fun z hz => ih _ (hz.trans_eq hy) z rfl

theorem below (h : Hierarchy m) (hy : IsOrd m y) :
    ∀ x, IsOrd m x → m.typ x < m.typ y → x ∈ m.el y := by
  induction y using rankInduction (m := m) with
  | step y ih =>
    intro x hx lt
    have ex : ∃ z ∈ m.el y, m.typ x ≤ m.typ z := by
      by_contra no
      have le := (h.rank y (m.typ x)).mpr (fun z hz => lt_of_not_ge
        (fun l => no ⟨z,hz,l⟩))
      exact lt.not_ge le
    obtain ⟨z,hz,xz⟩ := ex
    have hz' := hy.down hz
    rcases xz.eq_or_lt with eq|l
    · have same : x = z := by
        apply h.ext
        apply Set.ext
        intro a
        exact ⟨fun ha => ih z (h.lt hz) hz' a (hx.down ha) ((h.lt ha).trans_eq eq),
          fun ha => ih x lt hx a (hz'.down ha) ((h.lt ha).trans_eq eq.symm)⟩
      exact same.symm ▸ hz
    · exact hy.1 _ hz _ (ih z (h.lt hz) hz' x hx l)

theorem ordEq (h : Hierarchy m) (hx : IsOrd m x) (hy : IsOrd m y)
    (eq : m.typ x = m.typ y) : x = y := by
  apply h.ext
  apply Set.ext
  intro z
  exact ⟨fun hz => below h hy z (hx.down hz) ((h.lt hz).trans_eq eq),
    fun hz => below h hx z (hy.down hz) ((h.lt hz).trans_eq eq.symm)⟩

theorem rep (h : Hierarchy m) (t : T) : ∃ a, IsOrd m a ∧ m.typ a = t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    obtain ⟨a,ha⟩ := h.initial t
    have ord : IsOrd m a := by
      refine ⟨?_,fun y hy => ((ha y).mp hy).2.1⟩
      intro y hy z hz
      have p := (ha y).mp hy
      exact (ha z).mpr ⟨(h.lt hz).trans p.1,p.2.down hz⟩
    have le : m.typ a ≤ t := (h.rank a t).mpr fun y hy => ((ha y).mp hy).1
    refine ⟨a,ord,le_antisymm le (le_of_not_gt ?_)⟩
    intro lt
    obtain ⟨b,hb,eq⟩ := ih _ lt
    have mem := (ha b).mpr ⟨eq.trans_lt lt,hb⟩
    exact (h.lt mem).ne eq

theorem identify (h : Hierarchy m) : Identifies m := by
  refine ⟨?_,fun _ _ hx hy => ⟨h.lt,below h hy _ hx⟩⟩
  intro t
  obtain ⟨a,ha,eq⟩ := rep h t
  exact ⟨a,⟨ha,eq⟩,fun _ hb => ordEq h hb.1 ha (hb.2.trans eq.symm)⟩

def Next (d e : T) := ∀ t, t < e ↔ t ≤ d

theorem next [NoMaxOrder T] (d : T) : ∃ e, Next d e := by
  obtain ⟨z,hz⟩ := exists_gt d
  obtain ⟨e,he,least⟩ := wellFounded_lt.has_min {t | d < t} ⟨z,hz⟩
  exact ⟨e,fun t => ⟨fun l => le_of_not_gt fun lt => least t lt l,fun l => lt_of_le_of_lt l he⟩⟩

omit [WellFoundedLT T] in
theorem Next.lt (n : Next d e) : d < e := (n d).mpr le_rfl

end OMA.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

def SmallOrd (m : World S T) (d : T) (a : S) := m.typ a < d ∧ IsOrd m a

def Edge {S T : Type} (m : World S T) (r x a : S) :=
  ∃ w ∈ m.el r, x ∈ m.el w ∧ a ∈ m.el w

def CorrectAt (m : World S T) (d : T) (r x : S) :=
  ∀ a, SmallOrd m d a → (Edge m r x a ↔ m.typ x = m.typ a)

/-- This test for a graph uses just bounded set language once the
domain and its ordinals have been recognized. -/
def Bounds (m : World S T) (d : T) (r x a : S) :=
  ∀ b, SmallOrd m d b →
    (b ∉ m.el a ↔ ∀ y ∈ m.el x, ∀ z, SmallOrd m d z → Edge m r y z → z ∈ m.el b)

def Good (m : World S T) (d : T) (r : S) :=
  ∀ x, m.typ x < d → ∀ a, SmallOrd m d a → (Edge m r x a ↔ Bounds m d r x a)

theorem rankPair (h : Hierarchy m) (hw : Pair m z x y)
    (hx : m.typ x < d) (hy : m.typ y < d) : m.typ z ≤ d := by
  apply (h.rank _ _).mpr
  intro b hb
  rcases (hw b).mp hb with rfl|rfl
  · exact hx
  · exact hy

theorem twoSteps (h : Hierarchy m) (n : Next d e) (k : Next e u) :
    (∃ y, m.typ y < u ∧ x ∈ m.el y ∧ ∃ z, m.typ z < u ∧ y ∈ m.el z) ↔ m.typ x < d := by
  constructor
  · rintro ⟨y,_,xy,z,hz,yz⟩
    have l := lt_of_lt_of_le (h.lt yz) ((k _).mp hz)
    exact lt_of_lt_of_le (h.lt xy) ((n _).mp l)
  · intro hx
    obtain ⟨y,hy⟩ := h.pair x x
    obtain ⟨z,hz⟩ := h.pair y y
    have l := (n _).mpr (rankPair h hy hx hx)
    exact ⟨y,l.trans k.lt,(hy _).mpr (Or.inl rfl),z,
      (k _).mpr (rankPair h hz l l),(hz _).mpr (Or.inl rfl)⟩

variable [WellFoundedLT T]

theorem bounds_iff (h : Hierarchy m) (hx : m.typ x < d) (ha : SmallOrd m d a)
    (ih : ∀ y ∈ m.el x, CorrectAt m d r y) :
    Bounds m d r x a ↔ m.typ x = m.typ a := by
  have all (b : S) (hb : SmallOrd m d b) :
      (∀ y ∈ m.el x, ∀ z, SmallOrd m d z → Edge m r y z → z ∈ m.el b) ↔
      m.typ x ≤ m.typ b := by
    rw [h.rank]
    constructor
    · intro condition y hy
      obtain ⟨z,hz,eq⟩ := rep h (m.typ y)
      have hz' : SmallOrd m d z := ⟨eq.trans_lt ((h.lt hy).trans hx),hz⟩
      exact eq.symm.trans_lt (h.lt (condition y hy z hz' ((ih y hy z hz').mpr eq.symm)))
    · intro lt y hy z hz edge
      exact below h hb.2 z hz.2 (((ih _ hy _ hz).mp edge).symm.trans_lt (lt y hy))
  have left (b : S) (hb : SmallOrd m d b) :
      b ∉ m.el a ↔ m.typ a ≤ m.typ b :=
    (not_congr ((identify h).2 _ _ hb.2 ha.2)).trans not_lt
  constructor
  · intro test
    have le := (all _ ha).mp ((test _ ha).mp ((left _ ha).mpr le_rfl))
    obtain ⟨b,hb,eq⟩ := rep h (m.typ x)
    have hb' : SmallOrd m d b := ⟨eq.trans_lt hx,hb⟩
    have ge := (left _ hb').mp ((test _ hb').mpr ((all _ hb').mpr eq.symm.le))
    exact le_antisymm le (ge.trans eq.le)
  · intro eq b hb
    rw [left b hb,all b hb,eq]

theorem good_iff (h : Hierarchy m) :
    Good m d r ↔ ∀ x, m.typ x < d → CorrectAt m d r x := by
  constructor
  · intro ok x
    induction x using rankInduction (m := m) with
    | step x ih =>
      intro hx a ha
      exact (ok _ hx _ ha).trans (bounds_iff h hx ha
        fun y hy => ih y (h.lt hy) ((h.lt hy).trans hx))
  · intro ok x hx a ha
    exact (ok _ hx _ ha).trans (bounds_iff h hx ha
      fun y hy => ok _ ((h.lt hy).trans hx)).symm

theorem graph_exists (h : Hierarchy m) (n : Next d e) (k : Next e u) :
    ∃ r, m.typ r < u ∧ Good m d r := by
  obtain ⟨r,hr⟩ := h.table d
  refine ⟨r,(k _).mpr ((h.rank _ _).mpr ?_),(good_iff h).mpr ?_⟩
  · intro w hw
    obtain ⟨x,a,hx,_,eq,pair⟩ := (hr _).mp hw
    exact (n _).mpr (rankPair h pair hx (eq.symm.trans_lt hx))
  · intro x hx a ha
    constructor
    · rintro ⟨w,hw,xb,ab⟩
      obtain ⟨y,z,_,_,eq,pair⟩ := (hr _).mp hw
      have same (b) (hb : b ∈ m.el w) : m.typ b = m.typ z := by
        rcases (pair b).mp hb with rfl|rfl
        · exact eq
        · rfl
      exact (same _ xb).trans (same _ ab).symm
    · intro eq
      obtain ⟨w,hw⟩ := h.pair x a
      exact ⟨w,(hr _).mpr ⟨x,a,hx,ha.2,eq,hw⟩,
        (hw x).mpr (Or.inl rfl),(hw a).mpr (Or.inr rfl)⟩

end OMA.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

variable {v : ℕ → S}

def impliesF (f g : PureF) : PureF := .neg (.both f (.neg g))
def bothWays (f g : PureF) : PureF := .both (impliesF f g) (impliesF g f)
def forallF (f : PureF) : PureF := .neg (.ex (.neg f))

theorem ps_imp (f g : PureF) :
    ps m d (impliesF f g) v ↔ (ps m d f v → ps m d g v) := by
  simp [impliesF,ps]

theorem ps_iff (f g : PureF) :
    ps m d (bothWays f g) v ↔ (ps m d f v ↔ ps m d g v) := by
  simp only [bothWays,ps,ps_imp,iff_def]

theorem ps_all (f : PureF) :
    ps m d (forallF f) v ↔ ∀ y, m.typ y < d → ps m d f (push y v) := by
  simp [forallF,ps]

def transF (i : ℕ) : PureF :=
  forallF (impliesF (.mem 0 (i+1)) (forallF (impliesF (.mem 0 1) (.mem 0 (i+2)))))

def ordF (i : ℕ) : PureF :=
  .both (transF i) (forallF (impliesF (.mem 0 (i+1)) (transF 0)))

def lowF (i : ℕ) : PureF :=
  .ex (.both (.mem (i+1) 0) (.ex (.mem 1 0)))

def smallF (i : ℕ) : PureF := .both (lowF i) (ordF i)

def edgeF (h i j : ℕ) : PureF :=
  .ex (.both (.mem 0 (h+1)) (.both (.mem (i+1) 0) (.mem (j+1) 0)))

theorem ps_trans (h : Hierarchy m) {i : ℕ} (hi : m.typ (v i) < d) :
    ps m d (transF i) v ↔ TransitiveSet m (v i) := by
  simp only [transF,ps_all,ps_imp,ps,push]
  exact ⟨fun f y hy z hz => f y ((h.lt hy).trans hi) hy z
    ((h.lt hz).trans ((h.lt hy).trans hi)) hz,
    fun f y _ hy z _ hz => f y hy z hz⟩

theorem ps_ord (h : Hierarchy m) {i : ℕ} (hi : m.typ (v i) < d) :
    ps m d (ordF i) v ↔ IsOrd m (v i) := by
  simp only [ordF,ps,ps_all,ps_imp,push]
  apply and_congr (ps_trans h hi)
  exact ⟨fun f y hy => (ps_trans (i := 0) (v := push y v) h ((h.lt hy).trans hi)).mp
      (f y ((h.lt hy).trans hi) hy),
    fun f y hy mem => (ps_trans (i := 0) (v := push y v) h hy).mpr (f y mem)⟩

theorem ps_low (h : Hierarchy m) (n : Next d e) (k : Next e u) (i : ℕ) :
    ps m u (lowF i) v ↔ m.typ (v i) < d :=
  twoSteps h n k

theorem ps_small (h : Hierarchy m) (n : Next d e) (k : Next e u) (i : ℕ) :
    ps m u (smallF i) v ↔ SmallOrd m d (v i) := by
  rw [smallF,ps,ps_low h n k]
  exact and_congr_right fun l => ps_ord h ((l.trans n.lt).trans k.lt)

theorem ps_edge (h : Hierarchy m) {j : ℕ} (hj : m.typ (v j) < d) (i a : ℕ) :
    ps m d (edgeF j i a) v ↔ Edge m (v j) (v i) (v a) := by
  simp only [edgeF,ps,push]
  exact ⟨fun ⟨w,_,hw⟩ => ⟨w,hw⟩,fun ⟨w,hw,hb⟩ => ⟨w,(h.lt hw).trans hj,hw,hb⟩⟩

end OMA.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

variable {v : ℕ → S}

/-- Binders from outside in are x, a, b, y, z. The outer free
variable 0 is the rank table under test. -/
def goodF : PureF :=
  forallF (impliesF (lowF 0) (forallF (impliesF (smallF 0)
    (bothWays (edgeF 2 1 0) (forallF (impliesF (smallF 0)
      (bothWays (.neg (.mem 0 1)) (forallF (impliesF (.mem 0 3)
        (forallF (impliesF (smallF 0) (impliesF (edgeF 5 1 0) (.mem 0 2)))))))))))))

theorem all_low (h : Hierarchy m) (n : Next d e) (k : Next e u) (f : PureF) :
    ps m u (forallF (impliesF (lowF 0) f)) v ↔
    ∀ x, m.typ x < d → ps m u f (push x v) := by
  simp only [ps_all,ps_imp,ps_low h n k,push]
  exact ⟨fun a x l => a x ((l.trans n.lt).trans k.lt) l,fun a x _ => a x⟩

theorem all_small (h : Hierarchy m) (n : Next d e) (k : Next e u) (f : PureF) :
    ps m u (forallF (impliesF (smallF 0) f)) v ↔
    ∀ x, SmallOrd m d x → ps m u f (push x v) := by
  simp only [ps_all,ps_imp,ps_small h n k,push]
  exact ⟨fun a x l => a x ((l.1.trans n.lt).trans k.lt) l,fun a x _ => a x⟩

theorem all_members (h : Hierarchy m) {i : ℕ} (hi : m.typ (v i) < u) (f : PureF) :
    ps m u (forallF (impliesF (.mem 0 (i+1)) f)) v ↔
    ∀ x ∈ m.el (v i), ps m u f (push x v) := by
  simp only [ps_all,ps_imp,ps,push]
  exact ⟨fun a x hx => a x ((h.lt hx).trans hi) hx,fun a x _ => a x⟩

theorem ps_good (h : Hierarchy m) (n : Next d e) (k : Next e u) (hv : m.typ (v 0) < u) :
    ps m u goodF v ↔ Good m d (v 0) := by
  rw [goodF,all_low h n k]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [all_small h n k]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [ps_iff,ps_edge (v := push a (push x v)) (j := 2) h hv,all_small h n k]
  apply iff_congr Iff.rfl
  apply forall_congr'
  intro b
  apply forall_congr'
  intro _
  rw [ps_iff,all_members (v := push b (push a (push x v))) (i := 2) h
    ((hx.trans n.lt).trans k.lt)]
  apply iff_congr Iff.rfl
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  rw [all_small h n k]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  rw [ps_imp,ps_edge (v := push z (push y (push b (push a (push x v))))) (j := 5) h hv]
  rfl

end OMA.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

def bump (s : ℕ → ℕ) := fun j => s j + 1
def extend (s : ℕ → ℕ) := push 0 (bump s)

/-- The two maps locate the set and type variables among the
set variables. The additional index is the rank table. -/
def asPure : TypeF → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → PureF
  | .mem i j, _, s, _ => .mem (s i) (s j)
  | .eq i j, _, s, _ => .eq (s i) (s j)
  | .lower i j, _, _, t => .mem (t i) (t j)
  | .hasType i j, l, s, t => edgeF l (s i) (t j)
  | .neg f, l, s, t => .neg (asPure f l s t)
  | .both f g, l, s, t => .both (asPure f l s t) (asPure g l s t)
  | .exS f, l, s, t => .ex (.both (lowF 0) (asPure f (l+1) (extend s) (bump t)))
  | .exT f, l, s, t => .ex (.both (smallF 0) (asPure f (l+1) (bump s) (extend t)))

variable [WellFoundedLT T]

theorem translate (h : Hierarchy m) (n : Next d e) (k : Next e u)
    (f : TypeF) {v : ℕ → S} {l : ℕ} {s t : ℕ → ℕ} {w : ℕ → S} {b : ℕ → T}
    (hr : m.typ (v l) < u) (ok : Good m d (v l))
    (sets : ∀ i, m.typ (v (s i)) < d ∧ v (s i) = w i)
    (types : ∀ i, SmallOrd m d (v (t i)) ∧ m.typ (v (t i)) = b i) :
    ps m u (asPure f l s t) v ↔ ts m d f w b := by
  induction f generalizing l s t v w b with
  | mem i j => rw [asPure,ps,ts,(sets i).2,(sets j).2]
  | eq i j => rw [asPure,ps,ts,(sets i).2,(sets j).2]
  | lower i j =>
    rw [asPure,ps,ts,(identify h).2 _ _ (types i).1.2 (types j).1.2,
      (types i).2,(types j).2]
  | hasType i j =>
    rw [asPure,ps_edge h hr,ts,(good_iff h).mp ok _ (sets i).1 _ (types j).1,
      (sets i).2,(types j).2]
  | neg f ih => exact not_congr (ih hr ok sets types)
  | both f g ih ik => exact and_congr (ih hr ok sets types) (ik hr ok sets types)
  | exS f ih =>
    have step (x : S) (hx : m.typ x < d) :
        ps m u (asPure f (l+1) (extend s) (bump t)) (push x v) ↔
        ts m d f (push x w) b := by
      refine ih hr ok ?_ types
      intro i
      cases i with
      | zero => exact ⟨hx,rfl⟩
      | succ i => exact sets i
    simp only [asPure,ps,ts,ps_low h n k,push]
    exact ⟨fun ⟨x,_,hx,hf⟩ => ⟨x,hx,(step x hx).mp hf⟩,fun ⟨x,hx,hf⟩ =>
      ⟨x,(hx.trans n.lt).trans k.lt,hx,(step x hx).mpr hf⟩⟩
  | exT f ih =>
    have step (a : S) (ha : SmallOrd m d a) :
        ps m u (asPure f (l+1) (bump s) (extend t)) (push a v) ↔
        ts m d f w (push (m.typ a) b) := by
      refine ih hr ok sets ?_
      intro i
      cases i with
      | zero => exact ⟨ha,rfl⟩
      | succ i => exact types i
    simp only [asPure,ps,ts,ps_small h n k,push]
    constructor
    · rintro ⟨a,_,ha,hf⟩
      exact ⟨m.typ a,ha.1,(step a ha).mp hf⟩
    · rintro ⟨i,hi,hf⟩
      obtain ⟨a,ha,rfl⟩ := rep h i
      exact ⟨a,(hi.trans n.lt).trans k.lt,⟨hi,ha⟩,(step a ⟨hi,ha⟩).mpr hf⟩

end OMA.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

def asTyped : PureF → (ℕ → ℕ) → TypeF
  | .mem i j, s => .mem (s i) (s j)
  | .eq i j, s => .eq (s i) (s j)
  | .neg f, s => .neg (asTyped f s)
  | .both f g, s => .both (asTyped f s) (asTyped g s)
  | .ex f, s => .exS (asTyped f (extend s))

theorem converse (f : PureF) {s : ℕ → ℕ} {w v : ℕ → S} {b : ℕ → T}
    (ok : ∀ i, w (s i) = v i) :
    ts m d (asTyped f s) w b ↔ ps m d f v := by
  induction f generalizing s w v with
  | mem i j => rw [asTyped,ts,ps,ok,ok]
  | eq i j => rw [asTyped,ts,ps,ok,ok]
  | neg f ih => exact not_congr (ih ok)
  | both f g ih ik => exact and_congr (ih ok) (ik ok)
  | ex f ih =>
    rw [asTyped,ts,ps]
    apply exists_congr
    intro x
    refine and_congr Iff.rfl (ih ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ok i

def fromPure (f : PureF) : TypeF :=
  .exS (.both (.hasType 0 0)
    (.both (asTyped (ordF 0) id) (asTyped f (push 1 (fun _ => 0)))))

def fromTyped (f : TypeF) : PureF :=
  .both (lowF 0) (.ex (.both goodF (asPure f 0 (fun _ => 1) (fun _ => 2))))

variable [WellFoundedLT T]

theorem toTyped (h : Hierarchy m) (ho : ODef m x) : TDef m x := by
  obtain ⟨d,a,f,ha,hd,defn⟩ := ho
  refine ⟨d,m.typ a,fromPure f,hd,?_⟩
  intro y
  rw [defn]
  apply and_congr Iff.rfl
  let w (z : S) := push z (fun _ => y)
  have ord (z) (hz : m.typ z < d) :
      ts m d (asTyped (ordF 0) id) (w z) (fun _ => m.typ a) ↔ IsOrd m z :=
    (converse (v := w z) _ (fun _ => rfl)).trans (ps_ord h hz)
  have evaluate : ts m d (asTyped f (push 1 (fun _ => 0))) (w a) (fun _ => m.typ a) ↔
      ps m d f (push y (fun _ => a)) := by
    refine converse f ?_
    intro i
    cases i <;> rfl
  rw [fromPure,ts]
  constructor
  · intro sat
    exact ⟨a,hd,rfl,(ord a hd).mpr ha,evaluate.mpr sat⟩
  · rintro ⟨z,hz,eq,oz,sat⟩
    have same : z = a := ordEq h ((ord z hz).mp oz) ha eq
    subst z
    exact evaluate.mp sat

theorem toPure [NoMaxOrder T] (h : Hierarchy m) (ht : TDef m x) : ODef m x := by
  obtain ⟨d,t,f,lt,defn⟩ := ht
  obtain ⟨a,ha,rfl⟩ := rep h t
  obtain ⟨e,n⟩ := next d
  obtain ⟨u,k⟩ := next e
  refine ⟨u,a,fromTyped f,ha,(lt.trans n.lt).trans k.lt,?_⟩
  intro y
  rw [defn,fromTyped,ps,ps_low h n k,ps]
  let v (r : S) := push r (push y fun _ => a)
  have evaluate (r) (hr : m.typ r < u) (ok : Good m d r) (hy : m.typ y < d) :
      ps m u (asPure f 0 (fun _ => 1) (fun _ => 2)) (v r) ↔
        ts m d f (fun _ => y) (fun _ => m.typ a) :=
    translate h n k f hr ok (fun _ => ⟨hy,rfl⟩) (fun _ => ⟨⟨lt,ha⟩,rfl⟩)
  constructor
  · rintro ⟨hy,sat⟩
    obtain ⟨r,hr,ok⟩ := graph_exists h n k
    exact ⟨(hy.trans n.lt).trans k.lt,hy,r,hr,(ps_good (v := v r) h n k hr).mpr ok,
      (evaluate r hr ok hy).mpr sat⟩
  · rintro ⟨_,hy,r,hr,good,sat⟩
    exact ⟨hy,(evaluate r hr ((ps_good (v := v r) h n k hr).mp good) hy).mp sat⟩

end OMA.S_mo_391651

namespace OMA.S_mo_391651

variable {S T : Type} [LinearOrder T] {m : World S T}
variable {x y z a b r : S} {d e u : T}

theorem code_iff : TDef m x ↔ ∃ d a n, coded m x d a n := by
  constructor
  · rintro ⟨d,b,f,desc⟩
    exact ⟨d,b,Encodable.encode f,f,Encodable.encodek f,desc⟩
  · rintro ⟨d,b,_,f,_,desc⟩
    exact ⟨d,b,f,desc⟩

theorem unambiguous (h : Hierarchy m) {a : T} {n : ℕ}
    (p : coded m x d a n) (q : coded m y d a n) : x = y := by
  obtain ⟨f,ef,_,hf⟩ := p
  obtain ⟨g,eg,_,hg⟩ := q
  have eq := Option.some.inj (ef.symm.trans eg)
  subst g
  exact h.ext (Set.ext fun z => (hf z).trans (hg z).symm)

theorem minimize {A : Type} [LinearOrder A] [WellFoundedLT A]
    (P : A → Prop) (ex : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  obtain ⟨a,ha,least⟩ := wellFounded_lt.has_min {b | P b} ex
  exact ⟨a,ha,fun b hb => le_of_not_gt (least b hb)⟩

theorem selects [WellFoundedLT T] (h : Hierarchy m) (td : ∀ x, TDef m x)
    (x : S) (nonempty : (m.el x).Nonempty) : ∃! y, first m x y := by
  obtain ⟨z,hz⟩ := nonempty
  obtain ⟨e,b,k,hk⟩ := code_iff.mp (td z)
  obtain ⟨d,ex,md⟩ := minimize (fun d => ∃ a n, ∃ y ∈ m.el x, coded m y d a n)
    ⟨e,b,k,z,hz,hk⟩
  obtain ⟨a,ex',ma⟩ := minimize (fun a => ∃ n, ∃ y ∈ m.el x, coded m y d a n) ex
  obtain ⟨n,⟨y,hy,c⟩,mn⟩ := minimize (fun n => ∃ y ∈ m.el x, coded m y d a n) ex'
  have picked : first m x y := by
    refine ⟨hy,d,a,n,c,?_⟩
    intro w hw t s i ci
    rcases (md t ⟨s,i,w,hw,ci⟩).eq_or_lt with rfl|lt
    · apply Or.inr
      refine ⟨rfl,?_⟩
      rcases (ma s ⟨i,w,hw,ci⟩).eq_or_lt with rfl|lt
      · exact Or.inr ⟨rfl,mn i ⟨w,hw,ci⟩⟩
      · exact Or.inl lt
    · exact Or.inl lt
  refine ⟨y,picked,?_⟩
  rintro w ⟨hw,t,s,i,ci,least⟩
  rcases least y hy d a n c with lt|⟨rfl,lt|⟨rfl,le⟩⟩
  · exact (lt.not_ge (md _ ⟨s,i,w,hw,ci⟩)).elim
  · exact (lt.not_ge (ma _ ⟨i,w,hw,ci⟩)).elim
  · have eq := le_antisymm le (mn _ ⟨w,hw,ci⟩)
    subst i
    exact unambiguous h ci c

end OMA.S_mo_391651

open OMA.S_mo_391651

theorem OMA.solution : type_of% @OMA.S_mo_391651.main := by
  intro S T _ _ _ _ m
  refine ⟨bad m,fun h => ?_⟩
  have iffDef (x : S) : TDef m x ↔ ODef m x := ⟨toPure h,toTyped h⟩
  exact ⟨identify h,fun _ => code_iff,iffDef,forall_congr' iffDef,selects h⟩
