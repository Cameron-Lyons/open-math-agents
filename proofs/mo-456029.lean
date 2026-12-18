import OMAStatements.S_mo_456029

namespace OMA.S_mo_456029

variable {X : Type*} [LinearOrder X] {z : X} {s : X → X} {a m : X → X → X}
variable {w x y b p q t : X}

def Omega (w : X) := Lim w ∧ ∀ y, Lim y → w ≤ y

theorem Arithmetic.omegaExists (h : Arithmetic z s a m) : ∃ w : X, Omega w :=
  h.minimum Lim (.limit .var) h.infinity

theorem Arithmetic.pos (h : Arithmetic z s a m) (hx : Lim x) : z < x := by
  obtain ⟨t,ht⟩ := hx.1
  exact (h.first t).trans_lt ht

theorem Arithmetic.up (h : Arithmetic z s a m) (hx : Lim x) (ht : t < x) : s t < x := by
  obtain ⟨y,hy,hz⟩ := hx.2 t ht
  exact (h.leastAfter _ _ hy).trans_lt hz

theorem Arithmetic.undo (h : Arithmetic z s a m) (hx : x ≠ z) (nh : ¬Lim x) :
    ∃ u, x = s u := by
  have lt := lt_of_le_of_ne (h.first x) (Ne.symm hx)
  by_contra bad
  apply nh
  refine ⟨⟨_,lt⟩,?_⟩
  intro r hr
  exact ⟨s r,h.after r,lt_of_le_of_ne (h.leastAfter r x hr) (fun e => bad ⟨r,e.symm⟩)⟩

theorem Arithmetic.ind (h : Arithmetic z s a m) (P : X → Prop)
    (f : Test s a m P) (step : ∀ u, (∀ v < u, P v) → P u) : ∀ v, P v := by
  intro v
  by_contra nv
  obtain ⟨u,nu,hu⟩ := h.minimum _ (.neg f) ⟨v,nv⟩
  exact nu (step u (fun t ht => by
    by_contra nt
    exact (hu t nt).not_gt ht))

theorem Arithmetic.below (h : Arithmetic z s a m) (hw : Omega w)
    (P : X → Prop) (f : Test s a m P) (init : P z)
    (next : ∀ t < w, P t → P (s t)) : ∀ t < w, P t := by
  apply h.ind _ (.imp (.less .var (.const w)) f)
  intro u prev hu
  by_cases e : u = z
  · exact e.symm ▸ init
  obtain ⟨r,rfl⟩ := h.undo e (fun hr => (hw.2 _ hr).not_gt hu)
  have rw' := (h.after r).trans hu
  exact next r rw' (prev r (h.after r) rw')

theorem StrictBound.hit {f : X → X} (h : StrictBound f b y) (ht : t < y) :
    ∃ u < b, t ≤ f u := by
  by_contra e
  exact (h.2 t (fun u hu => lt_of_not_ge (fun bad => e ⟨u,hu,bad⟩))).not_gt ht

theorem StrictBound.limit {f : X → X} (h : StrictBound f b y) (l : Lim b)
    (grow : ∀ u < b, ∃ v < b, f u < f v) : Lim y := by
  obtain ⟨x,hx⟩ := l.1
  refine ⟨⟨_,h.1 x hx⟩,?_⟩
  intro r hr
  obtain ⟨u,hu,e⟩ := h.hit hr
  obtain ⟨v,hv,gt⟩ := grow u hu
  exact ⟨f v,e.trans_lt gt,h.1 _ hv⟩

end OMA.S_mo_456029

namespace OMA.S_mo_456029

variable {X : Type*} [LinearOrder X] {z : X} {s : X → X} {a m : X → X → X}
variable {w x y b p q t : X}

theorem Arithmetic.lessLeft (h : Arithmetic z s a m) (hx : Lim x) (hy : Lim y)
    (e : y ≤ x) : x < a x y := by
  have lt := (h.addLim x y hx hy e).1 z (h.pos hy)
  rwa [h.addZero] at lt

theorem Arithmetic.sumLimit (h : Arithmetic z s a m) (hx : Lim x) (hy : Lim y)
    (e : y ≤ x) : Lim (a x y) := by
  apply (h.addLim x y hx hy e).limit hy
  intro u hu
  refine ⟨s u,h.up hy hu,?_⟩
  rw [h.addNext]
  exact h.after _

theorem Arithmetic.rightLt (h : Arithmetic z s a m) (hx : Lim x) (r : X) :
    ∀ u, r < u → u ≤ x → a x r < a x u := by
  apply h.ind (fun u => r < u → u ≤ x → a x r < a x u)
    (.imp (.less (.const r) .var) (.imp (.leq .var (.const x))
      (.less (.const _) (.add (.const x) .var))))
  intro u prev hr eu
  by_cases l : Lim u
  · exact (h.addLim _ _ hx l eu).1 _ hr
  have ne : u ≠ z := fun eq => (h.first r).not_gt (hr.trans_eq eq)
  obtain ⟨k,rfl⟩ := h.undo ne l
  rw [h.addNext]
  have le : r ≤ k := le_of_not_gt fun e => (h.leastAfter _ _ e).not_gt hr
  rcases le.lt_or_eq with lt|eq
  · exact (prev k (h.after k) lt ((h.after k).le.trans eu)).trans (h.after _)
  · rw [eq]
    exact h.after _

theorem Arithmetic.rightLe (h : Arithmetic z s a m) (hx : Lim x) (r : X)
    (e : r ≤ y) (hy : y ≤ x) : a x r ≤ a x y := by
  rcases e.lt_or_eq with lt|eq
  · exact (h.rightLt hx _ _ lt hy).le
  · rw [eq]

theorem Arithmetic.one (h : Arithmetic z s a m) (x : X) : m x (s z) = x := by
  rw [h.mulNext,h.mulZero,h.addZero]

theorem Arithmetic.posBlock (h : Arithmetic z s a m) (hw : Omega w) (hx : Lim x) :
    ∀ n < w, z < n → Lim (m x n) ∧ x ≤ m x n := by
  apply h.below hw (fun n => z < n → Lim (m x n) ∧ x ≤ m x n)
    (.imp (.less (.const z) .var) (.conj (.limit (.mul (.const x) .var))
      (.leq (.const x) (.mul (.const x) .var))))
  · intro e
    exact (lt_irrefl _ e).elim
  intro n _ ih _
  rcases (h.first n).lt_or_eq with e|e
  · obtain ⟨l,le⟩ := ih e
    rw [h.mulNext,h.addComm]
    exact ⟨h.sumLimit l hx le,le.trans (h.lessLeft l hx le).le⟩
  · rw [← e,h.one]
    exact ⟨hx,le_rfl⟩

theorem Arithmetic.mid (h : Arithmetic z s a m) (hw : Omega w) (hx : Lim x) :
    Lim (m x w) ∧ x < m x w := by
  have bnd := h.mulLim x w hx hw.1 (hw.2 _ hx)
  constructor
  · apply bnd.limit hw.1
    intro n hn
    refine ⟨s n,h.up hw.1 hn,?_⟩
    rcases (h.first n).lt_or_eq with e|e
    · obtain ⟨l,le⟩ := h.posBlock hw hx _ hn e
      rw [h.mulNext,h.addComm]
      exact h.lessLeft l hx le
    · rw [← e,h.one,h.mulZero]
      exact h.pos hx
  · have lt := bnd.1 _ (h.up hw.1 (h.pos hw.1))
    rwa [h.one] at lt

end OMA.S_mo_456029

namespace OMA.S_mo_456029

variable {X : Type*} [LinearOrder X] {z : X} {s : X → X} {a m : X → X → X}
variable {w x y b p q t : X}

theorem Arithmetic.tail (h : Arithmetic z s a m) (hw : Omega w) (p q : X) :
    ∀ n < w, a p (a q n) = a (a p q) n := by
  apply h.below hw _ (.equal (.add (.const p) (.add (.const q) .var)) (.add (.const _) .var))
  · rw [h.addZero,h.addZero]
  intro t _ e
  rw [h.addNext,h.addNext,h.addNext,e]

/-- Only this restricted reassociation at the first limit is needed. -/
theorem Arithmetic.tailLimit (h : Arithmetic z s a m) (hw : Omega w)
    (hp : Lim p) (hq : Lim q) (e : a q w ≤ p) : a p (a q w) = a (a p q) w := by
  have wq := hw.2 _ hq
  have qp := (h.lessLeft hq hw.1 wq).le.trans e
  have l := h.sumLimit hp hq qp
  have left := h.addLim _ _ hp (h.sumLimit hq hw.1 wq) e
  have right := h.addLim _ _ l hw.1 (hw.2 _ l)
  have middle := h.addLim _ _ hq hw.1 wq
  apply le_antisymm
  · apply left.2
    intro r hr
    obtain ⟨n,hn,le⟩ := middle.hit hr
    have se := h.rightLe hp r le ((middle.1 n hn).le.trans e)
    rw [h.tail hw p q n hn] at se
    exact se.trans_lt (right.1 n hn)
  · apply right.2
    intro n hn
    rw [← h.tail hw p q n hn]
    exact left.1 _ (middle.1 _ hn)

theorem Arithmetic.blockStep (h : Arithmetic z s a m) (hw : Omega w) (hp : Lim p)
    (e : m w w ≤ p) (n : X) (hn : n < w) :
    a p (m w (s n)) = a (a p (m w n)) w := by
  rcases (h.first n).lt_or_eq with lt|eq
  · have bnd := h.mulLim w w hw.1 hw.1 le_rfl
    have l := (h.posBlock hw hw.1 n hn lt).1
    have r : a (m w n) w = m w (s n) := (h.addComm _ _).trans (h.mulNext _ _).symm
    rw [← r]
    apply h.tailLimit hw hp l
    rw [r]
    exact (bnd.1 _ (h.up hw.1 hn)).le.trans e
  · rw [← eq,h.one,h.mulZero,h.addZero]

theorem Arithmetic.shift (h : Arithmetic z s a m) (hw : Omega w) (hp : Lim p)
    (e : m w w ≤ p) :
    ∀ n < w, a (a p w) (m w n) = a p (m w (s n)) := by
  have wp := hw.2 _ hp
  have l := h.sumLimit hp hw.1 wp
  have q := e.trans (h.lessLeft hp hw.1 wp).le
  apply h.below hw _ (.equal (.add (.const _) (.mul (.const _) .var))
    (.add (.const _) (.mul (.const _) (.next .var))))
  · rw [h.one,h.mulZero,h.addZero]
  intro n hn ih
  rw [h.blockStep hw l q _ hn,ih,h.blockStep hw hp e _ (h.up hw.1 hn)]

theorem Arithmetic.absorb (h : Arithmetic z s a m) (hw : Omega w) (hp : Lim p)
    (e : m w w ≤ p) : a (a p w) (m w w) ≤ a p (m w w) := by
  have lw := (h.mid hw hw.1).1
  have wp := hw.2 _ hp
  have l := h.sumLimit hp hw.1 wp
  have q := e.trans (h.lessLeft hp hw.1 wp).le
  have bnd := h.mulLim w w hw.1 hw.1 le_rfl
  apply (h.addLim _ _ l lw q).2
  intro r hr
  obtain ⟨n,hn,le⟩ := bnd.hit hr
  have lt := h.rightLe l r le ((bnd.1 _ hn).le.trans q)
  rw [h.shift hw hp e _ hn] at lt
  exact lt.trans_lt ((h.addLim _ _ hp lw e).1 _ (bnd.1 _ (h.up hw.1 hn)))

end OMA.S_mo_456029

namespace OMA.S_mo_456029

variable {X : Type*} [LinearOrder X] {z : X} {s : X → X} {a m : X → X → X}
variable {w x y b p q t : X}

theorem Arithmetic.inj (h : Arithmetic z s a m) : Function.Injective s := by
  intro x y eq
  rcases lt_trichotomy x y with e|e|e
  · exact ((h.leastAfter _ _ e).not_gt ((h.after _).trans_eq eq.symm)).elim
  · exact e
  · exact ((h.leastAfter _ _ e).not_gt ((h.after _).trans_eq eq)).elim

theorem Arithmetic.expand (h : Arithmetic z s a m) (x y : X) :
    m (s x) (s y) = s (a (a (m x y) y) x) := by
  rw [h.mulNext,h.mulComm (s x) y,h.mulNext,h.mulComm y x,
    h.addComm (s x) _,h.addNext,h.addComm y _]

theorem Arithmetic.clash (h : Arithmetic z s a m) (hw : Omega w) : False := by
  have l := (h.mid hw hw.1).1
  obtain ⟨hp,lt⟩ := h.mid hw l
  have e := h.mulComm (s (m w w)) (s w)
  rw [h.expand,h.expand,h.mulComm w (m w w)] at e
  have cross := h.inj e
  have big := h.sumLimit hp l lt.le
  have up := h.lessLeft big hw.1 (hw.2 _ big)
  exact (h.absorb hw hp lt.le).not_gt (up.trans_eq cross.symm)

end OMA.S_mo_456029

open OMA.S_mo_456029

theorem OMA.solution : type_of% @OMA.S_mo_456029.main := by
  intro X _ z s a m h
  obtain ⟨w,hw⟩ := h.omegaExists
  exact h.clash hw
