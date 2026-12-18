import OMAStatements.S_mo_482829
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
Guide to the argument

* sensitive, outside and downward answer II and III. Trace a pure
  formula on a standard finite set. Its trace has a standard code.
  Idealization then turns finite matching into matching at every
  standard argument. A nonstandard subject can always be moved
  outside a given internally finite set.
* cutFm, bridge and cutWorks give the formula for I and prove the three
  schemata. Compare ranks using a common overlying rank with cofinally
  many matching standard levels. Select the least level that works for
  all achievable finite tests, falling back to the original predicate
  if there is no such least level.
* tensor products of a fine ultrafilter give a model with all parameters
  depending on finite prefixes. In fresh the extra coordinate is averaged
  last. los gives elementarity and simultaneous gives full Idealization.
* richLevel closes a rank under countably many witness functions in ZFSet.
  In the constructed model all standard natural numbers are genuine
  numerals. Hence that one rank is a candidate. Well-foundedness gives
  a least candidate, which the new predicate omits.

Related background on idealization and iterated extensions is in
V. Kanovei, https://arxiv.org/abs/math/9310213. The argument below
constructs the extension and proves its properties directly.
-/

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

def Fm.imp (p q : Fm) := (p.conj q.neg).neg
def Fm.bi (p q : Fm) := (p.imp q).conj (q.imp p)
def Fm.un (p : Fm) := p.neg.ex.neg

theorem vImp (p q : Fm) (x : U) :
    val W E allU S (p.imp q) x ↔ (val W E allU S p x → val W E allU S q x) := by
  simp [Fm.imp,val]

theorem vBi (p q : Fm) (x : U) :
    val W E allU S (p.bi q) x ↔ (val W E allU S p x ↔ val W E allU S q x) := by
  simp only [Fm.bi,val,vImp,iff_def]

theorem vAll (p : Fm) (x : U) :
    val W E allU S p.un x ↔ ∀ y, val W E allU S p (W.pair y x) := by
  simp [Fm.un,val,allU]

theorem vEx (p : Fm) (x : U) :
    val W E allU S p.ex x ↔ ∃ y, val W E allU S p (W.pair y x) := by
  simp [val,allU]

theorem transF (h : T W E S) {a : U} (ha : S a) (f : Fm) (A : U → Prop)
    (eq : ∀ x, val W E allU no f (W.pair x a) ↔ A x)
    (he : ∃ x, A x) : ∃ x, S x ∧ A x := by
  have : ∃ x, val W E allU no f (W.pair x a) := by simpa only [eq] using he
  simpa only [eq] using h f a ha this

theorem idealF (h : I W E S) (a : U) (f : Fm) (B : U → U → Prop)
    (eq : ∀ y x, val W E allU no f (W.pair y (W.pair x a)) ↔ B y x)
    (he : ∀ b, S b → W.fin b → ∃ y, ∀ x, W.mem x b → B y x) :
    ∃ y, ∀ x, S x → B y x := by
  simp_rw [← eq] at he ⊢
  exact h f a he

theorem trSub (h : Start W E S c) {d b : U} (hd : S d) (hb : S b)
    (ht : ∀ x, S x → W.mem x d → W.mem x b) : ∀ x, W.mem x d → W.mem x b := by
  intro x hx
  by_contra ny
  have e := transF h.transfer (h.closed.2.2 _ _ hd hb)
    (.conj (.mem (.l .v) (.l (.r .v))) (.neg (.mem (.l .v) (.r (.r .v)))))
    (fun z => W.mem z d ∧ ¬W.mem z b)
    (by intro z; simp only [val,term,h.basis.fst,h.basis.snd]) ⟨x,hx,ny⟩
  obtain ⟨z,hz,u,v⟩ := e
  exact v (ht z hz u)

theorem shutTerm {D : U → Prop} (h : Shut W D) {x : U} (hx : D x) (t : Tm) :
    D (term W t x) := by
  induction t with
  | v => exact hx
  | z => exact h.1
  | l t ih => exact (h.2.1 _ ih).1
  | r t ih => exact (h.2.1 _ ih).2
  | mk t u it iu => exact h.2.2 _ _ it iu

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

def replaceSt (q : Fm) : Fm → Fm
  | .st t => .sub t q
  | .neg p => .neg (replaceSt q p)
  | .conj p r => .conj (replaceSt q p) (replaceSt q r)
  | .sub t p => .sub t (replaceSt q p)
  | .ex p => .ex (replaceSt q p)
  | p => p

theorem replacement (q p : Fm) (x : U) :
    val W E allU S (replaceSt q p) x ↔ val W E allU (readFm W E S q) p x := by
  induction p generalizing x <;> simp_all only [replaceSt,val,readFm]

theorem clean (p : Fm) (x : U) :
    val W E allU S (replaceSt (.neg (.eq .v .v)) p) x ↔ val W E allU no p x := by
  rw [replacement]
  have e : readFm W E S (.neg (.eq .v .v)) = no := by
    funext y
    simp [readFm,val,no]
  rw [e]

def Similar (W : World U) (E : Tests U) (S : U → Prop) (f : Fm) (x y : U) :=
  ∀ i, S i → (val W E allU no f (W.pair x i) ↔ val W E allU no f (W.pair y i))

theorem flipSim {f : Fm} {a b : U} (e : Similar W E S f a b) :
    Similar W E S f b a := fun i h => (e i h).symm

def moveTest (f : Fm) : Fm :=
  .ex (.un (.imp (.mem (.l .v) (.l (.r (.r (.r .v)))))
    (.bi (.sub (.mk (.mk (.l (.r .v)) (.l (.r (.r .v)))) (.l .v)) f)
      (.mem (.l .v) (.r (.r (.r (.r .v))))))))

theorem moveTestSpec (h : Basis W E c) (f : Fm) (x a d : U) :
    val W E allU no (moveTest f) (W.pair x (W.pair a d)) ↔
      ∃ z, ∀ i, W.mem i a → (val W E allU no f (W.pair (W.pair z x) i) ↔ W.mem i d) := by
  simp only [moveTest,vEx,vAll,vImp,vBi,val,term,h.fst,h.snd]

theorem forth (h : Start W E S c) {f : Fm} {a b : U}
    (e : Similar W E S (moveTest f) a b) (z : U) :
    ∃ w, Similar W E S f (W.pair z a) (W.pair w b) := by
  let t : Tm := .l (.r .v)
  let u : Tm := .r (.r .v)
  let l : Fm := .bi (.sub (.mk (.l u) t) f) (.sub (.mk (.mk (.l .v) (.r u)) t) f)
  apply idealF h.ideal (W.pair (W.pair z a) b) l
    (fun w i => val W E allU no f (W.pair (W.pair z a) i) ↔
      val W E allU no f (W.pair (W.pair w b) i))
  · intro w i
    simp only [l,t,u,vBi,val,term,h.basis.fst,h.basis.snd]
  intro s hs hf
  obtain ⟨d,hd,bic⟩ := h.standardize
    (.sub (.mk (.r .v) (.l .v)) (replaceSt (.neg (.eq .v .v)) f)) (W.pair z a) s hs
  have tr (i : U) (hi : W.mem i s) :
      val W E allU no f (W.pair (W.pair z a) i) ↔ W.mem i d := by
    have t' := bic i (h.finite _ hs hf i hi)
    simp only [readFm,val,term,h.basis.fst,h.basis.snd,clean,hi,true_and] at t'
    exact t'.symm
  have eq := e (W.pair s d) (h.closed.2.2 _ _ hs hd)
  rw [moveTestSpec h.basis,moveTestSpec h.basis] at eq
  obtain ⟨w,hw⟩ := eq.mp ⟨z,tr⟩
  exact ⟨w,fun i hi => (tr i hi).trans (hw i hi).symm⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

def Tm.substitute : Tm → Tm
  | .v => .l .v
  | .z => .z
  | .l t => .l t.substitute
  | .r t => .r t.substitute
  | .mk t u => .mk t.substitute u.substitute

theorem readSub (t : Tm) (x : U) :
    term W t.substitute x = term W t (W.left x) := by
  induction t <;> simp_all only [Tm.substitute,term]

def forks (p q : Fm) : Fm :=
  let tag : Fm := .eq (.l (.r .v)) .z
  let path : Tm := .mk (.l .v) (.r (.r .v))
  .conj (.imp tag (.sub path p)) (.imp tag.neg (.sub path q))

theorem splitSim (h : Start W E S c) {p q : Fm} {a b : U}
    (e : Similar W E S (forks p q) a b) :
    Similar W E S p a b ∧ Similar W E S q a b := by
  have z := h.closed.1
  have w := h.closed.2.2 _ _ z z
  constructor
  · intro i hi
    have l := e _ (h.closed.2.2 _ _ z hi)
    simpa only [forks,val,term,vImp,h.basis.fst,h.basis.snd,not_true_eq_false,
      true_implies, false_implies,and_true] using l
  · intro i hi
    have l := e _ (h.closed.2.2 _ _ w hi)
    simpa [forks,vImp,val,term,h.basis.fst,h.basis.snd,h.basis.tag.symm] using l

/-- An external formula needs only one internal test with standard arguments. -/
theorem sensitive (h : Start W E S c) (p : Fm) :
    ∃ f, ∀ a b, Similar W E S f a b → (readFm W E S p a ↔ readFm W E S p b) := by
  have basic (q : Fm) (eq : ∀ x, readFm W E S q x ↔ val W E allU no q x) :
      ∃ f, ∀ a b, Similar W E S f a b → (readFm W E S q a ↔ readFm W E S q b) := by
    refine ⟨.sub (.l .v) q,?_⟩
    intro a b e
    rw [eq,eq]
    simpa only [val,term,h.basis.fst] using e _ h.closed.1
  induction p with
  | eq _ _ | mem _ _ | fin _ | lev _ | nat _ | cmp _ _ _ | ref _ _ =>
    apply basic
    intro x
    rfl
  | st t =>
    refine ⟨.eq (.r .v) t.substitute,?_⟩
    intro a b e
    simp only [Similar,val,readSub,term,h.basis.fst,h.basis.snd] at e
    change S (term W t a) ↔ S (term W t b)
    constructor
    · intro ha
      exact ((e _ ha).mp rfl) ▸ ha
    · intro hb
      exact ((e _ hb).mpr rfl) ▸ hb
  | neg p ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨f, fun a b u => not_congr (hf a b u)⟩
  | conj p q ip iq =>
    obtain ⟨f,hf⟩ := ip
    obtain ⟨g,hg⟩ := iq
    refine ⟨forks f g,fun a b e => ?_⟩
    obtain ⟨u,v⟩ := splitSim h e
    exact and_congr (hf a b u) (hg a b v)
  | sub t p ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨.sub (.mk (.substitute t) (.r .v)) f,?_⟩
    intro a b e
    apply hf
    intro i hi
    simpa only [val,readSub,term,h.basis.fst,h.basis.snd] using e i hi
  | ex p ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨moveTest f,?_⟩
    intro a b e
    simp only [readFm,vEx]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨w,hw⟩ := forth h e z
      exact ⟨w,(hf _ _ hw).mp hz⟩
    · rintro ⟨w,hw⟩
      obtain ⟨z,hz⟩ := forth h (flipSim e) w
      exact ⟨z,(hf _ _ hz).mp hw⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

theorem finiteSolution (h : Start W E S c) (p : Fm) {a b x : U}
    (ha : S a) (hb : W.fin b)
    (inside : ∀ y, val W E allU no p (W.pair y a) → W.mem y b)
    (yes : val W E allU no p (W.pair x a)) : S x := by
  obtain ⟨d,hd⟩ := h.basis.sep p a b
  have small := h.basis.small _ hb d (fun y hy => ((hd y).mp hy).1)
  have eq (y) : W.mem y d ↔ val W E allU no p (W.pair y a) := by
    rw [hd]
    exact and_iff_right_of_imp (inside y)
  let f : Fm := .conj (.fin (.l .v)) (.un (.bi (.mem (.l .v) (.l (.r .v)))
    (.sub (.mk (.l .v) (.r (.r .v))) p)))
  obtain ⟨r,sr,fr,ar⟩ := transF h.transfer ha f
    (fun r => W.fin r ∧ ∀ y, W.mem y r ↔ val W E allU no p (W.pair y a))
    (by intro r; simp only [f,val,vAll,vBi,term,h.basis.fst,h.basis.snd]) ⟨d,small,eq⟩
  exact h.finite _ sr fr _ ((ar x).mpr yes)

theorem outside (h : Start W E S c) (f : Fm) {x b : U} (nx : ¬S x) (hb : W.fin b) :
    ∃ y, ¬W.mem y b ∧ Similar W E S f x y := by
  let t : Tm := .l (.r .v)
  let u : Tm := .r (.r .v)
  let l : Fm := .conj (.neg (.mem (.l .v) (.r u)))
    (.bi (.sub (.mk (.l u) t) f) (.sub (.mk (.l .v) t) f))
  suffices ∃ y, ∀ i, S i → ¬W.mem y b ∧
      (val W E allU no f (W.pair x i) ↔ val W E allU no f (W.pair y i)) by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,(hy _ h.closed.1).1,fun i hi => (hy i hi).2⟩
  apply idealF h.ideal (W.pair x b) l
  · intro y i
    simp only [l,t,u,val,vBi,term,h.basis.fst,h.basis.snd]
  intro s hs fs
  obtain ⟨d,hd,tr⟩ := h.standardize
    (.sub (.mk (.r .v) (.l .v)) (replaceSt (.neg (.eq .v .v)) f)) x s hs
  have tr' (i) (hi : W.mem i s) : val W E allU no f (W.pair x i) ↔ W.mem i d := by
    have et := tr i (h.finite _ hs fs i hi)
    simp only [readFm,val,term,h.basis.fst,h.basis.snd,clean,hi,true_and] at et
    exact et.symm
  let p : Fm := .un (.imp (.mem (.l .v) (.l (.r (.r .v))))
    (.bi (.sub (.mk (.l (.r .v)) (.l .v)) f) (.mem (.l .v) (.r (.r (.r .v))))))
  have eq (y) : val W E allU no p (W.pair y (W.pair s d)) ↔
      ∀ i, W.mem i s → (val W E allU no f (W.pair y i) ↔ W.mem i d) := by
    simp only [p,vAll,vImp,vBi,val,term,h.basis.fst,h.basis.snd]
  by_contra bad
  apply nx
  apply finiteSolution h p (h.closed.2.2 _ _ hs hd) hb _ ((eq x).mpr tr')
  intro y hy
  by_contra ny
  exact bad ⟨y,fun i hi => ⟨ny,(tr' i hi).trans ((eq y).mp hy i hi).symm⟩⟩

theorem internalBound (h : Start W E S c) {A : U → Prop} (ha : I W E A) (x : U)
    (hx : A x) : ∃ b, W.fin b ∧ ∀ z, A z → W.mem z b := by
  obtain ⟨b,hb⟩ := idealF ha W.zero (.conj (.fin (.l .v)) (.mem (.l (.r .v)) (.l .v)))
    (fun b z => W.fin b ∧ W.mem z b)
    (by intro b z; simp only [val,term,h.basis.fst,h.basis.snd])
    (fun d _ fd => ⟨d,fun _ hz => ⟨fd,hz⟩⟩)
  exact ⟨b,(hb _ hx).1,fun z hz => (hb _ hz).2⟩

theorem downward (p : Fm) (hp : Pseudo c p) : Below c p := by
  intro U W E S h x hx
  obtain ⟨b,fb,inside⟩ := internalBound h (hp U W E S h).2.1 x hx
  obtain ⟨f,hf⟩ := sensitive h p
  by_contra nx
  obtain ⟨y,ny,sim⟩ := outside h f nx fb
  exact ny (inside _ ((hf x y sim).mp hx))

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

/-- Common comparison with w avoids any appeal to a uniform truth predicate. -/
def Good (W : World U) (E : Tests U) (S : U → Prop) (i k : U) :=
  ∃ w, W.level w ∧ E.compare i k w ∧ ∀ x, S x → W.mem x w ∧
    ∃ d, S d ∧ W.level d ∧ W.mem x d ∧ E.compare i d w

def Candidate (W : World U) (E : Tests U) (S : U → Prop) (k : U) :=
  S k ∧ W.level k ∧ ∀ i, S i → W.nat i →
    (∃ t, S t ∧ W.level t ∧ Good W E S i t) → Good W E S i k

def First (W : World U) (E : Tests U) (S : U → Prop) (k : U) :=
  Candidate W E S k ∧ ∀ d, Candidate W E S d → ∀ x, W.mem x k → W.mem x d

def Cut (W : World U) (E : Tests U) (S : U → Prop) (x : U) :=
  S x ∧ ∀ k, First W E S k → W.mem x k

def goodFm : Fm :=
  let w₁ : Tm := .l .v
  let idx : Tm := .l (.r .v)
  let d₁ : Tm := .l .v
  let x₂ : Tm := .l (.r .v)
  let w₃ : Tm := .l (.r (.r .v))
  let i₃ : Tm := .l (.r (.r (.r .v)))
  .ex (.conj (.lev w₁) (.conj (.cmp idx (.r (.r .v)) w₁)
    (.un (.imp (.st (.l .v)) (.conj (.mem (.l .v) (.l (.r .v)))
      (.ex (.conj (.st d₁) (.conj (.lev d₁) (.conj (.mem x₂ d₁) (.cmp i₃ d₁ w₃))))))))))

def candidateFm : Fm :=
  let i : Tm := .l .v
  let t : Tm := .l .v
  .conj (.st .v) (.conj (.lev .v)
    (.un (.imp (.st i) (.imp (.nat i) (.imp
      (.ex (.conj (.st t) (.conj (.lev t) (.sub (.mk (.l (.r .v)) t) goodFm)))) goodFm)))))

def firstFm : Fm :=
  .conj candidateFm (.un (.imp (.sub (.l .v) candidateFm)
    (.un (.imp (.mem (.l .v) (.r (.r .v))) (.mem (.l .v) (.l (.r .v)))))))

def cutFm : Fm :=
  .conj (.st .v) (.un (.imp (.sub (.l .v) firstFm) (.mem (.r .v) (.l .v))))

theorem goodSpec (h : Basis W E c) (i k : U) :
    val W E allU S goodFm (W.pair i k) ↔ Good W E S i k := by
  simp only [goodFm,Good,vAll,vImp,val,allU,true_and,term,h.fst,h.snd]

theorem candidateSpec (h : Basis W E c) (k : U) :
    val W E allU S candidateFm k ↔ Candidate W E S k := by
  simp only [candidateFm,Candidate,vAll,vImp,val,allU,true_and,term,h.fst,h.snd,goodSpec h]

theorem firstSpec (h : Basis W E c) (k : U) :
    val W E allU S firstFm k ↔ First W E S k := by
  simp only [firstFm,First,vAll,vImp,val,term,h.fst,h.snd,candidateSpec h]

theorem cutSpec (h : Basis W E c) :
    readFm W E S cutFm = Cut W E S := by
  funext x
  apply propext
  simp only [readFm,cutFm,Cut,vAll,vImp,val,term,h.fst,h.snd,firstSpec h]

theorem cutAt {k x : U} (hk : First W E S k) :
    Cut W E S x ↔ S x ∧ W.mem x k :=
  ⟨fun a => ⟨a.1,a.2 _ hk⟩,fun a => ⟨a.1,fun d e => hk.2 d e.1 x a.2⟩⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

def erase : Fm → Fm
  | .neg p => .neg (erase p)
  | .conj p q => .conj (erase p) (erase q)
  | .sub t p => .sub t (erase p)
  | .ex p => .ex (erase p)
  | .cmp _ _ _ | .ref _ _ => .neg (.eq .v .v)
  | p => p

theorem erased (p : Fm) (x : U) :
    val W E allU no (erase p) x ↔ val W off allU no p x := by
  induction p generalizing x <;> simp_all only [erase,off,val,not_true_eq_false]

def relative : Fm → Fm
  | .neg p => .neg (relative p)
  | .conj p q => .conj (relative p) (relative q)
  | .sub t p => .sub (.mk t.substitute (.r .v)) (relative p)
  | .ex p => .ex (.conj (.mem (.l .v) (.r (.r .v)))
      (.sub (.mk (.mk (.l .v) (.l (.r .v))) (.r (.r .v))) (relative p)))
  | .cmp _ _ _ | .ref _ _ => .neg (.eq .v .v)
  | p => .sub (.l .v) p

theorem relSpec (h : Basis W E c) (p : Fm) (k x : U) :
    val W E allU no (relative p) (W.pair x k) ↔ val W off (part W k) no p x := by
  induction p generalizing x <;>
    simp_all only [relative,off,val,readSub,term,h.fst,h.snd,part,allU,true_and,not_true_eq_false]

theorem baseT (h : T W E S) : T W off S := by
  intro p a ha
  exact transF h ha (erase p) _ (fun _ => erased _ _)

theorem localT (h : Start W E S c) (p : Fm) {x k : U} (hx : S x) (hk : S k)
    (he : val W off (part W k) no (.ex p) x) :
    ∃ z, S z ∧ W.mem z k ∧ val W off (part W k) no p (W.pair z x) := by
  let body : Fm := .conj (.mem (.l .v) (.r (.r .v)))
      (.sub (.mk (.mk (.l .v) (.l (.r .v))) (.r (.r .v))) (relative p))
  apply transF h.transfer (h.closed.2.2 _ _ hx hk) body _ _ he
  intro z
  simp only [body,val,term,h.basis.fst,h.basis.snd,relSpec h.basis]
  rfl

theorem twoRanks (h : Basis W E c) {m : ℕ} {k l : U}
    (a : E.reflects m k) (b : E.reflects m l) : E.compare (W.num m) k l := by
  apply (h.agree _ _ _).mpr
  intro p hp x xr xs
  exact ((h.actual _ _).mp a p hp x xr).trans ((h.actual _ _).mp b p hp x xs).symm

theorem localRank (h : Start W E S c) (m : ℕ) (x) (hx : S x) :
    ∃ k, S k ∧ W.level k ∧ W.mem x k ∧ E.reflects m k := by
    apply transF h.transfer hx
      (.conj (.lev (.l .v)) (.conj (.mem (.r .v) (.l .v)) (.ref m (.l .v)))) _ _ (h.basis.levy m x)
    intro k
    simp only [val,term,h.basis.fst,h.basis.snd]

theorem reflectedAt (h : Start W E S c) (m : ℕ) (k : U) (rk : E.reflects m k) :
    Good W E S (W.num m) k := by
  obtain ⟨w,hw⟩ := idealF h.ideal W.zero
    (.conj (.lev (.l .v)) (.conj (.mem (.l (.r .v)) (.l .v)) (.ref m (.l .v))))
    (fun w x => W.level w ∧ W.mem x w ∧ E.reflects m w)
    (by intro w x; simp only [val,term,h.basis.fst,h.basis.snd])
    (by
      intro s _ _
      obtain ⟨k,hk,hs,hr⟩ := h.basis.levy m s
      exact ⟨k,fun x hx => ⟨hk,h.basis.trans k hk x s hs hx,hr⟩⟩)
  obtain ⟨lw,_,rw⟩ := hw _ h.closed.1
  refine ⟨w,lw,twoRanks h.basis rk rw,?_⟩
  intro x hx
  obtain ⟨d,sd,ld,xd,rd⟩ := localRank h m x hx
  exact ⟨(hw _ hx).2.1,d,sd,ld,xd,twoRanks h.basis rd rw⟩

theorem reflected (h : Start W E S c) (m : ℕ) :
    ∃ k, S k ∧ W.level k ∧ Good W E S (W.num m) k := by
  obtain ⟨k,sk,lk,_,rk⟩ := localRank h m _ h.closed.1
  exact ⟨k,sk,lk,reflectedAt h m k rk⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

theorem bridge (h : Start W E S c) {m : ℕ} {w : U}
    (cover : ∀ x, S x → W.mem x w ∧
      ∃ d, S d ∧ W.level d ∧ W.mem x d ∧ E.compare (W.num m) d w)
    (p : Fm) (hp : weight c p ≤ m) (x : U) (hx : S x) :
    val W off (part W w) no p x ↔ val W off allU no p x := by
  induction p generalizing x with
  | eq | mem | fin | lev | nat | st | cmp | ref => rfl
  | neg p ih =>
    exact not_congr (ih (le_trans (le_max_right _ _) hp) x hx)
  | conj p q ip iq =>
    have t : max (weight c p) (weight c q) ≤ m := (le_max_right _ _).trans hp
    exact and_congr (ip (le_of_max_le_left t) x hx) (iq (le_of_max_le_right t) x hx)
  | sub t p ih =>
    exact ih ((le_max_right _ _).trans hp) _ (shutTerm h.closed hx t)
  | ex p ih =>
    have low : weight c p ≤ m := (le_max_right _ _).trans hp
    constructor
    · intro ex
      obtain ⟨xw,d,sd,ld,xd,dw⟩ := cover _ hx
      have same := (h.basis.agree _ _ _).mp dw
      obtain ⟨z,sz,zd,hz⟩ := localT h p hx sd ((same _ hp x xd xw).mpr ex)
      have pairIn := (h.basis.closed _ ld).2.2 _ _ zd xd
      have sp := h.closed.2.2 _ _ sz hx
      have zw := (same _ low _ pairIn (cover _ sp).1).mp hz
      exact ⟨z,trivial,(ih low _ sp).mp zw⟩
    · intro ex
      obtain ⟨z,sz,hz⟩ := baseT h.transfer p x hx ((vEx _ _).mp ex)
      exact ⟨z,(cover _ sz).1,(ih low _ (h.closed.2.2 _ _ sz hx)).mpr hz⟩

theorem correct (h : Start W E S c) {k : U} (hk : Candidate W E S k)
    (p : Fm) (x : U) (hx : S x) (xk : W.mem x k) :
    val W off (part W k) no p x ↔ val W off allU no p x := by
  let n := weight c p
  obtain ⟨w,_,kw,hw⟩ := hk.2.2 _ (h.nums n) (h.basis.numerals n) (reflected h n)
  have eq := (h.basis.agree _ _ _).mp kw p le_rfl x xk (hw x hx).1
  exact eq.trans (bridge h hw p le_rfl x hx)

theorem transferCut (h : Start W E S c) {k : U} (hk : First W E S k) :
    T W off (Cut W E S) := by
  intro p x hx ex
  obtain ⟨sx,xk⟩ := (cutAt hk).mp hx
  have e := (correct h hk.1 p.ex x sx xk).mpr ((vEx _ _).mpr ex)
  obtain ⟨z,sz,zk,hz⟩ := localT h p sx hk.1.1 e
  exact ⟨z,(cutAt hk).mpr ⟨sz,zk⟩,
    (correct h hk.1 p _ (h.closed.2.2 _ _ sz sx)
      ((h.basis.closed _ hk.1.2.1).2.2 _ _ zk xk)).mp hz⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

variable {U : Type 1} {W : World U} {E : Tests U} {S : U → Prop} {c : Fm ↪ ℕ}

theorem idealCut (h : Start W E S c) {k : U} (hk : First W E S k) :
    I W E (Cut W E S) := by
  intro p a possible
  let body : Fm := .imp (.mem (.l (.r .v)) (.l (.r (.r .v))))
    (.sub (.mk (.l .v) (.mk (.l (.r .v)) (.r (.r (.r .v))))) p)
  have ok (b : U) (sb : S b) (fb : W.fin b) :
      ∃ y, ∀ x, W.mem x b → W.mem x k → val W E allU no p (W.pair y (W.pair x a)) := by
    obtain ⟨d,sd,eq⟩ := h.standardize (.mem (.l .v) (.r .v)) k b sb
    simp only [readFm,val,term,h.basis.fst,h.basis.snd] at eq
    have db := trSub h sd sb (fun x sx hx => ((eq x sx).mp hx).1)
    have dk := trSub h sd hk.1.1 (fun x sx hx => ((eq x sx).mp hx).2)
    have fd := h.basis.small _ fb _ db
    have ik := h.basis.finite _ hk.1.2.1 _ fd dk
    obtain ⟨y,hy⟩ := possible _ ((cutAt hk).mpr ⟨sd,ik⟩) fd
    exact ⟨y,fun x xb xk => hy x ((eq x (h.finite _ sb fb x xb)).mpr ⟨xb,xk⟩)⟩
  obtain ⟨y,hy⟩ := idealF h.ideal (W.pair k a) body _
    (by intro y x; simp only [body,vImp,val,term,h.basis.fst,h.basis.snd]) ok
  exact ⟨y,fun x sx => hy x ((cutAt hk).mp sx).1 ((cutAt hk).mp sx).2⟩

theorem stdCut (h : Start W E S c) {k : U} (hk : First W E S k) :
    Std W E (Cut W E S) := by
  intro p a b hb
  obtain ⟨sb,bk⟩ := (cutAt hk).mp hb
  obtain ⟨d,sd,eq⟩ := h.standardize (replaceSt cutFm p) a b sb
  have db := trSub h sd sb (fun x sx hx => ((eq x sx).mp hx).1)
  have dk := h.basis.subs _ hk.1.2.1 _ _ bk db
  refine ⟨d,(cutAt hk).mpr ⟨sd,dk⟩,?_⟩
  intro x hx
  rw [eq x hx.1]
  exact and_congr_right fun _ => by
    unfold readFm
    rw [replacement,cutSpec h.basis]

theorem cutWorks (c : Fm ↪ ℕ) : Pseudo c cutFm := by
  intro U W E S h
  rw [cutSpec h.basis]
  by_cases ex : ∃ k, First W E S k
  · obtain ⟨k,hk⟩ := ex
    exact ⟨transferCut h hk,idealCut h hk,stdCut h hk⟩
  have eq : Cut W E S = S := by
    funext x
    exact propext ⟨fun hx => hx.1,fun hx => ⟨hx,fun k hk => (ex ⟨k,hk⟩).elim⟩⟩
  rw [eq]
  exact ⟨baseT h.transfer,h.ideal,h.standardize⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

abbrev Index := Finset Z
abbrev Rows := ℕ → Index

def Prefix (n : ℕ) (r s : Rows) := ∀ i < n, r i = s i
def Uses {α : Sort*} (n : ℕ) (u : Rows → α) :=
  ∀ r s, Prefix n r s → u r = u s
def Local {α : Sort*} (u : Rows → α) := ∃ n, Uses n u

noncomputable def fine : Ultrafilter Index := Ultrafilter.of atTop

theorem fineAt (x : Z) : ∀ᶠ b in (fine : Filter Index), x ∈ b := by
  classical
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  exact (eventually_ge_atTop ({x} : Index)).mono fun _ h => h (Finset.mem_singleton_self _)

noncomputable def layer : ℕ → Ultrafilter Rows
  | 0 => pure (fun _ => ∅)
  | n+1 => fine.bind (fun b => (layer n).map (fun r => Function.update r n b))

noncomputable def limitU : Ultrafilter Rows :=
  (Ultrafilter.of (atTop : Filter ℕ)).bind layer

noncomputable abbrev F := (limitU : Filter Rows)

theorem stepLayer (n : ℕ) (p : Rows → Prop) :
    (∀ᶠ r in (layer (n+1) : Filter Rows), p r) ↔
      ∀ᶠ b in (fine : Filter Index), ∀ᶠ r in (layer n : Filter Rows), p (Function.update r n b) :=
  Iff.rfl

variable {n m : ℕ} {α β γ : Type*}

theorem Uses.raise {u : Rows → α} (h : Uses n u) (e : n ≤ m) : Uses m u :=
  fun _ _ eq => h _ _ (fun i hi => eq i (hi.trans_le e))

theorem Uses.update {u : Rows → α} (h : Uses n u) (e : n ≤ m) (r : Rows) (b : Index) :
    u (Function.update r m b) = u r :=
  h _ _ (fun _ hi => Function.update_of_ne (hi.trans_le e).ne _ _)

theorem stableLayer {p : Rows → Prop} (hp : Uses n p) (hm : n ≤ m) :
    (∀ᶠ r in (layer m : Filter Rows), p r) ↔ ∀ᶠ r in (layer n : Filter Rows), p r := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m h ih => simp only [stepLayer,hp.update h,eventually_const,ih]

theorem atLayer {p : Rows → Prop} (hp : Uses n p) :
    (∀ᶠ r in F, p r) ↔ ∀ᶠ r in (layer n : Filter Rows), p r := by
  change (∀ᶠ m in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ),
    ∀ᶠ r in (layer m : Filter Rows), p r) ↔ _
  have h := (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le atTop)
  constructor
  · intro hi
    obtain ⟨m,e,he⟩ := (h.and hi).exists
    exact (stableLayer hp e).mp he
  · intro hi
    exact h.mono fun _ e => (stableLayer hp e).mpr hi

theorem fresh {p : Rows → Index → Prop} (hp : Uses n p)
    (h : ∀ b : Index, ∀ᶠ r in F, p r b) : ∀ᶠ r in F, p r (r n) := by
  have hh : Uses (n+1) (fun r => p r (r n)) := by
    intro r s e
    dsimp only
    rw [hp.raise (Nat.le_succ _) r s e,e n (Nat.lt_succ_self _)]
  rw [atLayer hh,stepLayer]
  apply Eventually.of_forall
  intro b
  have hb : Uses n (fun r => p r b) := fun r s he => congrFun (hp r s he) b
  simpa only [hp.update le_rfl,Function.update_self] using (atLayer hb).mp (h b)

theorem now (x : Z) (n : ℕ) : ∀ᶠ r in F, x ∈ r n := by
  have h : Uses (n+1) (fun r => x ∈ r n) := by
    intro r s he
    dsimp only
    rw [he n (Nat.lt_succ_self _)]
  rw [atLayer h,stepLayer]
  simpa only [Function.update_self,eventually_const] using fineAt x

theorem Local.const (a : α) : Local (fun _ : Rows => a) :=
  ⟨0,fun _ _ _ => rfl⟩

theorem Local.map {u : Rows → α} (h : Local u) (g : α → β) :
    Local (fun r => g (u r)) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun _ _ he => congrArg g (h _ _ he)⟩

theorem Local.both {u : Rows → α} {v : Rows → β} (h : Local u) (k : Local v)
    (g : α → β → γ) : Local (fun r => g (u r) (v r)) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,k⟩ := k
  refine ⟨max n m,fun r s e => ?_⟩
  dsimp only
  rw [h.raise (le_max_left _ _) r s e,k.raise (le_max_right _ _) r s e]

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

abbrev Run := {f : Rows → Z // Local f}

def equivalent : Setoid Run where
  r u v := u.val =ᶠ[F] v.val
  iseqv := ⟨fun _ => EventuallyEq.rfl,fun h => h.symm,fun h g => h.trans g⟩

def M := Quotient equivalent

def box (u : Rows → Z) (h : Local u) : M := Quotient.mk equivalent ⟨u,h⟩

noncomputable def rep (a : M) : Rows → Z := (Quotient.out (s := equivalent) a).val

theorem loc (a : M) : Local (rep a) := (Quotient.out (s := equivalent) a).property

theorem repBox {u : Rows → Z} {h : Local u} : rep (box u h) =ᶠ[F] u :=
  Quotient.exact (Quotient.out_eq (s := equivalent) (box u h))

theorem sameRep (a b : M) : a = b ↔ rep a =ᶠ[F] rep b := by
  constructor
  · rintro rfl
    exact EventuallyEq.rfl
  · intro h
    have e := Quotient.sound (s := equivalent)
      (a := Quotient.out (s := equivalent) a) (b := Quotient.out (s := equivalent) b) h
    exact (Quotient.out_eq (s := equivalent) a).symm.trans (e.trans (Quotient.out_eq b))

def diag (x : Z) : M := box (fun _ => x) (Local.const x)
def Standard (a : M) := ∃ x, diag x = a

theorem repDiag (x : Z) : rep (diag x) =ᶠ[F] fun _ => x := repBox

theorem injDiag : Function.Injective diag := by
  intro x y h
  have e := (repDiag x).symm.trans (((sameRep _ _).mp h).trans (repDiag y))
  exact eventually_const.mp e

noncomputable def unary (f : Z → Z) (a : M) : M := box _ ((loc a).map f)
noncomputable def binary (f : Z → Z → Z) (a b : M) : M := box _ ((loc a).both (loc b) f)

theorem repUnary (f : Z → Z) (a : M) :
    rep (unary f a) =ᶠ[F] fun r => f (rep a r) := repBox

theorem repBinary (f : Z → Z → Z) (a b : M) :
    rep (binary f a b) =ᶠ[F] fun r => f (rep a r) (rep b r) := repBox

theorem unaryDiag (f : Z → Z) (a : Z) : unary f (diag a) = diag (f a) := by
  rw [sameRep]
  exact (repUnary _ _).trans (((repDiag a).fun_comp f).trans (repDiag _).symm)

theorem binaryDiag (f : Z → Z → Z) (a b : Z) :
    binary f (diag a) (diag b) = diag (f a b) := by
  rw [sameRep]
  refine (repBinary _ _ _).trans (EventuallyEq.trans ?_ (repDiag _).symm)
  filter_upwards [repDiag a,repDiag b] with r ha hb
  exact congrArg₂ f ha hb

noncomputable def liftWorld : World M where
  zero := diag ∅
  pair := binary ZFSet.pair
  left := unary universeZ.left
  right := unary universeZ.right
  mem a b := ∀ᶠ r in F, rep a r ∈ rep b r
  fin a := ∀ᶠ r in F, universeZ.fin (rep a r)
  level k := ∀ᶠ r in F, universeZ.level (rep k r)
  nat a := ∀ᶠ r in F, universeZ.nat (rep a r)
  num n := diag (universeZ.num n)

noncomputable def liftTests (c : Fm ↪ ℕ) : Tests M where
  compare n a b := ∀ᶠ r in F, (original c).compare (rep n r) (rep a r) (rep b r)
  reflects m a := ∀ᶠ r in F, (original c).reflects m (rep a r)

theorem repPair (a b : M) :
    rep (liftWorld.pair a b) =ᶠ[F] fun r => ZFSet.pair (rep a r) (rep b r) := repBinary _ _ _

theorem memDiag (x y : Z) : liftWorld.mem (diag x) (diag y) ↔ x ∈ y := by
  change (∀ᶠ r in F, rep (diag x) r ∈ rep (diag y) r) ↔ _
  have e : ∀ᶠ r in F, rep (diag x) r ∈ rep (diag y) r ↔ x ∈ y := by
    filter_upwards [repDiag x,repDiag y] with r hx hy
    simp only [hx,hy]
  exact (eventually_congr e).trans eventually_const

theorem evEx {q : Rows → Z → Prop} (l : Local q) :
    (∀ᶠ r in F, ∃ x, q r x) ↔ ∃ a : M, ∀ᶠ r in F, q r (rep a r) := by
  classical
  constructor
  · intro h
    let pick (p : Z → Prop) := if he : ∃ y, p y then he.choose else (∅ : Z)
    refine ⟨box _ (l.map pick),?_⟩
    filter_upwards [repBox (h := l.map pick),h] with r hr he
    rw [hr]
    simp only [pick,dif_pos he]
    exact he.choose_spec
  · rintro ⟨x,h⟩
    exact h.mono fun _ hx => ⟨_,hx⟩

theorem evAll {q : Rows → Z → Prop} (l : Local q) :
    (∀ᶠ r in F, ∀ x, q r x) ↔ ∀ a : M, ∀ᶠ r in F, q r (rep a r) := by
  constructor
  · exact fun h _ => h.mono fun _ e => e _
  intro h
  by_contra bad
  have e : ∀ᶠ r in F, ∃ x, ¬q r x := by
    simpa only [not_forall] using (Ultrafilter.eventually_not.mpr bad)
  obtain ⟨a,ha⟩ := (evEx (l.map (fun p x => ¬p x))).mp e
  exact (Ultrafilter.eventually_not.mp ha) (h a)

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

theorem repTerm {a : M} {u : Rows → Z} (e : rep a =ᶠ[F] u) (t : Tm) :
    rep (term liftWorld t a) =ᶠ[F] fun r => term universeZ t (u r) := by
  induction t with
  | v => exact e
  | z => exact repDiag ∅
  | l t ih => exact (repUnary _ _).trans (ih.fun_comp universeZ.left)
  | r t ih => exact (repUnary _ _).trans (ih.fun_comp universeZ.right)
  | mk t s ht hs =>
    refine (repPair _ _).trans ?_
    filter_upwards [ht,hs] with r hr kr
    exact congrArg₂ ZFSet.pair hr kr

def Linked (E : Tests M) (B : Tests Z) :=
  (∀ i a b, E.compare i a b ↔ ∀ᶠ r in F, B.compare (rep i r) (rep a r) (rep b r)) ∧
    ∀ m a, E.reflects m a ↔ ∀ᶠ r in F, B.reflects m (rep a r)

theorem allTests (c : Fm ↪ ℕ) : Linked (liftTests c) (original c) :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem noTests : Linked off off :=
  ⟨fun _ _ _ => eventually_const.symm,fun _ _ => eventually_const.symm⟩

set_option maxHeartbeats 600000 in
theorem los {E : Tests M} {B : Tests Z} (h : Linked E B)
    {D : M → Prop} {d : Rows → Z → Prop} (ld : Local d)
    (dh : ∀ x, D x ↔ ∀ᶠ r in F, d r (rep x r))
    (p : Fm) {a : M} {u : Rows → Z} (l : Local u) (e : rep a =ᶠ[F] u) :
    val liftWorld E D no p a ↔ ∀ᶠ r in F, val universeZ B (d r) no p (u r) := by
  induction p generalizing a u with
  | eq s t =>
    rw [val,sameRep]
    apply eventually_congr
    filter_upwards [repTerm e s,repTerm e t] with r hs ht
    simp only [val,hs,ht]
  | mem s t =>
    apply eventually_congr
    filter_upwards [repTerm e s,repTerm e t] with r hs ht
    simp only [val,hs,ht]
    rfl
  | fin t | lev t | nat t =>
    apply eventually_congr
    filter_upwards [repTerm e t] with r ht
    simp only [val,ht]
  | st t => exact eventually_const.symm
  | cmp n s t =>
    rw [val,h.1]
    apply eventually_congr
    filter_upwards [repTerm e n,repTerm e s,repTerm e t] with r hn hs ht
    simp only [val,hn,hs,ht]
  | ref n t =>
    rw [val,h.2]
    apply eventually_congr
    filter_upwards [repTerm e t] with r ht
    simp only [val,ht]
  | neg p ih => simp only [val,ih l e,Ultrafilter.eventually_not]
  | conj p q ip iq => simp only [val,ip l e,iq l e,eventually_and]
  | sub t p ih => exact ih (l.map (term universeZ t)) (repTerm e t)
  | ex p ih =>
    let test := fun (d' : Z → Prop) (x y : Z) =>
      d' y ∧ val universeZ B d' no p (ZFSet.pair y x)
    simp only [val]
    refine Iff.trans ?_ (evEx (ld.both l test)).symm
    apply exists_congr
    intro x
    have hx : rep (liftWorld.pair x a) =ᶠ[F] fun r => ZFSet.pair (rep x r) (u r) := by
      refine (repPair _ _).trans ?_
      exact e.mono fun r he => congrArg (ZFSet.pair (rep x r)) he
    rw [dh,ih ((loc x).both l ZFSet.pair) hx,← eventually_and]

theorem losAll {E : Tests M} {B : Tests Z} (h : Linked E B)
    (p : Fm) {a : M} {u : Rows → Z} (l : Local u) (e : rep a =ᶠ[F] u) :
    val liftWorld E allU no p a ↔ ∀ᶠ r in F, val universeZ B allU no p (u r) :=
  los h (Local.const allU) (fun _ => eventually_const.symm) p l e

theorem losLevel (p : Fm) (k a : M) :
    val liftWorld off (part liftWorld k) no p a ↔
    ∀ᶠ r in F, val universeZ off (part universeZ (rep k r)) no p (rep a r) :=
  los noTests ((loc k).map (part universeZ)) (fun _ => Iff.rfl) p (loc a) EventuallyEq.rfl

theorem elementary (c : Fm ↪ ℕ) (p : Fm) (x : Z) :
    val liftWorld (liftTests c) allU no p (diag x) ↔ val universeZ (original c) allU no p x :=
  (losAll (allTests c) p (Local.const x) (repDiag x)).trans eventually_const

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open ZFSet Order

theorem unpackPair (x y : Z) : unpack (pair x y) = (x,y) := by
  have h : ∃ t : Z × Z, pair t.1 t.2 = pair x y := ⟨(x,y),rfl⟩
  unfold unpack
  rw [dif_pos h]
  exact Prod.ext (pair_inj.mp h.choose_spec).1 (pair_inj.mp h.choose_spec).2

theorem emptyIn {a : O} (ha : IsSuccLimit a) : (∅ : Z) ∈ V_ a :=
  mem_vonNeumann.mpr (by rw [rank_empty];exact ha.bot_lt)

theorem pairIn {a : O} (ha : IsSuccLimit a) {x y : Z} (hx : x ∈ V_ a) (hy : y ∈ V_ a) :
    pair x y ∈ V_ a := by
  have h1 := ha.succ_lt (mem_vonNeumann.mp hx)
  have h2 := ha.succ_lt (mem_vonNeumann.mp hy)
  rw [mem_vonNeumann,pair,rank_pair,rank_singleton,rank_pair]
  exact max_lt (ha.succ_lt h1) (ha.succ_lt (max_lt h1 h2))

theorem outIn {a : O} (ha : IsSuccLimit a) {z : Z} (hz : z ∈ V_ a) :
    (unpack z).1 ∈ V_ a ∧ (unpack z).2 ∈ V_ a := by
  by_cases h : ∃ t : Z × Z, pair t.1 t.2 = z
  · obtain ⟨⟨x,y⟩,rfl⟩ := h
    change pair x y ∈ V_ a at hz
    rw [unpackPair]
    have tr := isTransitive_vonNeumann a
    have t := tr.mem_trans (mem_pair.mpr (Or.inr rfl) : ({x,y} : Z) ∈ pair x y) hz
    exact ⟨tr.mem_trans (mem_pair.mpr (Or.inl rfl)) t,tr.mem_trans (mem_pair.mpr (Or.inr rfl)) t⟩
  · rw [unpack,dif_neg h]
    exact ⟨emptyIn ha,emptyIn ha⟩

theorem shutZ {a : O} (ha : IsSuccLimit a) : Shut universeZ (part universeZ (V_ a)) :=
  ⟨emptyIn ha,fun _ hz => outIn ha hz,fun _ _ hx hy => pairIn ha hx hy⟩

theorem finiteBound {a : O} (ha : IsSuccLimit a) {s : Set Z} (hs : s.Finite)
    (ht : ∀ x ∈ s, x ∈ V_ a) : ∃ b < a, ∀ x ∈ s, ZFSet.rank x < b := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥,ha.bot_lt,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨b,hb,hu⟩ := ih fun y hy => ht y (Set.mem_insert_of_mem _ hy)
    have hx := ha.succ_lt (mem_vonNeumann.mp (ht x (Set.mem_insert _ _)))
    refine ⟨max (succ x.rank) b,max_lt hx hb,?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|h
    · exact (lt_succ _).trans_le (le_max_left _ _)
    · exact (hu y h).trans_le (le_max_right _ _)

theorem finiteIn {a : O} (ha : IsSuccLimit a) {b : Z} (fb : universeZ.fin b)
    (sub : ∀ x ∈ b, x ∈ V_ a) : b ∈ V_ a := by
  obtain ⟨d,hd,t⟩ := finiteBound ha (s := {x : Z | x ∈ b}) fb sub
  exact mem_vonNeumann.mpr ((ZFSet.rank_le_iff.mpr (fun _ hy => t _ hy)).trans_lt hd)

theorem numOne : Function.Injective universeZ.num := by
  intro i j h
  have e := congrArg ZFSet.rank h
  change ((i : O).toZFSet).rank = ((j : O).toZFSet).rank at e
  rw [Ordinal.rank_toZFSet,Ordinal.rank_toZFSet] at e
  exact Nat.cast_injective e

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open ZFSet Order

noncomputable def pickZ (p : Fm) (x : Z) := by
  classical
  exact if he : ∃ y, val universeZ off allU no p (pair y x)
    then he.choose else (∅ : Z)

noncomputable def nextRank (a : O) : O :=
  max (succ a) (ZFSet.range (fun t : Fm × (V_ a) => pickZ t.1 t.2.val)).rank

theorem pickIn {a : O} {x : Z} (hx : x ∈ V_ a) (p : Fm) :
    (pickZ p x).rank < nextRank a := by
  let g := fun t : Fm × (V_ a) => pickZ t.1 t.2.val
  have h : pickZ p x ∈ ZFSet.range g := mem_range.mpr ⟨(p,⟨x,hx⟩),rfl⟩
  exact (rank_lt_of_mem h).trans_le (le_max_right _ _)

def ElementaryZ (k : Z) :=
  ∀ p x, x ∈ k → (val universeZ off (part universeZ k) no p x ↔ val universeZ off allU no p x)

theorem witnessTest {b : O} (hb : IsSuccLimit b)
    (h : ∀ p x, x ∈ V_ b → pickZ p x ∈ V_ b) : ElementaryZ (V_ b) := by
  intro p x hx
  induction p generalizing x with
  | eq | mem | fin | lev | nat | st | cmp | ref => rfl
  | neg p ih => exact not_congr (ih x hx)
  | conj p q ip iq => exact and_congr (ip _ hx) (iq _ hx)
  | sub t p ih => exact ih _ (shutTerm (shutZ hb) hx t)
  | ex p ih =>
    rw [vEx]
    constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨y,(ih _ (pairIn hb hy hx)).mp e⟩
    · intro e
      have hh := h p x hx
      refine ⟨pickZ p x,hh,(ih _ (pairIn hb hh hx)).mpr ?_⟩
      change ∃ y, val universeZ off allU no p (pair y x) at e
      rw [pickZ,dif_pos e]
      exact e.choose_spec

theorem richLevel (z : Z) : ∃ b : O, IsSuccLimit b ∧ z ∈ V_ b ∧ ElementaryZ (V_ b) := by
  let f : ℕ → O := Nat.rec (succ z.rank) (fun _ t => nextRank t)
  let b := ⨆ n, f n
  have below (i) : f i < b :=
    ((lt_succ _).trans_le (le_max_left _ _)).trans_le (Ordinal.le_iSup f (i+1))
  have hz : z.rank < b := (lt_succ _).trans (below 0)
  have hb : IsSuccLimit b := by
    rw [Ordinal.isSuccLimit_iff,isSuccPrelimit_iff_succ_lt]
    refine ⟨(lt_of_le_of_lt (bot_le : (0 : O) ≤ z.rank) hz).ne',?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp ha
    exact (succ_le_of_lt hi).trans_lt (below i)
  refine ⟨b,hb,mem_vonNeumann.mpr hz,witnessTest hb ?_⟩
  intro p x hx
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp (mem_vonNeumann.mp hx)
  exact mem_vonNeumann.mpr ((pickIn (mem_vonNeumann.mpr hi) p).trans (below (i+1)))

theorem pureBasis (c : Fm ↪ ℕ) : Basis universeZ (original c) c where
  fst x y := congrArg Prod.fst (unpackPair x y)
  snd x y := congrArg Prod.snd (unpackPair x y)
  tag := by
    intro eq
    have h : ({∅} : Z) ∈ universeZ.pair universeZ.zero universeZ.zero := mem_pair.mpr (Or.inl rfl)
    rw [← eq] at h
    exact notMem_empty _ h
  irr _ e := (lt_irrefl _) (rank_lt_of_mem e)
  numerals i := ⟨i,rfl⟩
  small _ fa _ sub := Set.Finite.subset fa fun x hx => sub x hx
  sep p a b := ⟨ZFSet.sep (fun x => val universeZ (original c) allU no p (pair x a)) b,
    fun _ => mem_sep⟩
  closed _ h := by obtain ⟨a,ha,rfl⟩ := h; exact shutZ ha
  trans _ h := by
    obtain ⟨a,_,rfl⟩ := h
    exact fun _ _ hy hx => (isTransitive_vonNeumann a).mem_trans hx hy
  subs _ h := by
    obtain ⟨a,_,rfl⟩ := h
    exact fun _ _ hy hx => mem_vonNeumann_of_subset (fun {z} hz => hx z hz) hy
  finite _ h := by
    obtain ⟨a,ha,rfl⟩ := h
    exact fun _ fb sub => finiteIn ha fb sub
  actual _ _ := Iff.rfl
  agree n k l := by
    constructor
    · rintro ⟨m,hm,h⟩
      have e : m = n := numOne hm
      exact e ▸ h
    · exact fun h => ⟨n,rfl,h⟩
  levy n x := by
    obtain ⟨b,hb,xb,el⟩ := richLevel x
    exact ⟨V_ b,⟨b,hb,rfl⟩,xb,fun p _ => el p⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

theorem actualFinite (c : Fm ↪ ℕ) (n : ℕ) : {p | weight c p ≤ n}.Finite := by
  have le (p : Fm) : c p ≤ weight c p := by
    cases p <;> simp [weight]
  exact Set.Finite.of_injOn (fun p h => (le p).trans h)
    (Function.Injective.injOn c.injective) (Set.finite_le_nat n)

theorem evIff {p q : Rows → Prop} :
    (∀ᶠ r in F, p r ↔ q r) ↔ ((∀ᶠ r in F, p r) ↔ ∀ᶠ r in F, q r) := by
  simp only [iff_def,eventually_and,Ultrafilter.eventually_imp]

theorem liftActual (c : Fm ↪ ℕ) (n : ℕ) (k : M) :
    (liftTests c).reflects n k ↔ Reflects liftWorld c n k := by
  let f (p : Fm) (b x : Z) :=
    universeZ.mem x b → (val universeZ off (part universeZ b) no p x ↔ val universeZ off allU no p x)
  change (∀ᶠ r in F, ∀ p ∈ {p | weight c p ≤ n}, ∀ x, f p (rep k r) x) ↔ _
  rw [(actualFinite c n).eventually_all]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [evAll ((loc k).map (f p))]
  apply forall_congr'
  intro a
  rw [losLevel,losAll noTests _ (loc a) EventuallyEq.rfl]
  simp only [f,Ultrafilter.eventually_imp,evIff]
  rfl

theorem liftAgree (c : Fm ↪ ℕ) (n : ℕ) (k l : M) :
    (liftTests c).compare (liftWorld.num n) k l ↔ Matches liftWorld c n k l := by
  let f (p : Fm) (b d x : Z) :=
    universeZ.mem x b → universeZ.mem x d →
      (val universeZ off (part universeZ b) no p x ↔ val universeZ off (part universeZ d) no p x)
  have step : (liftTests c).compare (liftWorld.num n) k l ↔
      ∀ᶠ r in F, ∀ p ∈ {p | weight c p ≤ n}, ∀ x, f p (rep k r) (rep l r) x := by
    apply eventually_congr
    filter_upwards [repDiag (universeZ.num n)] with r h
    change (original c).compare (rep (diag _) r) _ _ ↔ _
    rw [h]
    exact (pureBasis c).agree n _ _
  rw [step,(actualFinite c n).eventually_all]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [evAll ((loc k).both (loc l) (f p))]
  apply forall_congr'
  intro a
  rw [losLevel,losLevel]
  simp only [f,Ultrafilter.eventually_imp,evIff]
  rfl

theorem liftSubset {a b : M} (h : ∀ x, liftWorld.mem x a → liftWorld.mem x b) :
    ∀ᶠ r in F, ∀ z, z ∈ rep a r → z ∈ rep b r := by
  have e := (loc a).both (loc b) (fun x y z => z ∈ x → z ∈ y)
  exact (evAll e).mpr fun z => Ultrafilter.eventually_imp.mpr (h z)

theorem liftSeparate (c : Fm ↪ ℕ) (p : Fm) (a b : M) :
    ∃ d, ∀ x, liftWorld.mem x d ↔ liftWorld.mem x b ∧
      val liftWorld (liftTests c) allU no p (liftWorld.pair x a) := by
  let g (u v : Z) := ZFSet.sep
    (fun x => val universeZ (original c) allU no p (ZFSet.pair x u)) v
  refine ⟨binary g a b,?_⟩
  intro x
  rw [losAll (allTests c) p ((loc x).both (loc a) ZFSet.pair) (repPair x a)]
  change (∀ᶠ r in F, rep x r ∈ rep (binary g a b) r) ↔
    (∀ᶠ r in F, rep x r ∈ rep b r) ∧ _
  rw [← eventually_and]
  apply eventually_congr
  filter_upwards [repBinary g a b] with r hr
  rw [hr]
  exact ZFSet.mem_sep

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

theorem liftClosed (c : Fm ↪ ℕ) (k : M) (h : liftWorld.level k) :
    Shut liftWorld (part liftWorld k) := by
  change ∀ᶠ r in F, universeZ.level (rep k r) at h
  have closed := h.mono fun r hk => (pureBasis c).closed (rep k r) hk
  refine ⟨?_,?_,?_⟩
  · change ∀ᶠ r in F, rep (diag ∅) r ∈ rep k r
    filter_upwards [closed,repDiag ∅] with r co eq
    rw [eq]
    exact co.1
  · intro x hx
    change ∀ᶠ r in F, rep x r ∈ rep k r at hx
    constructor
    · change ∀ᶠ r in F, rep (unary universeZ.left x) r ∈ rep k r
      filter_upwards [closed,hx,repUnary universeZ.left x] with r co hr he
      rw [he]
      exact (co.2.1 _ hr).1
    · change ∀ᶠ r in F, rep (unary universeZ.right x) r ∈ rep k r
      filter_upwards [closed,hx,repUnary universeZ.right x] with r co hr he
      rw [he]
      exact (co.2.1 _ hr).2
  · intro x y hx hy
    change ∀ᶠ r in F, rep x r ∈ rep k r at hx
    change ∀ᶠ r in F, rep y r ∈ rep k r at hy
    change ∀ᶠ r in F, rep (liftWorld.pair x y) r ∈ rep k r
    filter_upwards [closed,hx,hy,repPair x y] with r co hr hs he
    rw [he]
    exact co.2.2 _ _ hr hs

theorem basisM (c : Fm ↪ ℕ) : Basis liftWorld (liftTests c) c where
  fst x y := by
    rw [sameRep]
    refine (repUnary universeZ.left _).trans ?_
    filter_upwards [repPair x y] with r h
    simp only [h]
    exact (pureBasis c).fst _ _
  snd x y := by
    rw [sameRep]
    refine (repUnary universeZ.right _).trans ?_
    filter_upwards [repPair x y] with r h
    simp only [h]
    exact (pureBasis c).snd _ _
  tag := by
    change diag ∅ ≠ binary ZFSet.pair (diag ∅) (diag ∅)
    rw [binaryDiag]
    exact fun h => (pureBasis c).tag (injDiag h)
  irr x hx := by
    obtain ⟨r,e⟩ := (show ∀ᶠ r in F, rep x r ∈ rep x r from hx).exists
    exact (pureBasis c).irr _ e
  numerals i := by
    change ∀ᶠ r in F, universeZ.nat (rep (diag (universeZ.num i)) r)
    filter_upwards [repDiag (universeZ.num i)] with r h
    rw [h]
    exact (pureBasis c).numerals i
  small a fa b h := by
    change ∀ᶠ r in F, universeZ.fin (rep a r) at fa
    exact (fa.and (liftSubset h)).mono fun _ hr =>
      (pureBasis c).small _ hr.1 _ hr.2
  sep := liftSeparate c
  closed := liftClosed c
  trans k hk x y hy hx := by
    change ∀ᶠ r in F, universeZ.level (rep k r) at hk
    change ∀ᶠ r in F, rep y r ∈ rep k r at hy
    change ∀ᶠ r in F, rep x r ∈ rep y r at hx
    exact (hk.and (hy.and hx)).mono fun _ e =>
      (pureBasis c).trans _ e.1 _ _ e.2.1 e.2.2
  subs k hk x y hy h := by
    change ∀ᶠ r in F, universeZ.level (rep k r) at hk
    change ∀ᶠ r in F, rep y r ∈ rep k r at hy
    exact (hk.and (hy.and (liftSubset h))).mono fun _ e =>
      (pureBasis c).subs _ e.1 _ _ e.2.1 e.2.2
  finite k hk b fb h := by
    change ∀ᶠ r in F, universeZ.level (rep k r) at hk
    change ∀ᶠ r in F, universeZ.fin (rep b r) at fb
    exact (hk.and (fb.and (liftSubset h))).mono fun _ e =>
      (pureBasis c).finite _ e.1 _ e.2.1 e.2.2
  actual := liftActual c
  agree := liftAgree c
  levy n x := by
    let q := fun (x k : Z) => universeZ.level k ∧ x ∈ k ∧ (original c).reflects n k
    obtain ⟨k,hk⟩ := (evEx ((loc x).map q)).mp
      (Eventually.of_forall fun r => (pureBasis c).levy n (rep x r))
    exact ⟨k,hk.mono (fun _ h => h.1),hk.mono (fun _ h => h.2.1),hk.mono fun _ h => h.2.2⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

theorem simultaneous {q : Rows → Z → Z → Prop} (l : Local q)
    (possible : ∀ b : Index, ∃ a, ∀ x ∈ b, ∀ᶠ r in F, q r (rep a r) x) :
    ∃ a, ∀ x, ∀ᶠ r in F, q r (rep a r) x := by
  obtain ⟨n,used⟩ := l
  let p (r : Rows) (b : Index) := ∃ y, ∀ x ∈ b, q r y x
  have hp : Uses n p := by
    intro r s e
    unfold p
    rw [used _ _ e]
  have each (b : Index) : ∀ᶠ r in F, p r b := by
    obtain ⟨a,ha⟩ := possible b
    have ht : ∀ᶠ r in F, ∀ x ∈ (b : Set Z), q r (rep a r) x :=
      b.finite_toSet.eventually_all.mpr ha
    exact ht.mono fun r e => ⟨rep a r,e⟩
  have lc : Local (fun r : Rows => r n) := ⟨n+1,fun _ _ e => e n (Nat.lt_succ_self _)⟩
  have hq : Local q := ⟨n,used⟩
  obtain ⟨a,ha⟩ := (evEx (hq.both lc (fun test b y => ∀ x ∈ b, test y x))).mp (fresh hp each)
  exact ⟨a,fun x => (ha.and (now x n)).mono fun _ h => h.1 x h.2⟩

theorem standardList (b : Index) :
    ∃ d : M, Standard d ∧ liftWorld.fin d ∧ ∀ x ∈ b, liftWorld.mem (diag x) d := by
  let t := ZFSet.range (fun x : b => x.val)
  have eq : {x : Z | x ∈ t} = (b : Set Z) := by
    ext x
    change x ∈ t ↔ x ∈ b
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨y,e⟩ => e ▸ y.property,fun e => ⟨⟨x,e⟩,rfl⟩⟩
  have h : universeZ.fin t := by
    change {x : Z | x ∈ t}.Finite
    rw [eq]
    exact b.finite_toSet
  refine ⟨diag t,⟨t,rfl⟩,?_,?_⟩
  · change ∀ᶠ r in F, universeZ.fin (rep (diag t) r)
    filter_upwards [repDiag t] with r hr
    rwa [hr]
  · intro x hx
    apply (memDiag _ _).mpr
    change x ∈ {x : Z | x ∈ t}
    rwa [eq]

theorem standardElements (d : M) (hd : Standard d) (fd : liftWorld.fin d)
    (x : M) (hx : liftWorld.mem x d) : Standard x := by
  obtain ⟨t,rfl⟩ := hd
  change ∀ᶠ r in F, universeZ.fin (rep (diag t) r) at fd
  change ∀ᶠ r in F, rep x r ∈ rep (diag t) r at hx
  obtain ⟨r,fr,hr⟩ := (fd.and (repDiag t)).exists
  rw [hr] at fr
  have ev : ∀ᶠ r in F, ∃ y ∈ {z : Z | z ∈ t}, y = rep x r := by
    filter_upwards [hx,repDiag t] with i hi ei
    rw [ei] at hi
    exact ⟨_,hi,rfl⟩
  obtain ⟨y,_,hy⟩ := (Ultrafilter.eventually_exists_mem_iff
    (show {z : Z | z ∈ t}.Finite from fr)).mp ev
  exact ⟨y,(sameRep _ _).mpr ((repDiag _).trans hy)⟩

theorem fullI (c : Fm ↪ ℕ) : I liftWorld (liftTests c) Standard := by
  intro p a possible
  let test (a y x : Z) := val universeZ (original c) allU no p (ZFSet.pair y (ZFSet.pair x a))
  have eq (y : M) (x : Z) :
      val liftWorld (liftTests c) allU no p (liftWorld.pair y (liftWorld.pair (diag x) a)) ↔
        ∀ᶠ r in F, test (rep a r) (rep y r) x := by
    refine losAll (allTests c) p ((loc a).both (loc y)
      (fun u v => ZFSet.pair v (ZFSet.pair x u))) ?_
    refine (repPair _ _).trans ?_
    filter_upwards [repPair (diag x) a,repDiag x] with r hr he
    simp only [hr,he]
  have steps (b : Index) : ∃ y, ∀ x ∈ b, ∀ᶠ r in F, test (rep a r) (rep y r) x := by
    obtain ⟨d,hd,fd,inc⟩ := standardList b
    obtain ⟨y,hy⟩ := possible _ hd fd
    exact ⟨y,fun x hx => (eq y x).mp (hy _ (inc x hx))⟩
  obtain ⟨y,hy⟩ := simultaneous ((loc a).map test) steps
  exact ⟨y,fun _ ⟨x,e⟩ => e ▸ (eq y x).mpr (hy x)⟩

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter

theorem fullT (c : Fm ↪ ℕ) : T liftWorld (liftTests c) Standard := by
  intro p a sa h
  obtain ⟨x,rfl⟩ := sa
  have ex := (elementary c p.ex x).mp ((vEx _ _).mpr h)
  obtain ⟨y,hy⟩ := (vEx _ _).mp ex
  refine ⟨diag y,⟨y,rfl⟩,?_⟩
  have e := (elementary c p (ZFSet.pair y x)).mpr hy
  rw [← show liftWorld.pair (diag y) (diag x) = diag (ZFSet.pair y x) from binaryDiag _ _ _] at e
  exact e

theorem fullS (c : Fm ↪ ℕ) : Std liftWorld (liftTests c) Standard := by
  intro p a b sb
  obtain ⟨x,rfl⟩ := sb
  let t := ZFSet.sep (fun z => readFm liftWorld (liftTests c) Standard p
    (liftWorld.pair (diag z) a)) x
  refine ⟨diag t,⟨t,rfl⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  rw [memDiag,memDiag]
  exact ZFSet.mem_sep

theorem startM (c : Fm ↪ ℕ) : Start liftWorld (liftTests c) Standard c where
  basis := basisM c
  transfer := fullT c
  ideal := fullI c
  standardize := fullS c
  closed := by
    refine ⟨⟨∅,rfl⟩,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,(unaryDiag universeZ.left x).symm⟩,⟨_,(unaryDiag universeZ.right x).symm⟩⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨_,(binaryDiag ZFSet.pair x y).symm⟩
  nums n := ⟨_,rfl⟩
  finite := standardElements

theorem elementaryZ (c : Fm ↪ ℕ) : ExtendsZ liftWorld (liftTests c) Standard c :=
  ⟨diag,injDiag,fun _ => Iff.rfl,rfl,fun x y => (binaryDiag ZFSet.pair x y).symm,
   fun _ => rfl,elementary c⟩

theorem onDiag {P : Z → Prop} (x : Z) : (∀ᶠ r in F, P (rep (diag x) r)) ↔ P x := by
  have eq : ∀ᶠ r in F, P (rep (diag x) r) ↔ P x := by
    filter_upwards [repDiag x] with r hr
    rw [hr]
  exact (eventually_congr eq).trans eventually_const

theorem selected (c : Fm ↪ ℕ) : ∃ k, Candidate liftWorld (liftTests c) Standard k := by
  obtain ⟨b,hb,_,he⟩ := richLevel ∅
  let k : Z := ZFSet.vonNeumann b
  have lev : liftWorld.level (diag k) := (onDiag (P := universeZ.level) k).mpr (show universeZ.level k from ⟨b,hb,rfl⟩)
  refine ⟨diag k,⟨k,rfl⟩,lev,?_⟩
  rintro _ ⟨i,rfl⟩ ni _
  have nat : universeZ.nat i := (onDiag (P := universeZ.nat) i).mp ni
  obtain ⟨m,rfl⟩ := nat
  have hr : (liftTests c).reflects m (diag k) :=
    (onDiag (P := (original c).reflects m) k).mpr (fun p _ => he p)
  exact reflectedAt (startM c) m (diag k) hr

end OMA.S_mo_482829

namespace OMA.S_mo_482829

open Filter
open ZFSet Order

theorem candidateZ {c : Fm ↪ ℕ} {k : M}
    (h : Candidate liftWorld (liftTests c) Standard k) :
    ∃ b : O, diag (V_ b) = k := by
  obtain ⟨⟨z,rfl⟩,lev,_⟩ := h
  obtain ⟨b,_,rfl⟩ := (onDiag (P := universeZ.level) z).mp lev
  exact ⟨b,rfl⟩

theorem firstM (c : Fm ↪ ℕ) : ∃ k, First liftWorld (liftTests c) Standard k := by
  let A : Set O := {b | Candidate liftWorld (liftTests c) Standard (diag (V_ b))}
  have ha : A.Nonempty := by
    obtain ⟨k,hk⟩ := selected c
    obtain ⟨b,rfl⟩ := candidateZ hk
    exact ⟨b,hk⟩
  obtain ⟨b,hb,least⟩ := wellFounded_lt.has_min A ha
  refine ⟨diag (V_ b),hb,?_⟩
  intro d hd
  obtain ⟨a,rfl⟩ := candidateZ hd
  have ba : b ≤ a := le_of_not_gt (least a hd)
  apply trSub (startM c) ⟨_,rfl⟩ ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩ hx
  exact (memDiag _ _).mpr (vonNeumann_subset_of_le ba ((memDiag _ _).mp hx))

theorem omitted (c : Fm ↪ ℕ) :
    ∃ x, Standard x ∧ ¬readFm liftWorld (liftTests c) Standard cutFm x := by
  obtain ⟨k,hk⟩ := firstM c
  refine ⟨k,hk.1.1,?_⟩
  rw [cutSpec (basisM c)]
  exact fun h => (basisM c).irr _ (h.2 _ hk)

end OMA.S_mo_482829

open OMA.S_mo_482829

theorem OMA.solution : type_of% @OMA.S_mo_482829.main := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Fm
  refine ⟨⟨⟨f,hf⟩⟩,?_⟩
  intro c
  refine ⟨⟨cutFm,cutWorks c,?_,M,liftWorld,liftTests c,Standard,startM c,elementaryZ c,omitted c⟩,?_,?_⟩
  · obtain ⟨x,sx,nx⟩ := omitted c
    exact fun h => nx (h _ _ _ _ (startM c) x sx)
  · rintro ⟨p,hp,bad⟩
    exact bad (downward p hp)
  · rintro ⟨p,hp,_,bad⟩
    exact bad (downward p hp)
