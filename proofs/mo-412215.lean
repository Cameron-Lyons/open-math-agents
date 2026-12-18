import OMAStatements.S_mo_412215
import Mathlib.Data.Set.Finite.Range

/-!
Under Bernays reflection a failure of comprehension would reflect,
contradicting Separation. This gives the graph classes needed in
pairWorks, where each graph atom is coded by one membership test.
The reverse translation bitWorks only needs characteristic functions.
Both directions use the same structural induction, preserves.

The last two lemmas rule out using an arbitrary bound class as the
argument of a function returning its set representative when possible.
-/

namespace OMA.S_mo_412215

variable {U : Type*} {W : World U} {n : ℕ} {D : Set U}
variable {B : Fin n → Set U} {f : Fin n → U → U} {e : ℕ → U}

def Fm.imp (p q : Fm n) := (p.both q.neg).neg
def Fm.bi (p q : Fm n) := (p.imp q).both (q.imp p)
def Fm.un (p : Fm n) := p.neg.exS.neg

variable {R : Fin n → U → U → Prop} {u : ℕ → Set U}

theorem valImp (p q : Fm n) :
    val W D R (p.imp q) e u ↔ (val W D R p e u → val W D R q e u) := by
  simp [Fm.imp,val]

theorem valBi (p q : Fm n) :
    val W D R (p.bi q) e u ↔ (val W D R p e u ↔ val W D R q e u) := by
  simp only [Fm.bi,val,valImp,iff_def]

theorem valUn (p : Fm n) :
    val W D R p.un e u ↔ ∀ x ∈ D, val W D R p (push x e) u := by
  simp [Fm.un,val]

theorem niceTop (W : World U) : Nice W Set.univ :=
  ⟨fun _ _ => Set.subset_univ _,trivial,trivial,fun _ _ _ _ => trivial⟩

theorem pushIn (h : ∀ i, e i ∈ D) {x : U} (hx : x ∈ D) : ∀ i, push x e i ∈ D := by
  rintro (_|i)
  · exact hx
  · exact h i

/-- The sentence that nobody represents the required extension. -/
def failure (p : Fm n) :=
  (Fm.exC (Fm.un (Fm.bi (.member 0 0) (.emptyCtx p)))).neg

theorem noClass (p : Fm n) :
    val W D (Traced B D) (failure p) e blank ↔ LocalTruth W D B e p ∉ W.C := by
  unfold failure
  rw [val,val]
  apply not_congr
  constructor
  · rintro ⟨A,hA,sub,ok⟩
    have eq : A = LocalTruth W D B e p := by
      ext x
      have t (y) (hy : y ∈ D) := (valBi _ _).mp ((valUn _).mp ok y hy)
      constructor
      · intro hx
        exact ⟨sub hx,(t x (sub hx)).mp hx⟩
      · rintro ⟨hx,v⟩
        exact (t x hx).mpr v
    rwa [← eq]
  · intro h
    refine ⟨_,h,fun _ hx => hx.1,(valUn _).mpr ?_⟩
    intro x hx
    rw [valBi]
    exact ⟨fun v => v.2,fun v => ⟨hx,v⟩⟩

theorem comprehension (sep : Sep W) (hb : Bernays W) : Comprehension W := by
  intro n B valid e fe p
  by_contra bad
  have fail := (noClass p).mpr bad
  obtain ⟨d,_,_,h⟩ := hb n B valid e fe {failure p} (Set.finite_singleton _)
    (by rintro t ht;rw [Set.mem_singleton_iff.mp ht];exact fail)
  obtain ⟨a,eq⟩ := sep n B valid e fe p d
  apply (noClass p).mp (h _ (Set.mem_singleton _))
  rw [← eq]
  exact W.sets a

theorem graphClass (h : Comprehension W) {g : U → U} (hg : Defined W g) :
    Graph W g ∈ W.C := by
  obtain ⟨n,B,hB,e,fe,p,eq⟩ := hg
  rw [eq]
  exact h n B hB e fe p

theorem graphPair (W : World U) (g : U → U) (x y : U) :
    W.pair x y ∈ Graph W g ↔ g x = y := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨rfl,h⟩ := W.inj _ _ _ _ hz
    exact h
  · rintro rfl
    exact ⟨x,rfl⟩

end OMA.S_mo_412215

namespace OMA.S_mo_412215

variable {U : Type*} {W : World U} {n : ℕ} {D : Set U}
variable {B : Fin n → Set U} {f : Fin n → U → U} {e : ℕ → U}

abbrev Change (n : ℕ) := Fin n → ℕ → ℕ → Fm n

def replace (t : Change n) : Fm n → Fm n
  | .mark k i j => t k i j
  | .neg p => .neg (replace t p)
  | .both p q => .both (replace t p) (replace t q)
  | .emptyCtx p => .emptyCtx (replace t p)
  | .exS p => .exS (replace t p)
  | .exC p => .exC (replace t p)
  | p => p

def Translation (W : World U) (D : Set U) (R T : Fin n → U → U → Prop) (t : Change n) :=
  ∀ (e : ℕ → U), (∀ i, e i ∈ D) → ∀ u k i j,
    val W D T (t k i j) e u ↔ R k (e i) (e j)

theorem preserves {R T : Fin n → U → U → Prop} {t : Change n}
    (h : Translation W D R T t) (p : Fm n) (he : ∀ i, e i ∈ D) (u : ℕ → Set U) :
    val W D T (replace t p) e u ↔ val W D R p e u := by
  induction p generalizing e u with
  | eq | zero | one | mem | member | pair => rfl
  | mark k i j => exact h e he u k i j
  | neg p ih => exact not_congr (ih he u)
  | both p q ip iq => exact and_congr (ip he u) (iq he u)
  | emptyCtx p ih => exact ih he blank
  | exS p ih =>
    rw [replace,val,val]
    exact exists_congr fun x => and_congr_right fun hx => ih (pushIn he hx) u
  | exC p ih =>
    rw [replace,val,val]
    exact exists_congr fun A => and_congr_right fun _ =>
      and_congr_right fun _ => ih he (push A u)

def usePair : Change n := fun k i j =>
  .exS (.both (.pair (i+1) (j+1) 0) (.mark k 0 0))

def codes (W : World U) (f : Fin n → U → U) : Fin n → Set U := fun i => Graph W (f i)

theorem pairWorks (h : Nice W D) (f : Fin n → U → U) :
    Translation W D (Frozen f) (Traced (codes W f) D) usePair := by
  intro u hu v k i j
  simp only [usePair,val,push,Traced,codes,Set.mem_inter_iff,Frozen]
  constructor
  · rintro ⟨_,_,rfl,hg,_⟩
    exact (graphPair _ _ _ _).mp hg
  · intro eq
    have hp := h.2.2.2 _ (hu i) _ (hu j)
    exact ⟨_,hp,rfl,(graphPair _ _ _ _).mpr eq,hp⟩

def total (i : Fin n) : Fm n := .un (.exS (.mark i 1 0))

theorem totalSpec (i : Fin n) :
    val W D (Frozen f) (total i) e blank ↔ ∀ x ∈ D, f i x ∈ D := by
  rw [total,valUn]
  simp only [val,Frozen,push]
  constructor
  · intro h x hx
    obtain ⟨y,hy,eq⟩ := h x hx
    exact eq.symm ▸ hy
  · exact fun h x hx => ⟨_,h x hx,rfl⟩

theorem guarded (sep : Sep W) (h : Bernays W) : Guarded W := by
  intro n f hf e fe L fl yes
  have hc (i) : codes W f i ∈ W.C := graphClass (comprehension sep h) (hf i)
  let L' := L ∪ Set.range (@total n)
  have fl' : L'.Finite := fl.union (Set.finite_range _)
  have valid : TrueOn W Set.univ (Traced (codes W f) Set.univ) e (replace usePair '' L') := by
    rintro _ ⟨p,hp,rfl⟩
    apply (preserves (pairWorks (niceTop W) f) p (fun _ => trivial) blank).mpr
    rcases hp with hp|⟨i,rfl⟩
    · exact yes _ hp
    · exact (totalSpec _).mpr fun _ _ => trivial
  obtain ⟨d,hd,he,tr⟩ := h n _ hc e fe _ (fl'.image _) valid
  have back (p) (hp : p ∈ L') :=
    (preserves (pairWorks hd f) p he blank).mp (tr _ ⟨p,hp,rfl⟩)
  exact ⟨d,hd,he,fun i => (totalSpec i).mp (back _ (.inr ⟨i,rfl⟩)),
    fun p hp => back p (.inl hp)⟩

end OMA.S_mo_412215

namespace OMA.S_mo_412215

variable {U : Type*} {W : World U} {n : ℕ} {D : Set U}
variable {B : Fin n → Set U} {f : Fin n → U → U} {e : ℕ → U}

noncomputable def indicator (W : World U) (A : Set U) (x : U) := by
  classical
  exact if x ∈ A then W.one else W.zero

theorem indicatorOne (W : World U) (A : Set U) (x : U) :
    indicator W A x = W.one ↔ x ∈ A := by
  by_cases hx : x ∈ A <;> simp [indicator,hx,W.tags]

theorem constFinite (x : U) : (Set.range (fun _ : ℕ => x)).Finite :=
  (Set.finite_singleton x).subset (by rintro _ ⟨_,rfl⟩;exact Set.mem_singleton _)

def graphFm : Fm 1 :=
  .exS (.exS (.both (.pair 1 0 2) (.both
    (.imp (.mark 0 1 1) (.one 0)) (.imp (.neg (.mark 0 1 1)) (.zero 0)))))

theorem indicatorDefined {A : Set U} (ha : A ∈ W.C) : Defined W (indicator W A) := by
  refine ⟨1,fun _ => A,fun _ => ha,_,constFinite W.zero,graphFm,?_⟩
  ext z
  simp only [LocalTruth,Set.mem_ofPred_eq,graphFm,valImp,val,push,Traced,Set.mem_inter_iff,
    Set.mem_univ,true_and,and_true]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x,indicator W A x,rfl,?_,?_⟩
    · intro hx
      exact (indicatorOne _ _ _).mpr hx
    · intro hx
      simp [indicator,hx]
  · rintro ⟨x,y,eq,l,r⟩
    have e : indicator W A x = y := by
      by_cases hx : x ∈ A
      · rw [(indicatorOne W A x).mpr hx,l hx]
      · simp [indicator,hx,r hx]
    exact ⟨x,by rwa [e]⟩

def readBit : Change n := fun k i _ => .exS (.both (.one 0) (.mark k (i+1) 0))

theorem bitWorks (h : Nice W D) (B : Fin n → Set U) :
    Translation W D (Traced B D) (Frozen (fun i => indicator W (B i))) readBit := by
  intro u hu v k i j
  simp only [readBit,val,push,Frozen,Traced,Set.mem_inter_iff]
  constructor
  · rintro ⟨_,_,rfl,e⟩
    exact ⟨(indicatorOne _ _ _).mp e,hu i⟩
  · rintro ⟨he,_⟩
    exact ⟨W.one,h.2.2.1,rfl,(indicatorOne _ _ _).mpr he⟩

theorem bernays (h : Guarded W) : Bernays W := by
  intro n B hb e fe L fl yes
  let f := fun i => indicator W (B i)
  have valid : TrueOn W Set.univ (Frozen f) e (replace readBit '' L) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (preserves (bitWorks (niceTop W) B) p (fun _ => trivial) blank).mpr (yes p hp)
  obtain ⟨d,hd,he,_,tr⟩ := h n f (fun i => indicatorDefined (hb i))
    e fe _ (fl.image _) valid
  exact ⟨d,hd,he,fun p hp => (preserves (bitWorks hd B) p he blank).mp (tr _ ⟨p,hp,rfl⟩)⟩

end OMA.S_mo_412215

namespace OMA.S_mo_412215

variable {U : Type*} {W : World U} {n : ℕ} {D : Set U}
variable {B : Fin n → Set U} {f : Fin n → U → U} {e : ℕ → U}

theorem smallClass (h : Sep W) {d : U} {A : Set U}
    (ha : A ∈ W.C) (sub : A ⊆ W.el d) : ∃ x, W.el x = A := by
  obtain ⟨x,hx⟩ := h 1 (fun _ => A) (fun _ => ha) _ (constFinite W.zero) (.mark 0 0 0) d
  refine ⟨x,?_⟩
  rw [hx]
  ext z
  exact ⟨fun hi => hi.2.1,fun hz => ⟨sub hz,hz,sub hz⟩⟩

theorem russell (h : Sep W) (d : U) :
    ¬∀ A ∈ W.C, A ⊆ W.el d → ∃ x ∈ W.el d, W.el x = A := by
  intro hi
  obtain ⟨r,hr⟩ := h 1 (fun _ => W.el d) (fun _ => W.sets d) _
    (constFinite W.zero) (.neg (.mem 0 0)) d
  have bic (x : U) : x ∈ W.el r ↔ x ∈ W.el d ∧ x ∉ W.el x := by rw [hr];rfl
  obtain ⟨x,hx,eq⟩ := hi _ (W.sets r) (fun _ t => ((bic _).mp t).1)
  have e : x = r := W.ext eq
  subst x
  have bad : r ∉ W.el r := fun t => ((bic r).mp t).2 t
  exact bad ((bic r).mpr ⟨hx,bad⟩)

theorem obstruction (h : Sep W) : ¬OpenArguments W := by
  classical
  intro ref
  let f := fun A : Set U => if e : ∃ x, W.el x = A then e.choose else W.zero
  have inv (x : U) : f (W.el x) = x := by
    have ex : ∃ y, W.el y = W.el x := ⟨x,rfl⟩
    simp only [f,dif_pos ex]
    exact W.ext ex.choose_spec
  have deflt (A) (ne : ¬∃ x, W.el x = A) : f A = W.zero := by simp [f,ne]
  have proper : ∃ A ∈ W.C, W.el (f A) ≠ A := by
    by_contra! all
    obtain ⟨d,hd⟩ := ref.1 (fun A ha => ⟨f A,all _ ha⟩)
    exact russell h d hd
  obtain ⟨d,A,ha,sub,ne⟩ := ref.2 f inv deflt proper
  obtain ⟨x,rfl⟩ := smallClass h ha sub
  exact ne (congrArg W.el (inv x))

end OMA.S_mo_412215

open OMA.S_mo_412215

theorem OMA.solution : type_of% @OMA.S_mo_412215.main := by
  intro U W sep
  exact ⟨⟨bernays,guarded sep⟩,fun h => comprehension sep (bernays h),obstruction sep⟩
