import OMAStatements.S_mo_396150
import Mathlib.Data.Set.Finite.Range

namespace OMA.S_mo_396150

variable {M : Type} {R : M → M → Prop} {n : ℕ} {F : System R n} {X Y : Set M} {x : M}

theorem contains (F : System R n) (X : Set M) : X ⊆ hull F X :=
  fun _ hx _ sub _ => sub hx

theorem least (sub : X ⊆ Y) (cl : Closed F Y) : hull F X ⊆ Y :=
  fun _ h => h _ sub cl

theorem closedHull (F : System R n) (X : Set M) : Closed F (hull F X) := by
  intro i k v z sub hz T hs cl
  exact cl _ _ _ _ (sub.trans (least hs cl)) hz

theorem hullMono (F : System R n) (h : X ⊆ Y) : hull F X ⊆ hull F Y :=
  least (h.trans (contains F _)) (closedHull F _)

theorem Runs.closed {t} (h : Runs F X t x) (hs : X ⊆ Y) (cl : Closed F Y) : x ∈ Y := by
  induction t generalizing x with
  | input a =>
    obtain ⟨ha,rfl⟩ := h
    exact hs ha
  | app i k t ih =>
    obtain ⟨v,hv,fx⟩ := h
    apply cl _ _ _ _ _ fx
    rintro _ ⟨j,rfl⟩
    exact ih j (hv j)

theorem finiteTerms (F : System R n) (X : Set M) (x : M) :
    x ∈ hull F X ↔ ∃ t, Runs F X t x := by
  constructor
  · intro hx
    apply hx {z | ∃ t, Runs F X t z} (fun z hz => ⟨.input z,hz,rfl⟩)
    intro i k v z sub hz
    have ex (j : Fin k) : ∃ t, Runs F X t (v j) := sub (Set.mem_range_self j)
    choose t ht using ex
    exact ⟨.app i k t,v,ht,hz⟩
  · rintro ⟨t,ht⟩
    exact ht.closed (contains F X) (closedHull F X)

theorem UniqueDef.mono (h : UniqueDef R n X x) (sub : X ⊆ Y) : UniqueDef R n Y x := by
  obtain ⟨p,hp,hv,he⟩ := h
  exact ⟨p,hp,hv.trans sub,he⟩

theorem UniqueDef.inside (h : UniqueDef R n X x) (cl : Closed F X) : x ∈ X := by
  obtain ⟨p,hp,hv,he⟩ := h
  obtain ⟨i,k,v,z,sub,hz,ok⟩ := F.witness X p hp hv ⟨x,(he _).mpr rfl⟩
  exact (he _).mp ok ▸ cl i k v z sub hz

theorem UniqueDef.generated (h : UniqueDef R n X x) (F : System R n) : x ∈ hull F X :=
  (h.mono (contains F X)).inside (closedHull F X)

theorem parameter (R : M → M → Prop) (n : ℕ) (hx : x ∈ X) : UniqueDef R n X x := by
  exact ⟨.eq (.var 0) (.obj x),.base (.eq _ _),by simp [Formula.params,Atom.params,hx],
    fun _ => Iff.rfl⟩

end OMA.S_mo_396150

namespace OMA.S_mo_396150
variable {M : Type} {R : M → M → Prop} {n : ℕ} {p : Formula M}

/-- A simultaneous change of variables and parameters. The lift fixes
the innermost bound variable and shifts the substituted arguments. -/
def shift : Atom M → Atom M
  | .var i => .var (i+1)
  | .obj a => .obj a

def under (f : Atom M → Atom M) : Atom M → Atom M
  | .var 0 => .var 0
  | .var (i+1) => shift (f (.var i))
  | .obj a => shift (f (.obj a))

def changeAtoms (f : Atom M → Atom M) : Formula M → Formula M
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .neg p => .neg (changeAtoms f p)
  | .both p q => .both (changeAtoms f p) (changeAtoms f q)
  | .inside a p => .inside (f a) (changeAtoms (under f) p)
  | .some p => .some (changeAtoms (under f) p)

theorem Bounded.change (h : Bounded p) (f : Atom M → Atom M) :
    Bounded (changeAtoms f p) := by
  induction h generalizing f with
  | eq => exact Bounded.eq _ _
  | mem => exact Bounded.mem _ _
  | neg _ ih => exact .neg (ih _)
  | both _ _ ih jh => exact .both (ih _) (jh _)
  | inside _ _ ih => exact .inside _ (ih _)

theorem Sig.change (h : Sig n p) (f : Atom M → Atom M) : Sig n (changeAtoms f p) := by
  induction h generalizing f with
  | base h => exact .base (h.change _)
  | lift _ ih => exact .lift (ih _)
  | dual _ ih => exact .dual (ih _)
  | both _ _ ih jh => exact .both (ih _) (jh _)
  | either _ _ ih jh => exact .either (ih _) (jh _)
  | inside _ _ ih => exact .inside _ (ih _)
  | every _ _ ih => exact .every _ (ih _)
  | some _ ih => exact .some (ih _)

theorem shiftRead (a : Atom M) (x : M) (e : ℕ → M) :
    (shift a).read (push x e) = a.read e := by cases a <;> rfl

def Corresponds (f : Atom M → Atom M) (d e : ℕ → M) :=
  ∀ a, (f a).read d = a.read e

theorem Corresponds.underBinder {f : Atom M → Atom M} {d e} (h : Corresponds f d e) (x : M) :
    Corresponds (under f) (push x d) (push x e) := by
  rintro (⟨_ | i⟩ | a)
  · rfl
  · exact (shiftRead _ x d).trans (h (.var i))
  · exact (shiftRead _ x d).trans (h (.obj a))

theorem changeTruth (R : M → M → Prop) (p : Formula M)
    {f : Atom M → Atom M} {d e} (h : Corresponds f d e) :
    Holds R (changeAtoms f p) d ↔ Holds R p e := by
  induction p generalizing f d e with
  | eq => simp only [changeAtoms,Holds,h _]
  | mem => simp only [changeAtoms,Holds,h _]
  | neg _ ih => exact not_congr (ih h)
  | both _ _ ih jh => exact and_congr (ih h) (jh h)
  | inside a p ih =>
    rw [changeAtoms,Holds,Holds,h a]
    exact exists_congr fun x => and_congr Iff.rfl (ih (h.underBinder x))
  | some p ih => exact exists_congr fun x => ih (h.underBinder x)

theorem shiftParams (a : Atom M) : (shift a).params = a.params := by cases a <;> rfl

def Replaces (f : Atom M → Atom M) (X Y : Set M) :=
  ∀ a, a.params ⊆ X → (f a).params ⊆ Y

theorem Replaces.underBinder {f : Atom M → Atom M} {X Y} (h : Replaces f X Y) :
    Replaces (under f) X Y := by
  rintro (⟨_ | i⟩ | a) sub
  · exact Set.empty_subset _
  · rw [under,shiftParams]
    exact h (.var i) sub
  · rw [under,shiftParams]
    exact h (.obj a) sub

theorem changeParams {X Y : Set M} {f : Atom M → Atom M} (h : Replaces f X Y)
    (hp : p.params ⊆ X) : (changeAtoms f p).params ⊆ Y := by
  induction p generalizing f with
  | eq a b | mem a b =>
    obtain ⟨l,r⟩ := Set.union_subset_iff.mp hp
    exact Set.union_subset (h a l) (h b r)
  | neg _ ih => exact ih h hp
  | both _ _ ih jh =>
    obtain ⟨l,r⟩ := Set.union_subset_iff.mp hp
    exact Set.union_subset (ih h l) (jh h r)
  | inside a p ih =>
    obtain ⟨l,r⟩ := Set.union_subset_iff.mp hp
    exact Set.union_subset (h a l) (ih h.underBinder r)
  | some _ ih => exact ih h.underBinder hp

end OMA.S_mo_396150

namespace OMA.S_mo_396150

variable {M : Type} {R : M → M → Prop} {n : ℕ} {X Y : Set M} {x y : M}

def pin : Atom M → Atom M
  | .var _ => .var 0
  | .obj a => .obj a

theorem pinParams (X : Set M) : Replaces pin X X := by
  rintro (i | a) h <;> exact h

theorem pinTest (R : M → M → Prop) (p : Formula M) (x : M) (e : ℕ → M) :
    Holds R (changeAtoms pin p) (push x e) ↔ Test R p x := by
  apply changeTruth
  rintro (i | a) <;> rfl

open Classical in
noncomputable def abstractOne (a : M) : Atom M → Atom M
  | .var _ => .var 1
  | .obj b => if b = a then .var 0 else .obj b

theorem abstractParams (X : Set M) (a : M) : Replaces (abstractOne a) (insert a X) X := by
  rintro (i | b) h
  · exact Set.empty_subset _
  · rw [abstractOne]
    split
    · exact Set.empty_subset _
    · rename_i ne
      exact Set.singleton_subset_iff.mpr ((Set.mem_insert_iff.mp (h rfl)).resolve_left ne)

theorem abstractTest (R : M → M → Prop) (p : Formula M) (a z : M) :
    Holds R (changeAtoms (abstractOne a) p) (push a (fun _ => z)) ↔ Test R p z := by
  apply changeTruth
  rintro (i | b)
  · rfl
  · by_cases h : b = a
    · subst b
      simp [abstractOne,Atom.read,push]
    · simp [abstractOne,h,Atom.read]

/-- If the new parameter is uniquely definable, bind it existentially
and conjoin its definition. The complexity stays at the same positive level. -/
theorem eliminate (hn : 0 < n) (hx : UniqueDef R n X x) (hy : UniqueDef R n (insert x X) y) :
    UniqueDef R n X y := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    obtain ⟨p,hp,pp,ep⟩ := hx
    obtain ⟨q,hq,pq,eq⟩ := hy
    refine ⟨.some (.both (changeAtoms pin p) (changeAtoms (abstractOne x) q)),
      .some (.both (hp.change _) (hq.change _)),Set.union_subset
        (changeParams (pinParams X) pp) (changeParams (abstractParams X x) pq),?_⟩
    intro z
    unfold Test
    simp only [Holds,pinTest,ep]
    simp only [exists_eq_left,abstractTest,eq]

theorem eliminateMany (hn : 0 < n) (hy : Y.Finite) (hd : ∀ y ∈ Y, UniqueDef R n X y)
    (h : UniqueDef R n (X ∪ Y) x) : UniqueDef R n X x := by
  induction Y,hy using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert a s _ _ ih =>
    rw [Set.union_insert] at h
    apply ih (fun y hy => hd y (Set.mem_insert_of_mem _ hy))
    exact eliminate hn ((hd a (Set.mem_insert _ _)).mono Set.subset_union_left) h

theorem definableHull {F : System R n} (hn : 0 < n) {P} (hd : Definable F P)
    (sub : P ⊆ X) (x : M) : x ∈ hull F X ↔ UniqueDef R n X x := by
  refine ⟨?_,fun h => h.generated F⟩
  intro h
  apply h {y | UniqueDef R n X y} (fun _ hx => parameter R n hx)
  intro i k v z hv hz
  apply eliminateMany hn (Set.finite_range v) (fun _ hy => hv hy)
  exact (hd i k v z hz).mono (Set.union_subset_union_left _ sub)

end OMA.S_mo_396150

namespace OMA.S_mo_396150
variable {M J : Type} [LinearOrder J] {R : M → M → Prop} {X : Set M} {n : ℕ}
variable {F : System R n} {p : Formula M} {a x : M}

/-- Test whether an input y is exactly the subset of a cut out by p.
Only y and a are used as quantifier bounds in addition to those of p. -/
def carve (a : M) (p : Formula M) : Formula M :=
  .both
    (.neg (.inside (.var 0) (.neg (.both (.mem (.var 0) (.obj a)) (changeAtoms pin p)))))
    (.neg (.inside (.obj a) (.both (changeAtoms pin p) (.neg (.mem (.var 0) (.var 1))))))

theorem Bounded.carveTest (h : Bounded p) (a : M) : Bounded (carve a p) :=
  .both (.neg (.inside _ (.neg (.both (.mem _ _) (h.change _)))))
    (.neg (.inside _ (.both (h.change _) (.neg (.mem _ _)))))

theorem carveParams (ha : a ∈ X) (hp : p.params ⊆ X) : (carve a p).params ⊆ X := by
  have h := changeParams (pinParams X) hp
  simpa [carve,Formula.params,Atom.params] using Set.insert_subset ha h

theorem carveTruth (R : M → M → Prop) (a : M) (p : Formula M) (y : M) :
    Test R (carve a p) y ↔ ∀ z, R z y ↔ R z a ∧ Test R p z := by
  change Holds R (carve a p) (fun _ => y) ↔ _
  simp only [carve,Holds,Atom.read,push,pinTest]
  constructor
  · rintro ⟨l,r⟩ z
    constructor
    · intro hy
      by_contra no
      exact l ⟨z,hy,no⟩
    · rintro ⟨ha,hp⟩
      by_contra no
      exact r ⟨z,ha,hp,no⟩
  · intro h
    constructor
    · rintro ⟨z,hy,hz⟩
      exact hz ((h z).mp hy)
    · rintro ⟨z,ha,hp,hz⟩
      exact hz ((h z).mpr ⟨ha,hp⟩)

theorem newSubset (L : Layers R J) (cl : Closed F X) (hx : lower L (L.rank x) ⊆ X)
    (hl : L.level (L.rank x) ∈ X) : x ∈ X := by
  obtain ⟨p,hp,sub,h⟩ := L.birth x
  apply UniqueDef.inside _ cl
  refine ⟨carve _ p,.base (hp.carveTest _),carveParams hl
    (sub.trans (Set.insert_subset hl hx)),?_⟩
  intro y
  rw [carveTruth]
  exact ⟨fun hy => L.ext y x fun z => (hy z).trans (h z).symm,fun e => e.symm ▸ h⟩

theorem monoLower (L : Layers R J) {i j : J} (h : i ≤ j) : lower L i ⊆ lower L j :=
  fun _ hx => lt_of_lt_of_le hx h

theorem earlierLevel (L : Layers R J) {i j : J} (lt : i < j) : L.level i ∈ lower L j := by
  change L.rank (L.level i) < j
  rw [L.own]
  exact lt

/-- At the first stage with a missing set, the level itself must
be missing. Otherwise the bounded test recovers every new subset. -/
theorem findLevel [WellFoundedLT J] (L : Layers R J) (cl : Closed F X)
    (miss : x ∉ X) :
    ∃ i ≤ L.rank x, lower L i ⊆ X ∧ L.level i ∉ X := by
  suffices ∀ j : J, ∀ y, L.rank y = j → y ∉ X →
      ∃ i ≤ j, lower L i ⊆ X ∧ L.level i ∉ X from this _ _ rfl miss
  intro j
  induction j using (wellFounded_lt (α := J)).induction with
  | h j ih =>
    rintro y rfl hy
    by_cases h : lower L (L.rank y) ⊆ X
    · exact ⟨_,le_rfl,h,fun hl => hy (newSubset L cl h hl)⟩
    obtain ⟨z,hz,hn⟩ := Set.not_subset.mp h
    obtain ⟨i,hi,sub,missing⟩ := ih _ hz z rfl hn
    exact ⟨i,hi.trans (le_of_lt hz),sub,missing⟩

end OMA.S_mo_396150

namespace OMA.S_mo_396150
variable {M J : Type} [LinearOrder J] [WellFoundedLT J] {R : M → M → Prop} {n : ℕ}

theorem characterize (F : System R n) (L : Layers R J) (E : J → Prop)
    (test : ∀ i, E i ↔ L.level i ∉ hull F (lower L i)) : Criterion L F E := by
  have locate {a x} (miss : x ∉ hull F (lower L a)) : ∃ i, a ≤ i ∧ i ≤ L.rank x ∧ E i := by
    obtain ⟨i,hi,sub,no⟩ := findLevel L (closedHull F _) miss
    refine ⟨i,le_of_not_gt (fun h => no (contains _ _ (earlierLevel L h))),hi,?_⟩
    exact (test _).mpr fun has => no (least sub (closedHull F _) has)
  have absent {a i} (le : a ≤ i) (e : E i) : L.level i ∉ hull F (lower L a) :=
    fun has => (test i).mp e (hullMono F (monoLower L le) has)
  constructor
  · intro a
    rw [Set.ne_univ_iff_exists_notMem]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,le,_,he⟩ := locate hx
      exact ⟨i,le,he⟩
    · rintro ⟨i,le,he⟩
      exact ⟨_,absent le he⟩
  · intro a b ab
    constructor
    · intro ne
      have miss : ¬ lower L b ⊆ hull F (lower L a) :=
        fun h => ne (Set.Subset.antisymm (hullMono _ (monoLower L ab))
          (least h (closedHull F _)))
      obtain ⟨x,hx,hn⟩ := Set.not_subset.mp miss
      obtain ⟨i,le,hi,he⟩ := locate hn
      exact ⟨i,le,lt_of_le_of_lt hi hx,he⟩
    · rintro ⟨i,le,lt,he⟩ eq
      apply absent le he
      rw [eq]
      exact contains _ _ (earlierLevel L lt)

end OMA.S_mo_396150

open OMA.S_mo_396150

theorem OMA.solution : type_of% @OMA.S_mo_396150.main := by
  intro M R n F
  refine ⟨finiteTerms F,fun hn _ hd _ sub => definableHull hn hd sub,?_⟩
  intro J _ _ L
  constructor
  · exact characterize F L _ fun _ => not_congr (finiteTerms _ _ _).symm
  · intro hn hd
    exact characterize F L _ fun _ =>
      not_congr (definableHull hn hd (Set.empty_subset _) _).symm
