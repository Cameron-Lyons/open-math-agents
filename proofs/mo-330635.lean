import OMAStatements.S_mo_330635
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Filter.Finite

namespace OMA.S_mo_330635

open Set Filter

variable {I : Type*} [LinearOrder I]

abbrev Grid := ℕ ×ₗ ℕ
def cell (i j : ℕ) : Grid := toLex (i,j)

theorem across {i k : ℕ} (l : i < k) (j m : ℕ) : cell i j < cell k m :=
  Prod.Lex.lt_iff.mpr (Or.inl l)

theorem along (i : ℕ) : StrictMono (cell i) :=
  fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩)

/-- Negative commitments are countable and miss tails of almost
all rows of each increasing grid of order type omega squared. -/
def Narrow (s : Set I) :=
  s.Countable ∧ ∀ f : Grid → I, StrictMono f →
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, f (cell i j) ∉ s

theorem emptyNarrow : Narrow (∅ : Set I) :=
  ⟨countable_empty,fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => id⟩

theorem Narrow.union {s t : Set I} (h : Narrow s) (k : Narrow t) : Narrow (s ∪ t) := by
  refine ⟨h.1.union k.1,fun f hf => ?_⟩
  apply ((h.2 f hf).and (k.2 f hf)).mono
  intro i hi
  exact (hi.1.and hi.2).mono fun _ e hst => hst.elim e.1 e.2

theorem avoidsPoint {g : ℕ → I} (hg : StrictMono g) (x : I) :
    ∀ᶠ j in atTop, g j ≠ x := by
  by_cases h : ∃ n, g n = x
  · obtain ⟨n,rfl⟩ := h
    exact (eventually_gt_atTop n).mono fun j hj => (hg hj).ne'
  · exact Eventually.of_forall fun j e => h ⟨j,e⟩

theorem seqNarrow {g : ℕ → I} (hg : StrictMono g) : Narrow (range g) := by
  refine ⟨countable_range _,fun f hf => ?_⟩
  by_cases hits : ∀ i, ∃ k, i < k ∧ ∃ m, f (cell k m) ∈ range g
  · apply Eventually.of_forall
    intro i
    obtain ⟨k,lt,m,t,eq⟩ := hits i
    have few : ∀ᶠ j in atTop, ∀ n ∈ Iio t, f (cell i j) ≠ g n :=
      (eventually_all_finite (finite_Iio t)).mpr fun n _ =>
        avoidsPoint (hf.comp (along i)) (g n)
    apply few.mono
    rintro j hj ⟨n,en⟩
    have less := hf (across lt j m)
    rw [← en,← eq] at less
    exact hj n (hg.lt_iff_lt.mp less) en.symm
  · push Not at hits
    obtain ⟨i,hi⟩ := hits
    exact (eventually_gt_atTop i).mono fun k hk => Eventually.of_forall (hi k hk)

theorem infiniteNarrow [WellFoundedLT I] {X : Set I} (h : X.Infinite) :
    ∃ Y ⊆ X, Y.Infinite ∧ Narrow Y := by
  let _ := h.to_subtype
  obtain ⟨f,hf|hf⟩ := Infinite.exists_strictMono_or_strictAnti ↥X
  · let g := fun i => (f i).val
    have inc : StrictMono g := fun _ _ l => hf l
    exact ⟨range g,range_subset_iff.mpr fun i => (f i).property,
      infinite_range_of_injective inc.injective,seqNarrow inc⟩
  · exact (not_strictAnti_of_wellFoundedLT f hf).elim

end OMA.S_mo_330635

namespace OMA.S_mo_330635

open Set Filter

variable {I : Type*} [LinearOrder I]

structure Row (I : Type*) [LinearOrder I] where
  yes : Set I
  no : Set I
  fin : yes.Finite
  few : Narrow no
  sep : ∀ i ∈ yes, i ∉ no

variable {p q : Row I}

instance : PartialOrder (Row I) where
  le p q := q.yes ⊆ p.yes ∧ q.no ⊆ p.no
  le_refl _ := ⟨Subset.rfl,Subset.rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1,k.2.trans h.2⟩
  le_antisymm p q h k := by
    have y := Subset.antisymm k.1 h.1
    have n := Subset.antisymm k.2 h.2
    cases p
    cases q
    congr

theorem compatible (h : ∀ i ∈ p.yes, i ∉ q.no) (k : ∀ i ∈ q.yes, i ∉ p.no) :
    Compatible p q := by
  have sep : ∀ i ∈ p.yes ∪ q.yes, i ∉ p.no ∪ q.no := by
    rintro i (hi|hi) (ni|ni)
    · exact p.sep _ hi ni
    · exact h _ hi ni
    · exact k _ hi ni
    · exact q.sep _ hi ni
  exact ⟨⟨_,_,p.fin.union q.fin,p.few.union q.few,sep⟩,
    ⟨subset_union_left,subset_union_left⟩,⟨subset_union_right,subset_union_right⟩⟩

def single (i : I) : Row I :=
  ⟨{i},∅,finite_singleton _,emptyNarrow,fun _ _ => id⟩

theorem large (X : Set I) (big : ¬ X.Countable) : Predense (single '' X) := by
  intro q
  have ex : ∃ i ∈ X, i ∉ q.no := by
    by_contra! none
    exact big (q.few.1.mono (fun _ hx => none _ hx))
  obtain ⟨i,hi,free⟩ := ex
  exact ⟨_,mem_image_of_mem single hi,compatible (fun _ _ => id)
    (fun j (h : j = i) => h.symm ▸ free)⟩

theorem obstruction [WellFoundedLT I] (X : Set I) (hx : X.Infinite) :
    ∃ Y ⊆ X, Y.Infinite ∧ ¬ Predense (single '' Y) := by
  obtain ⟨Y,sub,inf,thin⟩ := infiniteNarrow hx
  let q : Row I := ⟨∅,Y,finite_empty,thin,fun _ h => h.elim⟩
  refine ⟨Y,sub,inf,?_⟩
  intro dense
  obtain ⟨_,⟨i,hi,rfl⟩,r,hr,hs⟩ := dense q
  exact r.sep i (hs.1 (mem_singleton i)) (hr.2 hi)

open Cardinal

theorem measureLarge {κ : Cardinal} {U : Ultrafilter κ.ord.ToType}
    (h : MeasureHyp κ U) {X : Set κ.ord.ToType} (hx : X ∈ U) : ¬ X.Countable := by
  intro sm
  let b := fun i : κ.ord.ToType => ({i} : Set _)ᶜ
  have mem : ⋂₀ (b '' X) ∈ U := by
    apply h.2.2.1 _ ((sm.image b).le_aleph0.trans_lt h.1)
    rintro _ ⟨i,_,rfl⟩
    exact Ultrafilter.compl_mem_iff_notMem.mpr (h.2.1 i)
  obtain ⟨i,hi,out⟩ := Ultrafilter.nonempty_of_mem (U.inter_mem hx mem)
  exact mem_sInter.mp out _ (mem_image_of_mem b hi) (mem_singleton i)

end OMA.S_mo_330635

namespace OMA.S_mo_330635

open Set Filter

variable {I : Type*} [LinearOrder I]

variable {A B : Set (Row I)}

theorem enumerate [Nonempty I] (big : ¬ A.Countable) :
    ∃ (n : ℕ) (f : Row I → Fin n → I) (B : Set (Row I)),
      B ⊆ A ∧ ¬ B.Countable ∧ ∀ p ∈ B, range (f p) = p.yes := by
  classical
  have has (p : Row I) : ∃ n, ∃ g : Fin n → I, range g = p.yes := by
    let _ := p.fin.to_subtype
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ↥p.yes
    refine ⟨n,fun i => (e.symm i).val,Subset.antisymm (range_subset_iff.mpr
      (fun i => (e.symm i).property)) ?_⟩
    intro x hx
    exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
  let D (n : ℕ) := {p ∈ A | ∃ g : Fin n → I, range g = p.yes}
  have ex : ∃ n, ¬ (D n).Countable := by
    by_contra! all
    apply big
    apply (countable_iUnion all).mono
    intro p hp
    obtain ⟨n,h⟩ := has p
    exact mem_iUnion.mpr ⟨n,hp,h⟩
  obtain ⟨n,hn⟩ := ex
  have good (p : Row I) : ∃ f : Fin n → I, p ∈ D n → range f = p.yes := by
    by_cases h : p ∈ D n
    · exact ⟨h.2.choose,fun _ => h.2.choose_spec⟩
    · exact ⟨fun _ => Classical.arbitrary I,fun hp => (h hp).elim⟩
  choose f hf using good
  exact ⟨n,f,D n,fun _ hp => hp.1,hn,hf⟩

def Fixed (A : Set (Row I)) (f : Row I → I) :=
  ∀ p ∈ A, ∀ q ∈ A, f p = f q

def Sparse (A : Set (Row I)) (f : Row I → I) :=
  ∀ p ∈ A, {q ∈ A | f q ≤ f p}.Countable

def RegularOn (A : Set (Row I)) (f : Row I → I) := Fixed A f ∨ Sparse A f

theorem RegularOn.mono {f : Row I → I} (ok : RegularOn A f) (sub : B ⊆ A) :
    RegularOn B f := by
  rcases ok with h|h
  · exact Or.inl fun p hp q hq => h p (sub hp) q (sub hq)
  · right
    intro p hp
    apply (h p (sub hp)).mono
    exact fun _ hq => ⟨sub hq.1,hq.2⟩

variable [WellFoundedLT I]

theorem thinOne (big : ¬ A.Countable) (f : Row I → I) :
    ∃ B ⊆ A, ¬ B.Countable ∧ RegularOn B f := by
  by_cases fixed : ∃ i, ¬ {p ∈ A | f p = i}.Countable
  · obtain ⟨i,hi⟩ := fixed
    exact ⟨_,fun _ h => h.1,hi,Or.inl fun _ h _ k => h.2.trans k.2.symm⟩
  push Not at fixed
  let heavy := {i | ¬ {p ∈ A | f p ≤ i}.Countable}
  by_cases ex : heavy.Nonempty
  · obtain ⟨i,hi,minimal⟩ := wellFounded_lt.has_min heavy ex
    refine ⟨{p ∈ A | f p < i},fun _ h => h.1,?_,Or.inr ?_⟩
    · intro sm
      apply hi
      apply (sm.union (fixed i)).mono
      rintro p ⟨hp,l⟩
      rcases l.eq_or_lt with eq|lt
      · exact Or.inr ⟨hp,eq⟩
      · exact Or.inl ⟨hp,lt⟩
    · intro p hp
      have sm : {q ∈ A | f q ≤ f p}.Countable :=
        Classical.byContradiction (fun h => minimal _ h hp.2)
      apply sm.mono
      exact fun _ h => ⟨h.1.1,h.2⟩
  · refine ⟨A,Subset.rfl,big,Or.inr ?_⟩
    exact fun p _ => Classical.byContradiction (fun h => ex ⟨f p,h⟩)

theorem thin {n : ℕ} (big : ¬ A.Countable) (f : Row I → Fin n → I) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∀ i, RegularOn B (fun p => f p i) := by
  have aux (S : Set (Fin n)) (fin : S.Finite) :
      ∃ B ⊆ A, ¬ B.Countable ∧ ∀ i ∈ S, RegularOn B (fun p => f p i) := by
    induction S,fin using Set.Finite.induction_on with
    | empty => exact ⟨A,Subset.rfl,big,fun _ h => h.elim⟩
    | @insert i S _ _ ih =>
      obtain ⟨B,sub,hb,ok⟩ := ih
      obtain ⟨C,inc,hc,reg⟩ := thinOne hb (fun p => f p i)
      refine ⟨C,inc.trans sub,hc,?_⟩
      rintro j (rfl|hj)
      · exact reg
      · exact (ok j hj).mono inc
  obtain ⟨B,sub,hb,good⟩ := aux _ finite_univ
  exact ⟨B,sub,hb,fun i => good i trivial⟩

end OMA.S_mo_330635

namespace OMA.S_mo_330635

open Set Filter

variable {I : Type*} [LinearOrder I]

variable {B : Set (Row I)} {n : ℕ} {f : Row I → Fin n → I}

def Later (B : Set (Row I)) (f : Row I → Fin n → I) (p q : Row I) :=
  q ≠ p ∧ ∀ i, f q i ∉ p.no ∧ (¬ Fixed B (fun a => f a i) → f p i < f q i)

theorem exceptions (reg : ∀ i, RegularOn B (fun a => f a i))
    (enum : ∀ p ∈ B, range (f p) = p.yes) {p : Row I} (hp : p ∈ B) :
    ∃ A : Set (Row I), A.Countable ∧ ∀ q ∈ B, q ∉ A → Later B f p q := by
  classical
  have col (i : Fin n) :
      ∃ A : Set (Row I), A.Countable ∧ ∀ q ∈ B, q ∉ A →
      f q i ∉ p.no ∧ (¬ Fixed B (fun a => f a i) → f p i < f q i) := by
    rcases reg i with fixed|sp
    · refine ⟨∅,countable_empty,fun q hq _ => ⟨?_,fun h => (h fixed).elim⟩⟩
      have eq : f q i = f p i := fixed q hq p hp
      rw [eq]
      exact p.sep _ ((enum p hp) ▸ (mem_range_self (f := f p) i))
    · let Z (z : I) := {q ∈ B | f q i = z}
      have count (z) : (Z z).Countable := by
        by_cases some : (Z z).Nonempty
        · obtain ⟨q,hq,e⟩ := some
          apply (sp q hq).mono
          exact fun a ha => ⟨ha.1,(ha.2.trans e.symm).le⟩
        · exact (Set.not_nonempty_iff_eq_empty.mp some).symm ▸ countable_empty
      have small : (⋃ z ∈ p.no, Z z).Countable := p.few.1.biUnion fun z _ => count z
      refine ⟨_,small.union (sp p hp),?_⟩
      intro q hq out
      refine ⟨fun mem => out (Or.inl ?_),fun _ => lt_of_not_ge fun le =>
        out (Or.inr ⟨hq,le⟩)⟩
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨mem,hq,rfl⟩⟩
  choose A sm ok using col
  refine ⟨_,(countable_iUnion sm).insert p,fun q hq out => ⟨fun eq => out (Or.inl eq),?_⟩⟩
  exact fun i => ok i q hq fun hi => out (Or.inr (mem_iUnion.mpr ⟨i,hi⟩))

theorem array (big : ¬ B.Countable) (reg : ∀ i, RegularOn B (fun a => f a i))
    (enum : ∀ p ∈ B, range (f p) = p.yes) :
    ∃ (g : Grid → ↥B) (q : ↥B),
      (∀ j k, j < k → Later B f (g j) (g k)) ∧ ∀ j, Later B f (g j) q := by
  classical
  have pick {J : Type} [Countable J] (g : J → ↥B) :
      ∃ q : ↥B, ∀ j, Later B f (g j) q := by
    have ex (j : J) := exceptions reg enum (g j).property
    choose A sm ok using ex
    have good : ∃ p ∈ B, p ∉ ⋃ j, A j := by
      by_contra! all
      exact big ((countable_iUnion sm).mono fun p hp => all p hp)
    obtain ⟨p,hp,out⟩ := good
    exact ⟨⟨p,hp⟩,fun j => ok j p hp fun h => out (mem_iUnion.mpr ⟨j,h⟩)⟩
  let _ : Countable Grid := inferInstanceAs (Countable (ℕ × ℕ))
  let chooseNext (i : Grid) (prev : ∀ j : Grid, j < i → ↥B) :=
    (pick (fun j : Iio i => prev j j.property)).choose
  let g := wellFounded_lt.fix (C := fun _ => ↥B) chooseNext
  obtain ⟨q,hq⟩ := pick g
  refine ⟨g,q,?_,hq⟩
  intro j k l
  have eq : g k = chooseNext k (fun i _ => g i) :=
    wellFounded_lt.fix_eq (C := fun _ => ↥B) chooseNext k
  rw [eq]
  exact (pick (fun i : Iio k => g i)).choose_spec ⟨j,l⟩

end OMA.S_mo_330635

namespace OMA.S_mo_330635

open Set Filter

variable {I : Type*} [LinearOrder I]

theorem chainCondition [WellFoundedLT I] [Nonempty I] : Ccc (Row I) := by
  intro A anti
  by_contra big
  obtain ⟨n,f,D,da,largeD,enumD⟩ := enumerate big
  obtain ⟨B,bd,largeB,reg⟩ := thin largeD f
  have enum (p) (hp : p ∈ B) := enumD p (bd hp)
  obtain ⟨g,q,inc,last⟩ := array largeB reg enum
  have col (i : Fin n) : ∀ᶠ j in atTop, ∀ᶠ k in atTop, f (g (cell j k)) i ∉ q.val.no := by
    by_cases fixed : Fixed B (fun a => f a i)
    · apply Eventually.of_forall
      intro j
      apply Eventually.of_forall
      intro k
      have eq : f (g (cell j k)) i = f q i :=
        fixed _ (g (cell j k)).property _ q.property
      rw [eq]
      exact q.val.sep _ ((enum q q.property) ▸ (mem_range_self (f := f q) i))
    · exact q.val.few.2 (fun l => f (g l) i)
        fun j k lt => ((inc j k lt).2 i).2 fixed
  obtain ⟨j,hj⟩ := (eventually_all.mpr col).exists
  obtain ⟨k,hk⟩ := (eventually_all.mpr hj).exists
  let p := g (cell j k)
  have after : Later B f p q := last _
  apply anti q (da (bd q.property)) p (da (bd p.property)) after.1
  apply compatible
  · intro x hx
    rw [← enum _ q.property] at hx
    obtain ⟨i,rfl⟩ := hx
    exact (after.2 i).1
  · intro x hx
    rw [← enum _ p.property] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hk i

end OMA.S_mo_330635

open OMA.S_mo_330635

theorem OMA.solution : type_of% @OMA.S_mo_330635.main := by
  intro κ U h
  have : Nonempty κ.ord.ToType := by
    obtain ⟨i,_⟩ := Ultrafilter.nonempty_of_mem (f := U) (Filter.univ_mem)
    exact ⟨i⟩
  exact ⟨Row κ.ord.ToType,inferInstance,single,chainCondition,
    fun X hx => large X (measureLarge h hx),large,obstruction⟩
