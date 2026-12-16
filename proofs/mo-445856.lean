import OMAStatements.S_mo_445856
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Prod

/-!
# The unrestricted separation and two results over RCA₀

First code countable models and pull a cone parameter down by
elementarity. For the remaining direction build a perfect set by
successively refining all injective tuples at each finite level.
This construction is shared by the two proofs.

Under Regular, code the continuous restrictions of all term functions,
and the inverse of the embedding, into one real. Every ideal on its
cone is literally a one-point extension. Under Sparse, close a countable
family of names under computation and challenges. Along distinct
branches, the internally certified reals then lie in one countable
set. Escape all the proposed single generators successively.
-/

namespace OMA.S_mo_445856

variable {α β : Type}

theorem inNil (S : Set α) : inSet [] S := by simp [inSet]

theorem inCons {x : α} {v : List α} {S : Set α} :
    inSet (x :: v) S ↔ x ∈ S ∧ inSet v S := by simp [inSet]

theorem inMap {v : List α} {f : α → β} {S : Set β} :
    inSet (v.map f) S ↔ ∀ x ∈ v, f x ∈ S := by simp [inSet]

theorem liftList {v : List β} {p : α → Prop} {f : α → β}
    (h : ∀ y ∈ v, ∃ x, p x ∧ f x = y) :
    ∃ u : List α, (∀ x ∈ u, p x) ∧ u.map f = v := by
  induction v with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y v ih =>
    obtain ⟨x,hx,rfl⟩ := h y (by simp)
    obtain ⟨u,hu,rfl⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨x::u,by simpa using And.intro hx hu,rfl⟩

theorem listsCountable {S : Set α} (hS : S.Countable) : {v | inSet v S}.Countable := by
  let := hS.to_subtype
  apply (Set.countable_range (fun v : List S => v.map Subtype.val)).mono
  intro v hv
  obtain ⟨u,_,hu⟩ := liftList (p := fun _ : S => True) (f := Subtype.val)
    (v := v) (fun y hy => ⟨⟨y,hv y hy⟩,trivial,rfl⟩)
  exact ⟨u,hu⟩

theorem commonStage {s : ℕ → Set α} (hm : Monotone s)
    {v : List α} (hv : inSet v (⋃ n, s n)) : ∃ n, inSet v (s n) := by
  induction v with
  | nil => exact ⟨0,inNil _⟩
  | cons x v ih =>
    obtain ⟨hx,ht⟩ := inCons.mp hv
    obtain ⟨m,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := ih ht
    exact ⟨max m n,inCons.mpr ⟨hm (le_max_left _ _) hx,
      fun y hy => hm (le_max_right _ _) (hn y hy)⟩⟩

theorem countableClosure {ι : Type} [Countable ι] (P : α → Prop)
    (S : Set α) (hS : S.Countable) (hP : ∀ x ∈ S, P x)
    (F : ι → List α → α) (hF : ∀ i v, (∀ x ∈ v, P x) → P (F i v)) :
    ∃ T : Set α, T.Countable ∧ S ⊆ T ∧ (∀ x ∈ T, P x) ∧
      ∀ i v, inSet v T → F i v ∈ T := by
  let step := fun A : Set α => A ∪ ⋃ i, F i '' {v | inSet v A}
  let s : ℕ → Set α := Nat.rec S (fun _ A => step A)
  have hm : Monotone s := monotone_nat_of_le_succ fun _ _ hx => Or.inl hx
  have hc : ∀ n, (s n).Countable ∧ ∀ x ∈ s n, P x := by
    intro n
    induction n with
    | zero => exact ⟨hS,hP⟩
    | succ n ih =>
      refine ⟨ih.1.union (Set.countable_iUnion fun i => (listsCountable ih.1).image (F i)),?_⟩
      rintro x (hx | hx)
      · exact ih.2 x hx
      obtain ⟨i,v,hv,rfl⟩ := Set.mem_iUnion.mp hx
      exact hF i v (fun y hy => ih.2 y (hv y hy))
  refine ⟨⋃ n, s n,Set.countable_iUnion (fun n => (hc n).1),
    fun _ hx => Set.mem_iUnion.mpr ⟨0,hx⟩,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    exact (hc n).2 x hn
  · intro i v hv
    obtain ⟨n,hn⟩ := commonStage hm hv
    exact Set.mem_iUnion.mpr ⟨n+1,Or.inr (Set.mem_iUnion.mpr ⟨i,v,hn,rfl⟩)⟩

theorem inGen {S : Set Tape} : S ⊆ gen S := fun _ hx _ _ hs => hs hx

theorem idealGen (S : Set Tape) : Ideal (gen S) := by
  refine ⟨fun b _ hI _ => hI.1 b, ?_⟩
  intro e z hz v hv ht I hI hs
  exact hI.2 e z (hz I hI hs) v (fun x hx => hv x hx I hI hs) ht

theorem countGen {S : Set Tape} (hS : S.Countable) : (gen S).Countable := by
  let op : Program → Args → Tape := fun e v => match v with
    | [] => blank false
    | z::u => result e z u
  obtain ⟨T,hT,hs,_,ht⟩ := countableClosure (fun _ => True) (S ∪ Set.range blank)
    (hS.union (Set.countable_range blank)) (by simp) op (by simp)
  have hi : Ideal T :=
    ⟨fun b => hs (Or.inr ⟨b,rfl⟩),fun e z hz v hv _ => ht e (z::v) (inCons.mpr ⟨hz,hv⟩)⟩
  exact hT.mono (fun _ hx => hx T hi (fun _ hy => hs (Or.inl hy)))

theorem columnCode {I : Set Tape} (hi : I.Countable) (hn : I.Nonempty) :
    ∃ c, columns c = I := by
  obtain ⟨f,hf⟩ := hi.exists_eq_range hn
  refine ⟨fun n => f n.unpair.1 n.unpair.2,?_⟩
  simp [columns,hf]

theorem coneOne (p q : Fm) (h : Cone Ideal p q) : One p q := by
  obtain ⟨z,hz⟩ := h
  intro M hc he r hp
  have ex : ∃ x, sat (.test p q) Set.univ [] [x] := by
    refine ⟨z,?_⟩
    rw [sat]
    exact fun c _ => hz (columns c) (Set.countable_range _)
  obtain ⟨x,hx,h⟩ := he (.test p q) [] [] (inNil M) ex
  have hi : Ideal (extend M r) := idealGen _
  obtain ⟨c,hc'⟩ := columnCode (countGen (hc.insert r)) ⟨_,hi.1 true⟩
  rw [sat] at h
  specialize h c (Set.mem_univ _)
  rw [hc'] at h
  exact h hi (inGen (Set.mem_insert_of_mem r hx)) hp

def truth : Fm := .ar (.eq (.lit 0) (.lit 0))
def different : Fm := .exSet (.exSet (.ar (.and (.bit 0 (.lit 0)) (.neg (.bit 1 (.lit 0))))))

theorem trueAt (I : Set Tape) : sat truth I [] [] := by
  simp [truth,sat,Ar.holds,Num.val]

theorem unrestricted : ¬ Coincide (fun _ => True) := by
  intro same
  have h : One truth different := by
    intro M _ _ r _
    have hi : Ideal (extend M r) := idealGen _
    rw [different,sat]
    refine ⟨_,hi.1 false,?_⟩
    rw [sat]
    exact ⟨_,hi.1 true,by simp [sat,Ar.holds,proj,Num.val,blank]⟩
  obtain ⟨z,hz⟩ := (same _ _).mp h
  have bad := hz {z} (Set.countable_singleton z) trivial rfl (trueAt _)
  simp [different,sat,Ar.holds,proj,Num.val] at bad

theorem spanOne (Q : Ar) (ht : ∀ y, ∃ z, ∀ w, check Q y z w) :
    One truth (.span Q) := by
  intro M _ he r _
  have sub : M ⊆ extend M r := fun _ hx => inGen (Set.mem_insert_of_mem r hx)
  have old : M ⊆ cert Q (extend M r) := by
    intro y hy
    let p : Fm := .neg (.exSet (.neg (.ar Q)))
    have ok : ∀ z, sat p Set.univ [] [z,y] ↔ ∀ w, check Q y z w := by
      intro z
      simp [p,sat,check]
    obtain ⟨z,hz⟩ := ht y
    obtain ⟨a,ha,hw⟩ := he p [] [y] (by simpa [inSet] using hy) ⟨z,(ok z).mpr hz⟩
    exact ⟨sub hy,a,sub ha,fun w _ => (ok a).mp hw w⟩
  rw [sat]
  refine ⟨idealGen _,r,inGen (Set.mem_insert _ _),?_⟩
  intro x hx I hi hs
  apply hx I hi
  rintro y (rfl | hy)
  · exact hs (Set.mem_insert _ _)
  · exact hs (Set.mem_insert_of_mem _ (old hy))

end OMA.S_mo_445856

namespace OMA.S_mo_445856

theorem segEq {n : ℕ} {x y : Tape} :
    seg n x = seg n y ↔ ∀ j, j < n → x j = y j := by
  constructor
  · intro h j hj
    exact congrFun (List.ofFn_injective h) ⟨j,hj⟩
  · intro h
    exact congrArg List.ofFn (funext fun i => h _ i.isLt)

theorem segMono {n m : ℕ} (h : n ≤ m) {x y : Tape} (e : seg m x = seg m y) :
    seg n x = seg n y := segEq.mpr fun i hi => segEq.mp e i (hi.trans_le h)

theorem mapCut {α β γ δ : Type} {f : α → γ} {g : β → γ} {a : α → δ} {b : β → δ}
    {v : List α} {w : List β} (p : ∀ x y, f x = g y → a x = b y)
    (h : v.map f = w.map g) : v.map a = w.map b := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      obtain ⟨e,d⟩ := List.cons.inj h
      exact congrArg₂ List.cons (p x y e) (ih d)

theorem cutMono {n m : ℕ} (h : n ≤ m) {v w : Args} (e : cut m v = cut m w) :
    cut n v = cut n w := mapCut (fun _ _ => segMono h) e

theorem cutLength {n : ℕ} {v w : Args} (e : cut n v = cut n w) :
    v.length = w.length := by simpa [cut] using congrArg List.length e

theorem bound {α : Type} {P : α → ℕ → Prop} {s : Set α} (hs : s.Finite)
    (hm : ∀ x k l, k ≤ l → P x k → P x l) (h : ∀ x ∈ s, ∃ k, P x k) :
    ∃ k, ∀ x ∈ s, P x k := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨k,hk⟩ := h x (Set.mem_insert _ _)
    obtain ⟨l,hl⟩ := ih (fun y hy => h y (Set.mem_insert_of_mem _ hy))
    refine ⟨max k l,?_⟩
    rintro y (rfl | hy)
    · exact hm _ k _ (le_max_left _ _) hk
    · exact hm _ l _ (le_max_right _ _) (hl y hy)

theorem manyAll {ι : Type} [Countable ι] {P : ι → Args → Prop}
    (h : ∀ i, Many (P i)) : Many (fun v => ∀ i, P i v) := by
  unfold Many at h
  choose ds hc hd ht using h
  refine ⟨⋃ i, ds i,Set.countable_iUnion hc,?_,?_⟩
  · intro D hD
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hD
    exact hd i D hi
  · exact fun v hv i => ht i v (fun D hD => hv D (Set.mem_iUnion.mpr ⟨i,hD⟩))

theorem Many.imp {P Q : Args → Prop} (h : Many P) (hPQ : ∀ v, P v → Q v) : Many Q := by
  obtain ⟨ds,hc,hd,ht⟩ := h
  exact ⟨ds,hc,hd,fun v hv => hPQ _ (ht v hv)⟩

theorem Many.both {P Q : Args → Prop} (h : Many P) (g : Many Q) :
    Many (fun v => P v ∧ Q v) := by
  obtain ⟨ds,hc,hd,ht⟩ := h
  obtain ⟨es,gc,gd,gt⟩ := g
  refine ⟨ds ∪ es,hc.union gc,?_,fun v hv =>
    ⟨ht v (fun D hD => hv D (Or.inl hD)),gt v (fun D hD => hv D (Or.inr hD))⟩⟩
  rintro D (hD|hD)
  · exact hd D hD
  · exact gd D hD

theorem manyTrue : Many (fun _ => True) :=
  ⟨∅,Set.countable_empty,by simp,fun _ _ => trivial⟩

theorem manyDense {D : Set Args} (h : DenseTest D) : Many (fun v => v ∈ D) :=
  ⟨{D},Set.countable_singleton _,by simpa using h,fun _ hv => hv D rfl⟩

theorem manyOn {α : Type} {S : Set α} (hc : S.Countable)
    {p : α → Args → Prop} (hp : ∀ f ∈ S, Many (p f)) :
    Many (fun v => ∀ f ∈ S, p f v) := by
  let := hc.to_subtype
  exact (manyAll (P := fun f : S => p f.val) (fun f => hp f f.property)).imp
    (fun _ hv f hf => hv ⟨f,hf⟩)

/-- Continuity on a common comeager subspace. -/
def LocalOn (P : Args → Prop) (f : NameFn) : Prop :=
  ∀ v, P v → ∀ i, ∃ k, ∀ w, P w → cut k w = cut k v → f w i = f v i

theorem commonGood {S : Set NameFn} (hc : S.Countable) (hs : ∀ f ∈ S, Smooth f) :
    ∃ P, Many P ∧ ∀ f ∈ S, LocalOn P f := by
  let := hc.to_subtype
  have hh : ∀ f : S, ∃ P, Many P ∧ LocalOn P f := fun f => hs f f.property
  choose p hp hg using hh
  refine ⟨fun v => ∀ f, p f v,manyAll hp,?_⟩
  intro f hf v hv i
  obtain ⟨k,hk⟩ := hg ⟨f,hf⟩ v (hv _) i
  exact ⟨k,fun w hw => hk w (hw _)⟩

theorem localSeg {P : Args → Prop} {f : NameFn} (hf : LocalOn P f)
    {v : Args} (hv : P v) (n : ℕ) :
    ∃ k, ∀ w, P w → cut k w = cut k v → seg n (f w) = seg n (f v) := by
  have hh : ∃ k, ∀ i ∈ (Set.univ : Set (Fin n)), ∀ w, P w → cut k w = cut k v → f w i.val = f v i.val := by
    apply bound ((Set.finite_univ : (Set.univ : Set (Fin n)).Finite)) (fun i k l h t w hw e => t w hw (cutMono h e))
    exact fun i _ => hf v hv i
  obtain ⟨k,hk⟩ := hh
  exact ⟨k,fun w hw e => segEq.mpr (fun i hi => hk ⟨i,hi⟩ (Set.mem_univ _) w hw e)⟩

theorem localArgs {P : Args → Prop} {fs : List NameFn} (hf : ∀ f ∈ fs, LocalOn P f)
    {v : Args} (hv : P v) (n : ℕ) :
    ∃ k, ∀ w, P w → cut k w = cut k v → cut n (atArgs fs w) = cut n (atArgs fs v) := by
  have hh : ∃ k, ∀ f ∈ {f | f ∈ fs}, ∀ w, P w → cut k w = cut k v →
      seg n (f w) = seg n (f v) := by
    apply bound (List.finite_toSet fs) (fun f k l h t w hw e => t w hw (cutMono h e))
    exact fun f h => localSeg (hf f h) hv n
  obtain ⟨k,hk⟩ := hh
  refine ⟨k,fun w hw e => ?_⟩
  simp only [cut,atArgs,List.map_map]
  exact List.map_inj_left.mpr (fun f h => hk f h w hw e)

end OMA.S_mo_445856

namespace OMA.S_mo_445856

theorem cutFn {m n : ℕ} {u v : Fin m → Tape} :
    cut n (List.ofFn u) = cut n (List.ofFn v) ↔ ∀ i, seg n (u i) = seg n (v i) := by
  simp only [cut,List.map_ofFn]
  exact ⟨fun h i => congrFun (List.ofFn_injective h) i,
    fun h => congrArg List.ofFn (funext h)⟩

theorem asFn {m : ℕ} (v : Args) (h : v.length = m) :
    ∃ f : Fin m → Tape, v = List.ofFn f := by
  subst m
  exact ⟨_,(List.ofFn_get v).symm⟩

def Secure {A : Type} {m : ℕ} (D : Set Args) (j : Fin m → A)
    (k : ℕ) (f : A → Tape) : Prop :=
  ∀ u : Fin m → Tape, (∀ i, seg k (u i) = seg k (f (j i))) → List.ofFn u ∈ D

theorem forceOne {A : Type} {m : ℕ} {D : Set Args} (hd : DenseTest D)
    {j : Fin m → A} (hj : Function.Injective j) (k : ℕ) (f : A → Tape) :
    ∃ l g, k ≤ l ∧ (∀ a, seg k (g a) = seg k (f a)) ∧ Secure D j l g := by
  obtain ⟨w,t,hw,ht⟩ := hd (List.ofFn (f ∘ j)) k
  obtain ⟨u,rfl⟩ := asFn (m := m) w (by simpa using cutLength hw)
  let g := Function.extend j u f
  have hg (i : Fin m) : g (j i) = u i := hj.extend_apply _ _ _
  refine ⟨max k t,g,le_max_left _ _,?_,?_⟩
  · intro a
    by_cases ha : ∃ i, j i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [hg]
      exact cutFn.mp hw i
    · rw [show g a = f a from Function.extend_apply' _ _ _ ha]
  · intro v hv
    apply ht
    apply cutFn.mpr
    intro i
    rw [← hg]
    exact segMono (le_max_right _ _) (hv i)

theorem forceFinite {A : Type} {m : ℕ} {D : Set Args} (hd : DenseTest D)
    {J : Set (Fin m → A)} (hJ : J.Finite) (k : ℕ) (f : A → Tape) :
    ∃ l g, k ≤ l ∧ (∀ a, seg k (g a) = seg k (f a)) ∧
      ∀ j ∈ J, Function.Injective j → Secure D j l g := by
  classical
  induction J,hJ using Set.Finite.induction_on generalizing k f with
  | empty => exact ⟨k,f,le_rfl,fun _ => rfl,by simp⟩
  | @insert j J _ _ ih =>
    obtain ⟨l,g,hkl,hg,hh⟩ := ih k f
    by_cases hj : Function.Injective j
    · obtain ⟨r,u,hlr,hu,hs⟩ := forceOne hd hj l g
      refine ⟨r,u,hkl.trans hlr,fun a => (segMono hkl (hu a)).trans (hg a),?_⟩
      rintro i (rfl | hi) hinj
      · exact hs
      · exact fun v hv => hh i hi hinj v (fun b => (segMono hlr (hv b)).trans (hu _))
    · refine ⟨l,g,hkl,hg,?_⟩
      rintro i (rfl | hi) hinj
      · exact (hj hinj).elim
      · exact hh i hi hinj

abbrev Node (n : ℕ) := Fin n → Bool

def stem (n : ℕ) (x : Tape) : Node n := fun i => x i.val
def parent {n : ℕ} (a : Node (n+1)) : Node n := fun i => a i.castSucc

theorem stemEq {n : ℕ} {x y : Tape} :
    stem n x = stem n y ↔ seg n x = seg n y :=
  ⟨fun h => congrArg List.ofFn h, fun h => List.ofFn_injective h⟩

structure Level (n : ℕ) where
  k : ℕ
  f : Node n → Tape
  big : n ≤ k
  sep : Function.Injective (fun a => seg k (f a))

def Below {n : ℕ} (L : Level n) (M : Level (n+1)) : Prop :=
  L.k ≤ M.k ∧ ∀ a, seg L.k (M.f a) = seg L.k (L.f (parent a))

theorem grow {n : ℕ} (L : Level n) (m : ℕ) {D : Set Args} (hd : DenseTest D) :
    ∃ M : Level (n+1), Below L M ∧
      ∀ j : Fin m → Node (n+1), Function.Injective j → Secure D j M.k M.f := by
  let f := fun (a : Node (n+1)) (i : ℕ) =>
    if i = L.k then a (Fin.last n) else L.f (parent a) i
  have old (a) : seg L.k (f a) = seg L.k (L.f (parent a)) :=
    segEq.mpr fun i hi => if_neg hi.ne
  have sep : Function.Injective (fun a => seg (L.k+1) (f a)) := by
    intro a b hab
    have ep : parent a = parent b :=
      L.sep ((old a).symm.trans ((segMono (Nat.le_succ _) hab).trans (old b)))
    have last := segEq.mp hab L.k (Nat.lt_succ_self _)
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun ep j) i
    simpa [f] using last
  obtain ⟨k,g,hk,hg,hs⟩ := forceFinite hd
    (Set.finite_univ : (Set.univ : Set (Fin m → Node (n+1))).Finite) (L.k+1) f
  have sg : Function.Injective (fun a => seg k (g a)) :=
    fun a b h => sep ((hg a).symm.trans ((segMono hk h).trans (hg b)))
  exact ⟨⟨k,g,(Nat.succ_le_succ L.big).trans hk,sg⟩,
    ⟨(Nat.le_succ _).trans hk,fun a => (segMono (Nat.le_succ _) (hg a)).trans (old a)⟩,
    fun j => hs j (Set.mem_univ j)⟩

def first : Level 0 :=
  ⟨0,fun _ => blank false,le_rfl,fun _ _ _ => Subsingleton.elim _ _⟩

def approx (L : ∀ n, Level n) (n : ℕ) (x : Tape) := (L n).f (stem n x)
def limitMap (L : ∀ n, Level n) (x : Tape) : Tape := fun i => approx L (i+1) x i

theorem follows {L : ∀ n, Level n} (hb : ∀ n, Below (L n) (L (n+1)))
    (n : ℕ) (x : Tape) :
    seg (L n).k (limitMap L x) = seg (L n).k (approx L n x) := by
  have hm : Monotone (fun j => (L j).k) := monotone_nat_of_le_succ fun j => (hb j).1
  have h : ∀ a b, a ≤ b → seg (L a).k (approx L b x) = seg (L a).k (approx L a x) := by
    intro a b hab
    induction b,hab using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact (segMono (hm hj) ((hb j).2 (stem (j+1) x))).trans ih
  apply segEq.mpr
  intro i hi
  rcases le_total n (i+1) with hle|hle
  · exact segEq.mp (h _ _ hle) i hi
  · exact (segEq.mp (h _ _ hle) i (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (L (i+1)).big)).symm

structure Embeds (e : Tape → Tape) : Prop where
  forward : ∀ k x y, seg k x = seg k y → seg k (e x) = seg k (e y)
  inverse : ∀ k, ∃ l, ∀ x y, seg l (e x) = seg l (e y) → seg k x = seg k y

theorem Embeds.inj {e : Tape → Tape} (he : Embeds e) : Function.Injective e := by
  intro x y h
  funext i
  obtain ⟨l,hl⟩ := he.inverse (i+1)
  exact segEq.mp (hl x y (congrArg _ h)) i (Nat.lt_succ_self _)

theorem isEmbedding {L : ∀ n, Level n} (hb : ∀ n, Below (L n) (L (n+1))) :
    Embeds (limitMap L) := by
  constructor
  · intro k x y h
    apply segMono (L k).big
    rw [follows hb k x,follows hb k y,approx,approx,stemEq.mpr h]
  · intro k
    refine ⟨(L k).k,fun x y h => ?_⟩
    rw [follows hb k x,follows hb k y] at h
    exact stemEq.mp ((L k).sep h)

end OMA.S_mo_445856

namespace OMA.S_mo_445856

theorem eventuallySeparate {m : ℕ} {v : Fin m → Tape} (hv : Function.Injective v) :
    ∃ k, ∀ l, k ≤ l → Function.Injective (stem l ∘ v) := by
  classical
  let sep := fun (ij : Fin m × Fin m) (k : ℕ) =>
    seg k (v ij.1) = seg k (v ij.2) → ij.1 = ij.2
  have h : ∀ ij ∈ Set.univ, ∃ k, sep ij k := by
    intro ij _
    by_contra! hn
    apply hn 0
    intro _
    apply hv
    funext i
    by_contra he
    exact hn (i+1) (fun hseg => (he (segEq.mp hseg i (Nat.lt_succ_self _))).elim)
  obtain ⟨k,hk⟩ := bound (P := sep) Set.finite_univ
    (fun _ _ _ hle hs he => hs (segMono hle he)) h
  exact ⟨k,fun l hl i j he => hk (i,j) (Set.mem_univ _)
    (segMono hl (stemEq.mp he))⟩

def req (n : ℕ) := n.unpair.1.unpair.1
def arity (n : ℕ) := n.unpair.1.unpair.2

theorem schedule (a m k : ℕ) : ∃ n, k ≤ n+1 ∧ req n = a ∧ arity n = m := by
  exact ⟨Nat.pair (Nat.pair a m) k,(Nat.right_le_pair _ _).trans (Nat.le_succ _),
    by simp [req],by simp [arity]⟩

/-- Simultaneous perfect-set fusion for countably many requirements
in every finite arity, with explicit continuity in both directions. -/
theorem perfect {P : Args → Prop} (h : Many P) :
    ∃ e, Embeds e ∧ ∀ v : Args, v.Nodup → P (v.map e) := by
  obtain ⟨ds,hc,hd,hp⟩ := h
  obtain ⟨D,he⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have hD (i) : DenseTest (D i) := by
    have hi : D i ∈ insert Set.univ ds := he.symm ▸ (Set.mem_range_self i : D i ∈ Set.range D)
    rcases hi with hi|hi
    · rw [hi]
      exact fun v k => ⟨v,k,rfl,fun _ _ => Set.mem_univ _⟩
    · exact hd _ hi
  choose step hs ht using
    fun (n : ℕ) (L : Level n) => grow L (arity n) (hD (req n))
  let L : ∀ n, Level n := Nat.rec first step
  have hb (n) : Below (L n) (L (n+1)) := hs n (L n)
  refine ⟨limitMap L,isEmbedding hb,?_⟩
  intro v hv
  apply hp
  intro d hd'
  have hr : d ∈ Set.range D := he ▸ Set.mem_insert_of_mem Set.univ hd'
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨u,hu⟩ := asFn (m := v.length) v rfl
  have hin : Function.Injective u := List.nodup_ofFn.mp (hu ▸ hv)
  obtain ⟨k,hk⟩ := eventuallySeparate hin
  obtain ⟨n,hn,hna,hnm⟩ := schedule a v.length k
  have hall : ∀ j : Fin (arity n) → Node (n+1), Function.Injective j →
      Secure (D (req n)) j (L (n+1)).k (L (n+1)).f := ht n (L n)
  rw [hna,hnm] at hall
  have good := hall _ (hk _ hn) (limitMap L ∘ u) (fun i => follows hb (n+1) (u i))
  rw [hu,List.map_ofFn]
  exact good

end OMA.S_mo_445856

namespace OMA.S_mo_445856

open Encodable (encode)

theorem resultTrue (e : Program) (z : Tape) (v : Args) (i : ℕ) :
    result e z v i = true ↔ report e z v i true := by
  classical
  simp [result]

/-- A single real suffices to compute an entire countable family of
continuous functions, each on its own (possibly nonclosed) domain. -/
theorem encodeAll {ι : Type} [Countable ι] (P : ι → Args → Prop) (F : ι → NameFn)
    (hc : ∀ a, LocalOn (P a) (F a)) :
    ∃ z, ∀ I : Set Tape, Ideal I → z ∈ I → ∀ a v, P a v → inSet v I → F a v ∈ I := by
  classical
  obtain ⟨t,ht⟩ := Countable.exists_injective_nat ι
  let z : Tape := fun c => decide (∃ (a : ι) (i : ℕ) (b : Bool) (s : List (List Bool)),
    encode (t a,i,b,s) = c ∧ ∀ k v, P a v → cut k v = s → F a v i = b)
  refine ⟨z,?_⟩
  intro I hI hz a v hp hv
  let e : Program := (true,t a)
  have h (i : ℕ) (b : Bool) : report e z v i b ↔ F a v i = b := by
    simp only [report,e,if_true,z,decide_eq_true_eq]
    constructor
    · rintro ⟨k,d,j,c,s,hc',hs⟩
      have he := Encodable.encode_injective hc'
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1,rfl,rfl,rfl⟩ := he
      have := ht e1
      subst d
      exact hs k v hp rfl
    · intro he
      obtain ⟨k,hk⟩ := hc a v hp i
      refine ⟨k,a,i,b,cut k v,rfl,?_⟩
      intro l w hw hw'
      by_cases empty : v = []
      · subst v
        have : w = [] := List.eq_nil_of_length_eq_zero
          (by simpa [cut] using congrArg List.length hw')
        exact this ▸ he
      · have el : l = k := by
          cases v with
          | nil => exact (empty rfl).elim
          | cons x xs =>
            cases w with
            | nil => simp [cut] at hw'
            | cons y ys =>
              have hseg : seg l y = seg k x := (List.cons.inj hw').1
              simpa [seg] using congrArg List.length hseg
        subst l
        exact (hk w hw hw').trans he
  have heq : result e z v = F a v := by
    funext i
    have iff := (resultTrue e z v i).trans (h i true)
    cases h1 : result e z v i <;> cases h2 : F a v i <;> simp_all only [Bool.false_eq_true,
        iff_true,true_iff]
  have tot : Total e z v := by
    intro i b
    rw [heq]
    exact h i b
  rw [← heq]
  exact hI.2 e z hz v hv tot

theorem tables {S : Set NameFn} (hc : S.Countable) (hs : ∀ f ∈ S, Smooth f) :
    ∃ (e : Tape → Tape) (z : Tape), ∀ I : Set Tape, Ideal I → z ∈ I →
      (∀ x, e x ∈ I → x ∈ I) ∧
      ∀ f ∈ S, ∀ v : Args, v.Nodup → inSet v I → f (v.map e) ∈ I := by
  obtain ⟨P,hp,hg⟩ := commonGood hc hs
  obtain ⟨e,he,hp'⟩ := perfect hp
  let := hc.to_subtype
  let F : Option S → NameFn
    | none => fun v => Function.invFun e (proj 0 v)
    | some f => fun v => f.val (v.map e)
  let A : Option S → Args → Prop
    | none => fun v => ∃ x, v = [e x]
    | some _ => List.Nodup
  have hall (a) : LocalOn (A a) (F a) := by
    cases a with
    | none =>
      rintro v ⟨x,rfl⟩ i
      obtain ⟨l,hl⟩ := he.inverse (i+1)
      refine ⟨l,?_⟩
      rintro w ⟨y,rfl⟩ h
      change Function.invFun e (e y) i = Function.invFun e (e x) i
      rw [Function.leftInverse_invFun he.inj y,Function.leftInverse_invFun he.inj x]
      exact segEq.mp (hl _ _ (List.cons.inj h).1) i (Nat.lt_succ_self _)
    | some f =>
      intro v hv i
      obtain ⟨k,hk⟩ := hg f f.property _ (hp' v hv) i
      refine ⟨k,fun w hw h => hk _ (hp' w hw) ?_⟩
      simp only [cut,List.map_map]
      exact mapCut (he.forward k) h
  obtain ⟨z,hz⟩ := encodeAll A F hall
  refine ⟨e,z,fun I hi hzi => ⟨?_,fun f hf => hz I hi hzi (some ⟨f,hf⟩)⟩⟩
  intro x hx
  have eq := hz I hi hzi none [e x] ⟨x,rfl⟩ (inCons.mpr ⟨hx,inNil _⟩)
  change Function.invFun e (e x) ∈ I at eq
  rwa [Function.leftInverse_invFun he.inj x] at eq

end OMA.S_mo_445856

namespace OMA.S_mo_445856

def imageHull (S : Set NameFn) (I : Set Tape) (e : Tape → Tape) : Set Tape :=
  {x | ∃ f ∈ S, ∃ v : Args, v.Nodup ∧ inSet v I ∧ f (v.map e) = x}

def Reindex (S : Set NameFn) : Prop :=
  ∀ f ∈ S, ∀ is : List ℕ, (fun v => f (is.map (fun i => proj i v))) ∈ S

theorem reindex {S : Set NameFn} (hs : Reindex S) {v w : Args}
    (hv : ∀ x ∈ v, x ∈ w) {f : NameFn} (hf : f ∈ S) (e : Tape → Tape) :
    ∃ g ∈ S, g (w.map e) = f (v.map e) := by
  have h : ∀ y ∈ v.map e, ∃ i, True ∧ proj i (w.map e) = y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_map_of_mem (f := e) (hv x hx))
    refine ⟨i.val,trivial,?_⟩
    rw [proj,List.getElem?_eq_getElem i.isLt]
    exact hi
  obtain ⟨is,_,he⟩ := liftList (p := fun _ => True) (f := fun i => proj i (w.map e)) h
  exact ⟨_,hs f hf is,congrArg f he⟩

theorem joint {S : Set NameFn} (hs : Reindex S) {I : Set Tape} {e : Tape → Tape}
    {v : Args} (hv : inSet v (imageHull S I e)) :
    ∃ w : Args, w.Nodup ∧ inSet w I ∧ ∀ x ∈ v, ∃ f ∈ S, f (w.map e) = x := by
  classical
  induction v with
  | nil => exact ⟨[],by simp,inNil _,by simp⟩
  | cons x v ih =>
    obtain ⟨⟨f,hf,u,_,hu,rfl⟩,ht⟩ := inCons.mp hv
    obtain ⟨w,_,hw,h⟩ := ih ht
    let z := (u ++ w).dedup
    have hu' : ∀ x ∈ u, x ∈ z := fun x hx => List.mem_dedup.mpr (List.mem_append_left _ hx)
    have hw' : ∀ x ∈ w, x ∈ z := fun x hx => List.mem_dedup.mpr (List.mem_append_right _ hx)
    refine ⟨z,List.nodup_dedup _,?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp (List.mem_dedup.mp hx)).elim (hu x) (hw x)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact reindex hs hu' hf e
      obtain ⟨g,hg,rfl⟩ := h y hy
      exact reindex hs hw' hg e

/-- Every ideal on one fixed cone is a one-point extension.
The shared point also computes a left inverse on the generators. -/
theorem representation (hr : Regular) :
    ∃ z, ∀ I : Set Tape, I.Countable → Ideal I → z ∈ I →
      ∃ M : Set Tape, M.Countable ∧ Elementary M ∧ I = extend M z := by
  obtain ⟨S,hc,hs,hp,hi,hf⟩ := hr
  obtain ⟨e,z,ht⟩ := tables hc hs
  refine ⟨z,?_⟩
  intro I hI hId hz
  have sub : imageHull S I e ⊆ I := by
    rintro _ ⟨f,hf',v,hn,hv,rfl⟩
    exact (ht I hId hz).2 f hf' v hn hv
  refine ⟨imageHull S I e,hI.mono sub,?_,?_⟩
  · intro p a v hv hex
    obtain ⟨w,hn,hw,hcov⟩ := joint hi hv
    obtain ⟨fs,hfs,rfl⟩ :=
      liftList (p := fun f => f ∈ S) (f := fun f => f (w.map e)) hcov
    obtain ⟨g,hg,hwit⟩ := hf p a fs hfs
    exact ⟨_,⟨g,hg,w,hn,hw,rfl⟩,hwit (w.map e) hex⟩
  · apply Set.Subset.antisymm
    · intro x hx
      have ez : z ∈ extend (imageHull S I e) z := inGen (Set.mem_insert _ _)
      have et : e x ∈ imageHull S I e :=
        ⟨_,hp 0,[x],by simp,inCons.mpr ⟨hx,inNil _⟩,rfl⟩
      exact (ht _ (idealGen _) ez).1 x (inGen (Set.mem_insert_of_mem _ et))
    · exact fun _ hx => hx I hId (Set.insert_subset hz sub)

theorem underRegular (hr : Regular) : Coincide Ideal := by
  obtain ⟨z,hz⟩ := representation hr
  intro p q
  refine ⟨fun h => ⟨z,?_⟩,coneOne p q⟩
  intro I hc hi hz'
  obtain ⟨M,hm,he,rfl⟩ := hz I hc hi hz'
  exact h M hm he z

end OMA.S_mo_445856

namespace OMA.S_mo_445856

theorem cutTake (n : ℕ) {k : ℕ} {w v : Args} (h : cut k w = cut k v) :
    cut k (w.take n) = cut k (v.take n) := by
  simpa only [cut,List.map_take] using congrArg (List.take n) h

theorem denseTake {D : Set Args} (hd : DenseTest D) (n : ℕ) :
    DenseTest {v | v.take n ∈ D} := by
  intro v k
  obtain ⟨w,l,hw,hl⟩ := hd (v.take n) k
  have he : (w ++ v.drop n).take n = w := by
    have h := cutLength hw
    rw [List.length_take] at h
    rcases le_total n v.length with hn|hn
    · rw [min_eq_left hn] at h
      rw [List.take_append_of_le_length h.ge]
      conv => lhs; rw [← h,List.take_length]
    · rw [min_eq_right hn] at h
      rw [List.drop_eq_nil_of_le hn,List.append_nil,List.take_of_length_le (h.trans_le hn)]
  refine ⟨w ++ v.drop n,l,?_,?_⟩
  · change List.map _ _ = _
    rw [List.map_append,show w.map (seg k) = _ from hw]
    simp [cut]
  · intro u hu
    apply hl
    rw [← he]
    exact cutTake n hu

theorem manyTake {P : Args → Prop} (hp : Many P) (n : ℕ) :
    Many (fun v => P (v.take n)) := by
  obtain ⟨ds,hc,hd,h⟩ := hp
  refine ⟨_,hc.image (fun D => {v : Args | v.take n ∈ D}),?_,?_⟩
  · rintro _ ⟨D,hD,rfl⟩
    exact denseTake (hd D hD) n
  · exact fun v hv => h _ (fun D hD => hv _ ⟨D,hD,rfl⟩)

theorem smoothTake {f : NameFn} (hf : Smooth f) (n : ℕ) :
    Smooth (fun v => f (v.take n)) := by
  obtain ⟨P,hp,h⟩ := hf
  refine ⟨_,manyTake hp n,?_⟩
  intro v hv i
  obtain ⟨k,hk⟩ := h _ hv i
  exact ⟨k,fun w hw e => hk _ hw (cutTake n e)⟩

theorem smoothConst (x : Tape) : Smooth (fun _ => x) :=
  ⟨_,manyTrue,fun _ _ _ => ⟨0,fun _ _ _ => rfl⟩⟩

theorem smoothProj (j : ℕ) : Smooth (proj j) := by
  refine ⟨_,manyTrue,fun v _ i => ⟨i+1,?_⟩⟩
  intro w _ h
  have eq := congrArg (fun t => t[j]?) h
  simp only [cut,List.getElem?_map] at eq
  refine (segEq (n := i+1)).mp ?_ i (Nat.lt_succ_self _)
  unfold proj
  cases a : w[j]? <;> cases b : v[j]? <;> simp_all only [Option.map_none,Option.map_some,
    Option.getD_none,Option.getD_some,Option.some.injEq,reduceCtorEq]

/-- Open bit tests on a comeager subspace give Baire measurable maps.
Avoid, for each bit, the boundary of its positive test. -/
theorem smoothOpen {f : NameFn} {P : Args → Prop} (hp : Many P)
    (h : ∀ v, P v → ∀ i, f v i = true → ∃ k, ∀ w, P w → cut k w = cut k v → f w i = true) :
    Smooth f := by
  classical
  let D := fun (i : ℕ) => {v : Args | ∃ k b, ∀ w, P w → cut k w = cut k v → f w i = b}
  have hd (i) : DenseTest (D i) := by
    intro v k
    by_cases ht : ∃ w, P w ∧ cut k w = cut k v ∧ f w i = true
    · obtain ⟨w,hw,e,hw'⟩ := ht
      obtain ⟨l,hl⟩ := h w hw i hw'
      exact ⟨w,l,e,fun u hu => ⟨l,true,fun z hz ez => hl z hz (ez.trans hu)⟩⟩
    · refine ⟨v,k,rfl,fun u hu => ⟨k,false,?_⟩⟩
      intro w hw e
      exact Bool.eq_false_iff.mpr (fun t => ht ⟨w,hw,e.trans hu,t⟩)
  have hd' : Many (fun v => ∀ i, v ∈ D i) := manyAll (P := fun i v => v ∈ D i)
    (fun i => manyDense (hd i))
  refine ⟨_,hp.both hd',?_⟩
  intro v hv i
  obtain ⟨k,b,hb⟩ := hv.2 i
  exact ⟨k,fun w hw e => (hb w hw.1 e).trans (hb v hv.1 rfl).symm⟩

theorem smoothCalc (e : Program) {z : NameFn} {fs : List NameFn}
    (hz : Smooth z) (hf : ∀ f ∈ fs, Smooth f) :
    Smooth (fun v => result e (z v) (atArgs fs v)) := by
  obtain ⟨P,hp,hg⟩ := commonGood (List.finite_toSet (z::fs)).countable (by simpa using And.intro hz hf)
  have hz' : LocalOn P z := hg _ (by simp)
  have hf' : ∀ f ∈ fs, LocalOn P f := fun f h => hg f (List.mem_cons_of_mem _ h)
  apply smoothOpen hp
  intro v hv i ht
  rw [resultTrue,report] at ht
  simp only [resultTrue,report]
  split at ht
  next he =>
    simp only [if_pos he]
    obtain ⟨n,hn⟩ := ht
    obtain ⟨k,hk⟩ := localArgs hf' hv n
    obtain ⟨l,hl⟩ := hz' v hv (Encodable.encode (e.2,i,true,cut n (atArgs fs v)))
    refine ⟨max k l,fun w hw eq => ⟨n,?_⟩⟩
    rw [hk w hw (cutMono (le_max_left _ _) eq),hl w hw (cutMono (le_max_right _ _) eq)]
    exact hn
  next he =>
    simp only [if_neg he]
    obtain ⟨n,t,hn⟩ := ht
    obtain ⟨k,hk⟩ := localArgs (fs := z::fs) (by simpa using And.intro hz' hf') hv n
    refine ⟨k,fun w hw eq => ⟨n,t,?_⟩⟩
    have h : cut n (z w :: atArgs fs w) = cut n (z v :: atArgs fs v) := hk w hw eq
    rwa [h]

end OMA.S_mo_445856

namespace OMA.S_mo_445856

abbrev Challenge := NameFn → NameFn → NameFn

def pool (S : Set NameFn) (v : Args) : Set Tape := (fun f => f v) '' S

noncomputable def nameOp (H : Challenge) : ℕ ⊕ Program ⊕ Unit → List NameFn → NameFn
  | .inl n, f::_ => fun v => f (v.take n)
  | .inr (.inl e), f::fs => fun v => result e (f v) (atArgs fs v)
  | .inr (.inr _), f::g::_ => H f g
  | _, _ => proj 0

theorem nameOpGood {H : Challenge}
    (hh : ∀ f g, Smooth f → Smooth g → Smooth (H f g)) :
    ∀ i v, (∀ x ∈ v, Smooth x) → Smooth (nameOp H i v) := by
  rintro (n | e | u) (_ | ⟨f,fs⟩) h
  · exact smoothProj _
  · exact smoothTake (h f (by simp)) _
  · exact smoothProj _
  · exact smoothCalc e (h f (by simp)) (fun g hg => h g (List.mem_cons_of_mem _ hg))
  · exact smoothProj _
  · cases fs with
    | nil => exact smoothProj _
    | cons g gs => exact hh f g (h f (by simp)) (h g (by simp))

structure Pools (S : Set NameFn) (z : Tape) (H : Challenge) : Prop where
  small : S.Countable
  good : ∀ f ∈ S, Smooth f
  step : ∀ f ∈ S, ∀ g ∈ S, H f g ∈ S
  ideal : ∀ v, Ideal (pool S v)
  seed : ∀ v, z ∈ pool S v
  points : ∀ v, inSet v (pool S v)
  grow : ∀ v w, pool S v ⊆ pool S (v ++ w)

theorem makePools (z : Tape) {H : Challenge}
    (hh : ∀ f g, Smooth f → Smooth g → Smooth (H f g)) :
    ∃ S, Pools S z H := by
  let B := fun (b : Bool) (_ : Args) => blank b
  let seeds := insert (fun _ : Args => z) (Set.range B ∪ Set.range proj)
  have hc : seeds.Countable :=
    ((Set.countable_range B).union (Set.countable_range proj)).insert _
  have hp : ∀ f ∈ seeds, Smooth f := by
    rintro _ (rfl | ⟨b,rfl⟩ | ⟨i,rfl⟩)
    · exact smoothConst _
    · exact smoothConst _
    · exact smoothProj _
  obtain ⟨S,hs,hi,hg,hf⟩ := countableClosure Smooth seeds hc hp (nameOp H) (nameOpGood hh)
  refine ⟨S,hs,hg,?_,?_,?_,?_,?_⟩
  · intro f h1 g h2
    exact hf (.inr (.inr ())) [f,g] (inCons.mpr ⟨h1,inCons.mpr ⟨h2,inNil _⟩⟩)
  · intro v
    refine ⟨fun b => ⟨B b,hi (Or.inr (Or.inl ⟨b,rfl⟩)),rfl⟩,?_⟩
    rintro e _ ⟨f,h1,rfl⟩ u hu _
    obtain ⟨fs,hfs,rfl⟩ := liftList (p := fun a : NameFn => a ∈ S)
      (f := fun a => a v) (v := u) hu
    exact ⟨_,hf (.inr (.inl e)) (f::fs) (inCons.mpr ⟨h1,hfs⟩),rfl⟩
  · exact fun _ => ⟨_,hi (Set.mem_insert _ _),rfl⟩
  · intro v x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    refine ⟨proj i.val,hi (Or.inr (Or.inr ⟨_,rfl⟩)),?_⟩
    change proj i.val v = v.get i
    rw [proj,List.getElem?_eq_getElem i.isLt]
    rfl
  · rintro v w _ ⟨f,h1,rfl⟩
    refine ⟨_,hf (.inl v.length) [f] (inCons.mpr ⟨h1,inNil _⟩),?_⟩
    change f ((v ++ w).take v.length) = _
    rw [List.take_left]

theorem poolSmall {S : Set NameFn} (hs : S.Countable) (v) : (pool S v).Countable :=
  hs.image _

def Covered (Q : Ar) (H : Challenge) (S : Set NameFn) (C : Set Tape) (v : Args) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, check Q (f v) (g v) (H f g v) → f v ∈ C

theorem thinPools {Q : Ar} (h : ∀ f g : NameFn, Smooth f → Smooth g →
    ∃ t : NameFn, Smooth t ∧ ∃ C : Set Tape, C.Countable ∧
      Many (fun v => check Q (f v) (g v) (t v) → f v ∈ C)) (z : Tape) :
    ∃ S H C, Pools S z H ∧ C.Countable ∧ Many (Covered Q H S C) := by
  classical
  have ex : ∀ f g : NameFn, ∃ (t : NameFn) (C : Set Tape), Smooth f → Smooth g →
      Smooth t ∧ C.Countable ∧ Many (fun v => check Q (f v) (g v) (t v) → f v ∈ C) := by
    intro f g
    by_cases hp : Smooth f ∧ Smooth g
    · obtain ⟨t,ht,C,hc,hm⟩ := h _ _ hp.1 hp.2
      exact ⟨t,C,fun _ _ => ⟨ht,hc,hm⟩⟩
    · exact ⟨f,∅,fun hf hg => (hp ⟨hf,hg⟩).elim⟩
  choose H B hb using ex
  obtain ⟨S,hs⟩ := makePools z (H := H) (fun f g hf hg => (hb f g hf hg).1)
  let C := ⋃ f ∈ S, ⋃ g ∈ S, B f g
  have part (f) (hf : f ∈ S) (g) (hg : g ∈ S) := (hb f g (hs.good f hf) (hs.good g hg)).2
  refine ⟨S,H,C,hs,hs.small.biUnion (fun f hf => hs.small.biUnion
    (fun g hg => (part f hf g hg).1)),?_⟩
  unfold Covered
  apply manyOn hs.small
  intro f hf
  apply manyOn hs.small
  intro g hg
  exact (part f hf g hg).2.imp (fun v ht ha => Set.mem_iUnion₂.mpr
    ⟨f,hf,Set.mem_iUnion₂.mpr ⟨g,hg,ht ha⟩⟩)

end OMA.S_mo_445856

namespace OMA.S_mo_445856

theorem outside {A : Set Tape} (hc : A.Countable) : ∃ x, x ∉ A := by
  obtain ⟨f,hf⟩ := (hc.insert (blank false)).exists_eq_range (Set.insert_nonempty _ _)
  let y : Tape := fun j => !(f j j)
  refine ⟨y,fun hy => ?_⟩
  have hm : y ∈ Set.range f := hf ▸ Set.mem_insert_of_mem (blank false) hy
  obtain ⟨i,hi⟩ := hm
  exact (Bool.not_eq_self _).mp (congrFun hi.symm i)

theorem idealUnion {s : ℕ → Set Tape} (hm : Monotone s) (hi : ∀ n, Ideal (s n)) :
    Ideal (⋃ n, s n) := by
  refine ⟨fun b => Set.mem_iUnion.mpr ⟨0,(hi 0).1 b⟩,?_⟩
  intro e z hz v hv ht
  obtain ⟨n,hn⟩ := commonStage hm (inCons.mpr ⟨hz,hv⟩)
  obtain ⟨hnz,hnv⟩ := inCons.mp hn
  exact Set.mem_iUnion.mpr ⟨n,(hi n).2 e z hnz v hnv ht⟩

theorem smallCert {S : Set NameFn} {z : Tape} {H : Challenge} {C : Set Tape} {Q : Ar}
    (hs : Pools S z H) (v : ℕ → Args) (hm : Monotone (fun n => pool S (v n)))
    (hc : ∀ n, Covered Q H S C (v n)) : cert Q (⋃ n, pool S (v n)) ⊆ C := by
  rintro y ⟨hy,b,hb,hw⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨f,hf,rfl⟩ := hm (le_max_left i j) hi
  obtain ⟨g,hg,rfl⟩ := hm (le_max_right i j) hj
  apply hc (max i j) f hf g hg
  exact hw _ (Set.mem_iUnion.mpr ⟨max i j,_,hs.step f hf g hg,rfl⟩)

/-- At each stage choose a branch escaping everything obtainable from
that stage together with all possible certified reals. -/
theorem escape {S : Set NameFn} {z : Tape} {H : Challenge} {C : Set Tape} {Q : Ar}
    (hs : Pools S z H) (hc : C.Countable) (hd : Many (Covered Q H S C)) :
    ∃ I : Set Tape, I.Countable ∧ Ideal I ∧ z ∈ I ∧ ¬ sat (.span Q) I [] [] := by
  obtain ⟨e,he,hp⟩ := perfect hd
  have fresh (u : Args) : ∃ x, x ∉ u ∧ e x ∉ gen (pool S (u.map e) ∪ C) := by
    have ht := countGen ((poolSmall hs.small (u.map e)).union hc)
    obtain ⟨x,hx⟩ := outside ((List.finite_toSet u).countable.union (ht.preimage he.inj))
    exact ⟨x,fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  choose a ha hb using fresh
  let u : ℕ → Args := Nat.rec [] (fun _ w => w ++ [a w])
  have hu (n) : (u n).Nodup := by
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      change (u n ++ [a (u n)]).Nodup
      rw [← List.concat_eq_append]
      exact List.Nodup.concat (ha _) ih
  let v := fun n => (u n).map e
  let s := fun n => pool S (v n)
  have step (n) : v (n+1) = v n ++ [e (a (u n))] := by
    change (u n ++ [a (u n)]).map e = _
    exact List.map_append
  have hm : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    change pool S (v n) ⊆ pool S (v (n+1))
    rw [step]
    exact hs.grow _ _
  let I := ⋃ n, s n
  have low : cert Q I ⊆ C := smallCert hs v hm (fun n => hp (u n) (hu n))
  refine ⟨I,Set.countable_iUnion (fun n => poolSmall hs.small (v n)),
    idealUnion hm (fun n => hs.ideal (v n)),Set.mem_iUnion.mpr ⟨0,hs.seed _⟩,?_⟩
  rw [sat]
  rintro ⟨_,r,hr,all⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hr
  have next : e (a (u n)) ∈ I := by
    apply Set.mem_iUnion.mpr
    exact ⟨n+1,hs.points (v (n+1)) _ (by simp [step])⟩
  apply hb (u n)
  intro J hj sub
  apply all next J hj
  rintro y (rfl|hy)
  · exact sub (Or.inl hn)
  · exact sub (Or.inr (low hy))

theorem underSparse (h : Sparse) : ¬ Coincide Ideal := by
  obtain ⟨Q,ht,hh⟩ := h
  intro same
  obtain ⟨z,hz⟩ := (same _ _).mp (spanOne Q ht)
  obtain ⟨S,H,C,hs,hc,hd⟩ := thinPools hh z
  obtain ⟨I,hi,hi',hm,hn⟩ := escape hs hc hd
  exact hn (hz I hi hi' hm (trueAt I))

end OMA.S_mo_445856

open OMA.S_mo_445856

theorem OMA.solution : type_of% @OMA.S_mo_445856.main := by
  exact ⟨unrestricted,coneOne,underRegular,underSparse⟩
