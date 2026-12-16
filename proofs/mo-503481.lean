import OMAStatements.S_mo_503481
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Order

/-!
# Implicit definition over quantifier-free logic

The first stage supplies all finite pair tests through a universal
cylinder mode. At the second stage singleton marker queries encode
the least real witnessing disagreement with a prescribed family.
The last stage diagonalizes against all earlier quantifiers on one
fixed base by testing equality with individual families.
-/

namespace OMA.S_mo_503481

abbrev Row (X : Type) := X → X → Prop
abbrev Table (X : Type) := (Fin 5 → X) → Prop
abbrev Bits := Set ℕ
abbrev Families := Set Bits

variable {X : Type}

def HasSize (U : X → Prop) (n : ℕ) : Prop :=
  Nonempty ({x // U x} ≃ Fin n)

def PairTest (P : ℕ → ℕ → Prop) (U V : X → Prop) : Prop :=
  ∃ n m, HasSize U n ∧ HasSize V m ∧ P n m

def color (a b c : Bool) (v : Fin 5 → X) : Prop :=
  (v 2 = v 0 ↔ a = true) ∧ (v 3 = v 0 ↔ b = true) ∧ (v 4 = v 0 ↔ c = true)

def slot (a b c : Bool) (R : Table X) (x y : X) : Prop :=
  ∃ v, v 0 = x ∧ v 1 = y ∧ color a b c v ∧ R v

def pack (A B : Row X) (U : X → Prop) (v : Fin 5 → X) : Prop :=
  color false false true v ∨
  (color false true false v ∧ A (v 0) (v 1)) ∨
  (color false true true v ∧ B (v 0) (v 1)) ∨
  (color true false false v ∧ U (v 0))

def leftSlot := @slot X false true false
def rightSlot := @slot X false true true
def singleSlot (R : Table X) (x : X) := slot true false false R x x

def mode (R : Table X) : Prop :=
  (∀ x y, ¬slot false false false R x y) ∧ (∀ x y, slot false false true R x y)

def pairRun (P : ℕ → ℕ → Prop) (X : Type) (R : Table X) : Prop :=
  Nonempty X ∧ ((∀ v, R v) ∨ (mode R ∧
    PairTest P (fun x => leftSlot R x x) (fun x => rightSlot R x x)))

end OMA.S_mo_503481

namespace OMA.S_mo_503481

def Valid {X : Type} (A B : Row X) : Prop :=
  (∃ x, HasSize (A x) 0) ∧
  (∀ x, ∃ y, PairTest (fun n m => m = n+1) (A x) (A y)) ∧
  (∀ z x y, PairTest (fun n m => n=m) (A x) (A y) → (B z x ↔ B z y))

def code {X : Type} (A : Row X) (U : X → Prop) : Bits :=
  {n | ∃ x, HasSize (A x) n ∧ U x}

def family {X : Type} (A B : Row X) : Families :=
  Set.range (fun z => code A (B z))

lemma size_unique {X : Type} {U : X → Prop} {n m : ℕ}
    (h : HasSize U n) (k : HasSize U m) : n = m := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  simpa using Fintype.card_congr (e.symm.trans f)

end OMA.S_mo_503481

namespace OMA.S_mo_503481

abbrev Old (A : Quant → Prop) := ℕ → Option {q // A q}
abbrev ConditionSlot := (X : Type) → Table X → Prop
abbrev Condition := (X : Type) → (Table X → Prop) → Prop
abbrev Test (I : Type) := (X : Type) → Val X → (Table X → Prop) → (I → X) → Prop

def As5 (q : Quant) {X : Type} (D : Table X → Prop) : Prop :=
  ∃ h : q.arity = 5, ∀ R : Table X, q.run X (fun v => R (v ∘ Fin.cast h.symm)) ↔ D R

def Cyl : Condition :=
  fun X D => ∀ U : X → Prop, D (fun v => U (v 0)) ↔ ∀ x, U x

def AnyQ : Condition := fun _ _ => True

variable {A : Quant → Prop} {I J X : Type} {o : Old A} {H : Condition}
  {f g : Test I}

/-- The semantic map of a finite formula, allowing any renaming of variables. -/
def Formula (o : Old A) (H : Condition) (f : Test I) : Prop :=
  ∀ i : I → ℕ, ∃ p : Expr, ∀ (X : Type), Nonempty X → ∀ (M : Val X)
    (Q : Quant) (D : Table X → Prop), As5 Q D → H X D → ∀ σ : ℕ → X,
    denote M Q o p σ ↔ f X M D (σ ∘ i)

lemma Formula.eq (x y : I) : Formula o H (fun _ _ _ σ => σ x = σ y) :=
  fun i => ⟨.eq (i x) (i y), fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

lemma Formula.rel (k id : ℕ) (v : Fin k → I) :
    Formula o H (fun _ M _ σ => M.rel k id (σ ∘ v)) :=
  fun i => ⟨.rel k id (i ∘ v), fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

lemma Formula.neg (hf : Formula o H f) :
    Formula o H (fun X M D σ => ¬f X M D σ) := by
  intro i
  obtain ⟨p, hp⟩ := hf i
  exact ⟨.neg p, fun X h M Q D hq hh σ => not_congr (hp X h M Q D hq hh σ)⟩

lemma Formula.conj (hf : Formula o H f) (hg : Formula o H g) :
    Formula o H (fun X M D σ => f X M D σ ∧ g X M D σ) := by
  intro i
  obtain ⟨p, hp⟩ := hf i
  obtain ⟨q, hq⟩ := hg i
  exact ⟨.conj p q, fun X h M Q D ha hh σ =>
    and_congr (hp X h M Q D ha hh σ) (hq X h M Q D ha hh σ)⟩

lemma Formula.congr (hf : Formula o H f)
    (he : ∀ X, Nonempty X → ∀ M D, H X D → ∀ σ, f X M D σ ↔ g X M D σ) :
    Formula o H g := by
  intro i
  obtain ⟨p, hp⟩ := hf i
  exact ⟨p, fun X h M Q D ha hh σ => (hp X h M Q D ha hh σ).trans (he X h M D hh _)⟩

lemma Formula.disj (hf : Formula o H f) (hg : Formula o H g) :
    Formula o H (fun X M D σ => f X M D σ ∨ g X M D σ) :=
  (hf.neg.conj hg.neg).neg.congr (fun _ _ _ _ _ _ => by rw [← not_or, not_not])

lemma Formula.imp (hf : Formula o H f) (hg : Formula o H g) :
    Formula o H (fun X M D σ => f X M D σ → g X M D σ) :=
  (hf.conj hg.neg).neg.congr (fun _ _ _ _ _ _ => by simp)

lemma Formula.iff (hf : Formula o H f) (hg : Formula o H g) :
    Formula o H (fun X M D σ => f X M D σ ↔ g X M D σ) :=
  ((hf.imp hg).conj (hg.imp hf)).congr (fun _ _ _ _ _ _ => iff_iff_implies_and_implies.symm)

lemma Formula.sub (hf : Formula o H f) (v : I → J) :
    Formula o H (fun X M D σ => f X M D (σ ∘ v)) := fun i => hf (i ∘ v)

lemma Formula.truth : Formula o H (I := I) (fun _ _ _ _ => True) := by
  intro i
  exact ⟨.eq 0 0, fun _ _ _ _ _ _ _ _ => iff_true_intro rfl⟩

lemma Formula.finAll {n : ℕ} (f : Fin n → Test I) (hf : ∀ i, Formula o H (f i)) :
    Formula o H (I := I) (fun X M D σ => ∀ i, f i X M D σ) := by
  induction n with
  | zero => exact Formula.truth.congr (fun _ _ _ _ _ _ => ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩)
  | succ n ih =>
    exact ((hf 0).conj (ih (fun i => f i.succ) (fun i => hf i.succ))).congr
      (fun _ _ _ _ _ _ => by rw [Fin.forall_fin_succ])

def ext5 (σ : I → X) (v : Fin 5 → X) : Fin 5 ⊕ I → X := Sum.elim v σ

lemma bind5 (v : Fin 5 → X) (σ : ℕ → X) (i : I → ℕ) :
    bindEnv v σ ∘ (Sum.elim Fin.val (fun x => i x + 5) : Fin 5 ⊕ I → ℕ) =
      ext5 (σ ∘ i) v := by
  funext x
  cases x with
  | inl k => exact dif_pos k.isLt
  | inr j =>
    change bindEnv v σ (i j + 5) = σ (i j)
    rw [bindEnv, dif_neg (Nat.not_lt.mpr (Nat.le_add_left _ _)), Nat.add_sub_cancel]

lemma Formula.query {f : Test (Fin 5 ⊕ I)} (hf : Formula o H f) :
    Formula o H (I := I) (fun X M D σ => D (fun v => f X M D (ext5 σ v))) := by
  intro i
  obtain ⟨p, hp⟩ := hf (Sum.elim Fin.val (fun x => i x + 5))
  refine ⟨.new p, ?_⟩
  intro X h M Q D ha hh σ
  obtain ⟨e,he⟩ := ha
  simp only [denote]
  rw [← he]
  apply iff_of_eq
  congr 1
  funext v
  apply propext
  rw [hp X h M Q D ⟨e, he⟩ hh]
  cases Q with
  | mk n r u w =>
    change n = 5 at e
    subst n
    rw [bind5]
    rfl

def HasOld (o : Old A) (id : ℕ) (F : ConditionSlot) : Prop :=
  ∃ q, o id = some q ∧ ∀ X : Type, Nonempty X → As5 q.val (F X)

lemma Formula.oldQuery {f : Test (Fin 5 ⊕ I)} {id : ℕ} {F : ConditionSlot}
    (hf : Formula o H f) (ho : HasOld o id F) :
    Formula o H (I := I) (fun X M D σ => F X (fun v => f X M D (ext5 σ v))) := by
  intro i
  obtain ⟨p, hp⟩ := hf (Sum.elim Fin.val (fun x => i x + 5))
  refine ⟨.old id p, ?_⟩
  intro X h M Q D ha hh σ
  obtain ⟨⟨q,hq⟩, eq, hval⟩ := ho
  obtain ⟨e, he⟩ := hval X h
  rw [denote, eq]
  simp only [← he]
  apply iff_of_eq
  congr 1
  funext v
  apply propext
  rw [hp X h M Q D ha hh]
  cases q with
  | mk n r u w =>
    change n = 5 at e
    subst n
    rw [bind5]
    rfl

def CanAll (o : Old A) (H : Condition) : Prop :=
  (∀ X D, H X D → Cyl X D) ∨ ∃ id, HasOld o id (fun _ R => ∀ v, R v)

lemma canCyl (o : Old A) : CanAll o Cyl := Or.inl (fun _ _ h => h)

def ext1 (σ : I → X) (x : X) : Option I → X
  | none => x
  | some i => σ i

lemma Formula.all {f : Test (Option I)} (hf : Formula o H f) (hc : CanAll o H) :
    Formula o H (I := I) (fun X M D σ => ∀ x, f X M D (ext1 σ x)) := by
  let v : Option I → Fin 5 ⊕ I := fun i => match i with
    | none => Sum.inl 0
    | some j => Sum.inr j
  have he {X} (σ : I → X) (a : Fin 5 → X) : ext5 σ a ∘ v = ext1 σ (a 0) := by
    funext i
    cases i <;> rfl
  rcases hc with hc | ⟨id, ho⟩
  · apply ((hf.sub v).query).congr
    intro X h M D hd σ
    simp only [he]
    exact hc X D hd (fun x => f X M D (ext1 σ x))
  · apply ((hf.sub v).oldQuery ho).congr
    intro X h M D hd σ
    simp only [he]
    exact ⟨fun hv x => hv (fun _ => x), fun hx a => hx (a 0)⟩

lemma Formula.ex {f : Test (Option I)} (hf : Formula o H f) (hc : CanAll o H) :
    Formula o H (I := I) (fun X M D σ => ∃ x, f X M D (ext1 σ x)) :=
  (hf.neg.all hc).neg.congr (fun _ _ _ _ _ _ => by simp)

lemma slot_eqv (e : X ≃ X) (a b c : Bool) (R : Table X) (x y : X) :
    slot a b c (fun v => R (e ∘ v)) x y ↔ slot a b c R (e x) (e y) := by
  constructor
  · rintro ⟨v, rfl, rfl, hc, hr⟩
    exact ⟨e ∘ v, rfl, rfl, by simpa [color] using hc, hr⟩
  · rintro ⟨v, hx, hy, hc, hr⟩
    refine ⟨e.symm ∘ v, ?_, ?_, ?_, ?_⟩
    · simp [hx]
    · simp [hy]
    · simpa [color] using hc
    · simpa [Function.comp_def] using hr

end OMA.S_mo_503481

namespace OMA.S_mo_503481

variable {A : Quant → Prop} {I : Type} {o : Old A} {H : Condition}

lemma Formula.ex5 {f : Test (Fin 5 ⊕ I)} (hf : Formula o H f) (hc : CanAll o H) :
    Formula o H (I := I) (fun X M D σ => ∃ v, f X M D (ext5 σ v)) := by
  let g : Fin 5 ⊕ I → Option (Option (Option (Option (Option I)))) :=
    Sum.elim ![none, some none, some (some none), some (some (some none)),
      some (some (some (some none)))] (fun i => some (some (some (some (some i)))))
  have e {X : Type} (σ : I → X) (a b c d e : X) :
      ext1 (ext1 (ext1 (ext1 (ext1 σ a) b) c) d) e ∘ g = ext5 σ ![e,d,c,b,a] := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => rfl
  apply ((((((hf.sub g).ex hc).ex hc).ex hc).ex hc).ex hc).congr
  intro X _ M D _ σ
  simp only [e]
  constructor
  · rintro ⟨a,b,c,d,x,h⟩
    exact ⟨_, h⟩
  · rintro ⟨v,h⟩
    refine ⟨v 4,v 3,v 2,v 1,v 0,?_⟩
    have eq : ![v 0,v 1,v 2,v 3,v 4] = v := by
      funext i
      fin_cases i <;> rfl
    rwa [eq]

lemma color_form (a b c : Bool) (v : Fin 5 → I) :
    Formula o H (fun _ _ _ σ => color a b c (σ ∘ v)) := by
  have cst (t : Bool) : Formula o H (I := I) (fun _ _ _ _ => t = true) := by
    cases t
    · exact Formula.truth.neg.congr (fun _ _ _ _ _ _ => by simp)
    · exact Formula.truth.congr (fun _ _ _ _ _ _ => by simp)
  exact ((Formula.eq (v 2) (v 0)).iff (cst a)).conj
    (((Formula.eq (v 3) (v 0)).iff (cst b)).conj
      ((Formula.eq (v 4) (v 0)).iff (cst c)))

lemma slot_form (hc : CanAll o H) (a b c : Bool) (id : ℕ) (x y : I) :
    Formula o H (fun _ M _ σ => slot a b c (M.rel 5 id) (σ x) (σ y)) := by
  let p : Fin 5 → Fin 5 ⊕ I := Sum.inl
  exact ((Formula.eq (p 0) (Sum.inr x)).conj
    ((Formula.eq (p 1) (Sum.inr y)).conj
      ((color_form a b c p).conj (Formula.rel 5 id p)))).ex5 hc

/-- A single expression suffices for all candidates satisfying a prior condition. -/
lemma Formula.as_law {f : Test ℕ} (hf : Formula o H f) :
    ∃ p : Law A, ∀ (Q : Quant) (D : ConditionSlot),
      (∀ X, Nonempty X → As5 Q (D X)) → (∀ X, Nonempty X → H X (D X)) →
      (taut p Q ↔ ∀ X, Nonempty X → ∀ M σ, f X M (D X) σ) := by
  obtain ⟨p,hp⟩ := hf id
  refine ⟨(p,o), ?_⟩
  intro Q D hD hH
  exact forall_congr' fun X => forall_congr' fun hx =>
    forall_congr' fun M => forall_congr' fun σ => hp X hx M Q _ (hD X hx) (hH X hx) σ

end OMA.S_mo_503481

namespace OMA.S_mo_503481

private abbrev Blank : Quant → Prop := fun _ => False

/-- A set of axioms witnessing uniqueness is recovered up to its consequences
by asking which individual laws are tautologies. -/
private theorem detected {A : Quant → Prop} {q q' : Quant} (h : Step A q)
    (arity : q'.arity = q.arity)
    (more : ∀ p : Law A, taut p q → taut p q') : q = q' := by
  obtain ⟨Φ,hΦ⟩ := h
  have sat := (hΦ q rfl).mpr rfl
  exact ((hΦ q' arity).mp (fun p hp => more p (sat p hp))).symm

private theorem blank_count : Countable (Law Blank) := by
  have only (x : Option {q // Blank q}) : x = none := by
    cases x with
    | none => rfl
    | some q => exact False.elim q.property
  have inj : Function.Injective (fun p : Law Blank => p.1) := by
    rintro ⟨p,f⟩ ⟨q,g⟩ eq
    exact Prod.ext eq (funext fun i => (only (f i)).trans (only (g i)).symm)
  exact inj.countable

private theorem one_bound : ∃ f : {q // One q} → Set ℕ, Function.Injective f := by
  have : Countable (Law Blank) := blank_count
  obtain ⟨index,hindex⟩ := Countable.exists_injective_nat (ℕ ⊕ Law Blank)
  let record : {q // One q} → Set (ℕ ⊕ Law Blank) := fun (q : {q // One q}) =>
    (Sum.elim (fun n => q.val.arity = n) (fun p => taut p q.val) : Set (ℕ ⊕ Law Blank))
  refine ⟨fun q => index '' record q, ?_⟩
  intro q r he
  have ee := Set.image_injective.mpr hindex he
  apply Subtype.ext
  apply detected q.property
  · change Sum.inl q.val.arity ∈ record r
    rw [← ee]
    exact rfl
  · intro p hp
    change Sum.inr p ∈ record r
    rw [← ee]
    exact hp

private abbrev Tests := (ℕ ⊕ Law Blank) ⊕ Law One

private def recordBoth (q : Quant) : Set Tests :=
  Sum.elim (Sum.elim (fun n => q.arity = n) (fun p => taut p q)) (fun p => taut p q)

private theorem record_inj :
    Function.Injective (fun q : {q // One q ∨ Two q} => recordBoth q.val) := by
  intro q r eq
  change recordBoth q.val = recordBoth r.val at eq
  have ar : r.val.arity = q.val.arity := by
    change Sum.inl (Sum.inl q.val.arity) ∈ recordBoth r.val
    rw [← eq]
    exact rfl
  apply Subtype.ext
  rcases q.property with h | h
  · apply detected h ar
    intro p hp
    change Sum.inl (Sum.inr p) ∈ recordBoth r.val
    rw [← eq]
    exact hp
  · apply detected h ar
    intro p hp
    change Sum.inr p ∈ recordBoth r.val
    rw [← eq]
    exact hp

/-- A present symbol is marked at none, and its code is read at
the positions some n. This also distinguishes an empty code from
an absent symbol. -/
private def stamp (f : {q // One q} → Set ℕ) :
    Option {q // One q} → Set (Option ℕ)
  | none => ∅
  | some a => fun t => match t with
    | none => True
    | some n => n ∈ f a

private theorem stamp_inj {f : {q // One q} → Set ℕ} (hf : Function.Injective f) :
    Function.Injective (stamp f) := by
  rintro (_|x) (_|y) he
  · rfl
  · exact False.elim (show none ∈ stamp f none from he.symm ▸ (show none ∈ stamp f (some y) from trivial))
  · exact False.elim (show none ∈ stamp f none from he ▸ (show none ∈ stamp f (some x) from trivial))
  · apply congrArg some
    apply hf
    ext n
    change some n ∈ stamp f (some x) ↔ some n ∈ stamp f (some y)
    rw [he]

private abbrev UpperBits := (ℕ ⊕ Law Blank) ⊕ (Expr ⊕ (ℕ × Option ℕ))

private def encodeTest (f : {q // One q} → Set ℕ) : Tests → Set UpperBits
  | .inl z => {Sum.inl z}
  | .inr p => Sum.elim (fun _ => False)
      (Sum.elim (fun e => e = p.1) (fun s => s.2 ∈ stamp f (p.2 s.1)))

private theorem encode_inj {f : {q // One q} → Set ℕ} (hf : Function.Injective f) :
    Function.Injective (encodeTest f) := by
  rintro (x|p) (y|q) he
  · exact congrArg Sum.inl (Sum.inl.inj (Set.singleton_injective he))
  · have h : Sum.inl x ∈ encodeTest f (.inr q) := by rw [← he];exact rfl
    exact False.elim h
  · have h : Sum.inl y ∈ encodeTest f (.inr p) := by rw [he];exact rfl
    exact False.elim h
  · apply congrArg Sum.inr
    apply Prod.ext
    · change Sum.inr (Sum.inl p.1) ∈ encodeTest f (.inr q)
      rw [← he]
      exact rfl
    · funext i
      apply stamp_inj hf
      ext j
      change Sum.inr (Sum.inr (i,j)) ∈ encodeTest f (.inr p) ↔
        Sum.inr (Sum.inr (i,j)) ∈ encodeTest f (.inr q)
      rw [he]

theorem upper : ∃ f : {q // One q ∨ Two q} → Set (Set ℕ), Function.Injective f := by
  have : Countable (Law Blank) := blank_count
  obtain ⟨index,hindex⟩ := Countable.exists_injective_nat UpperBits
  obtain ⟨f,hf⟩ := one_bound
  have inj := (Set.image_injective.mpr hindex).comp (encode_inj hf)
  exact ⟨_, (Set.image_injective.mpr inj).comp record_inj⟩

end OMA.S_mo_503481

namespace OMA.S_mo_503481

private abbrev Base := ℕ × Bits

private def sizes : Row Base := fun x y => y.1 < x.1 ∧ y.2 = ∅

private theorem sizes_card (x : Base) : HasSize (sizes x) x.1 := by
  refine ⟨⟨fun y => ⟨y.val.1,y.property.1⟩,
    fun n => ⟨(n.val,∅),n.isLt,rfl⟩, ?_, ?_⟩⟩
  · intro y
    exact Subtype.ext (Prod.ext rfl y.property.2.symm)
  · intro n
    rfl

/-- In the second coordinate of a point write its real, redirecting
points outside the requested family to one fixed member. -/
private theorem represent (S : Families) (h : S.Nonempty) :
    ∃ B : Row Base, Valid sizes B ∧ family sizes B = S := by
  classical
  obtain ⟨s,hs⟩ := h
  let value := fun z : Base => if z.2 ∈ S then z.2 else s
  let B : Row Base := fun z x => x.1 ∈ value z
  have encoded (z : Base) : code sizes (B z) = value z := by
    ext n
    constructor
    · rintro ⟨x,hx,hb⟩
      rw [size_unique hx (sizes_card x)]
      exact hb
    · intro hn
      exact ⟨(n,∅),sizes_card _,hn⟩
  refine ⟨B,⟨⟨(0,∅),sizes_card _⟩,?_,?_⟩,?_⟩
  · intro x
    exact ⟨(x.1+1,∅),_,_,sizes_card x,sizes_card _,rfl⟩
  · rintro z x y ⟨n,m,hx,hy,eq⟩
    have e : x.1 = y.1 :=
      (size_unique (sizes_card x) hx).trans (eq.trans (size_unique hy (sizes_card y)))
    change x.1 ∈ value z ↔ y.1 ∈ value z
    rw [e]
  · ext t
    constructor
    · rintro ⟨z,rfl⟩
      change code sizes (B z) ∈ S
      rw [encoded]
      unfold value
      split
      · assumption
      · exact hs
    · intro ht
      exact ⟨(0,t), by change code sizes (B (0,t)) = t; rw [encoded];exact if_pos ht⟩

/-- Add a marker to every real, leaving the empty real available
to guarantee that every encoded family is nonempty. -/
private def marked (s : Bits) : Bits :=
  {n | n = 0 ∨ ∃ i ∈ s, i+1 = n}

private def expand (S : Families) : Families := insert ∅ (marked '' S)

private theorem expand_inj : Function.Injective expand := by
  have mark_inj : Function.Injective marked := by
    intro s t e
    ext n
    have h : n+1 ∈ marked s ↔ n+1 ∈ marked t := by rw [e]
    simpa [marked] using h
  have occurs (s : Bits) (S : Families) : marked s ∈ expand S ↔ s ∈ S := by
    constructor
    · rintro (e|⟨t,ht,eq⟩)
      · have h : 0 ∈ marked s := Or.inl rfl
        rw [e] at h
        exact False.elim h
      · exact mark_inj eq ▸ ht
    · exact fun hs => Or.inr ⟨s,hs,rfl⟩
  intro S T e
  ext s
  rw [← occurs s S,← occurs s T,e]

theorem diagonal
    (h : ∀ F : Set Families, ∃ q : Quant, Three q ∧ ∃ e : q.arity = 5,
      ∀ X (A B : Row X), Valid A B →
        (q.run X (fun v => pack A B (fun _ => False) (v ∘ Fin.cast e.symm)) ↔
          family A B ∈ F)) :
    ∃ q : Quant, Three q ∧ ¬ (One q ∨ Two q) := by
  classical
  obtain ⟨f,hf⟩ := upper
  let W := {q // One q ∨ Two q}
  have re (w : W) := represent (expand (f w)) ⟨∅,Set.mem_insert _ _⟩
  choose B good matchB using re
  let accepts := fun w : W => ∃ e : w.val.arity = 5, w.val.run Base
    (fun v => pack sizes (B w) (fun _ => False) (v ∘ Fin.cast e.symm))
  let F : Set Families := {S | ∃ w : W, expand (f w) = S ∧ ¬ accepts w}
  obtain ⟨q,hq,e,test⟩ := h F
  refine ⟨q,hq,?_⟩
  intro early
  let w : W := ⟨q,early⟩
  have ans : accepts w ↔ expand (f w) ∈ F := by
    rw [← matchB w]
    have t := test Base sizes (B w) (good w)
    exact ⟨fun ⟨_,hp⟩ => t.mp hp, fun hp => ⟨e,t.mpr hp⟩⟩
  have neg : ¬accepts w := by
    intro yes
    obtain ⟨u,eq,no⟩ := ans.mp yes
    exact no ((hf (expand_inj eq)).symm ▸ yes)
  exact neg (ans.mpr ⟨w,rfl,neg⟩)

end OMA.S_mo_503481

namespace OMA.S_mo_503481
variable {X : Type}

private lemma color_exists [Nontrivial X] (x y : X) (a b c : Bool) :
    ∃ v, v 0 = x ∧ v 1 = y ∧ color a b c v := by
  obtain ⟨z,hz⟩ := exists_ne x
  let t : Bool → X := fun i => if i then x else z
  have bit (i : Bool) : t i = x ↔ i = true := by cases i <;> simp [t,hz]
  exact ⟨![x,y,t a,t b,t c],rfl,rfl,bit a,bit b,bit c⟩

private lemma unpack_slot [Nontrivial X] (A B : Row X) (U : X → Prop)
    (a b c : Bool) (x y : X) :
    slot a b c (pack A B U) x y ↔
      (a = false ∧ b = false ∧ c = true) ∨
      ((a = false ∧ b = true ∧ c = false) ∧ A x y) ∨
      ((a = false ∧ b = true ∧ c = true) ∧ B x y) ∨
      ((a = true ∧ b = false ∧ c = false) ∧ U x) := by
  have same (t u : Bool) : (t = true ↔ u = true) ↔ t = u := by
    cases t <;> cases u <;> simp
  constructor
  · rintro ⟨v,rfl,rfl,⟨h₁,h₂,h₃⟩,hp⟩
    simpa only [pack,color,h₁,h₂,h₃,same,iff_true] using hp
  · intro h
    obtain ⟨v,rfl,rfl,hc⟩ := color_exists x y a b c
    exact ⟨v,rfl,rfl,hc,by simpa only [pack,color,hc.1,hc.2.1,hc.2.2,same,iff_true] using h⟩

lemma packLeft [Nontrivial X] (A B : Row X) (U : X → Prop) :
    leftSlot (pack A B U) = A := by
  funext x y
  simp [leftSlot,unpack_slot]

lemma packRight [Nontrivial X] (A B : Row X) (U : X → Prop) :
    rightSlot (pack A B U) = B := by
  funext x y
  simp [rightSlot,unpack_slot]

lemma packSingle [Nontrivial X] (A B : Row X) (U : X → Prop) :
    singleSlot (pack A B U) = U := by
  funext x
  simp [singleSlot,unpack_slot]

lemma packMode [Nontrivial X] (A B : Row X) (U : X → Prop) :
    mode (pack A B U) := by
  simp [mode,unpack_slot]

lemma packPair [Nontrivial X] (P : ℕ → ℕ → Prop) (U V : X → Prop) :
    pairRun P X (pack (fun x _ => U x) (fun x _ => V x) (fun _ => False)) ↔
      PairTest P U V := by
  let A : Row X := fun x _ => U x
  let B : Row X := fun x _ => V x
  have hm := packMode A B (fun _ => False)
  unfold pairRun
  rw [packLeft,packRight]
  constructor
  · rintro ⟨_,hall|⟨_,h⟩⟩
    · obtain ⟨x⟩ := ‹Nontrivial X›.to_nonempty
      obtain ⟨v,h₀,h₁,hc⟩ := color_exists x x false false false
      exact False.elim (hm.1 x x ⟨v,h₀,h₁,hc,hall v⟩)
    · exact h
  · intro h
    exact ⟨inferInstance,Or.inr ⟨hm,h⟩⟩

lemma size_perm (e : X ≃ X) (U : X → Prop) (n : ℕ) :
    HasSize (fun x => U (e x)) n ↔ HasSize U n := by
  let f : {x // U (e x)} ≃ {x // U x} := Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  exact ⟨fun ⟨h⟩ => ⟨f.symm.trans h⟩, fun ⟨h⟩ => ⟨f.trans h⟩⟩

lemma pair_perm (e : X ≃ X) (P : ℕ → ℕ → Prop) (U V : X → Prop) :
    PairTest P (fun x => U (e x)) (fun x => V (e x)) ↔ PairTest P U V := by
  simp only [PairTest,size_perm]

private lemma pull_ex (e : X ≃ X) {P Q : X → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : (∃ x, P x) ↔ ∃ x, Q x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,(h x).mpr hy⟩

private lemma pull_all (e : X ≃ X) {P Q : X → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : (∀ x, P x) ↔ ∀ x, Q x := by
  constructor
  · intro hp y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (h x).mp (hp x)
  · exact fun hq x => (h x).mpr (hq _)

lemma valid_perm (e : X ≃ X) (A B : Row X) :
    Valid (fun x y => A (e x) (e y)) (fun x y => B (e x) (e y)) ↔ Valid A B := by
  simp only [Valid,size_perm,pair_perm]
  exact and_congr (pull_ex e fun _ => Iff.rfl)
    (and_congr (pull_all e fun _ => pull_ex e fun _ => Iff.rfl)
      (pull_all e fun _ => pull_all e fun _ => pull_all e fun _ => Iff.rfl))

lemma code_perm (e : X ≃ X) (A : Row X) (U : X → Prop) :
    code (fun x y => A (e x) (e y)) (fun x => U (e x)) = code A U := by
  ext n
  simp only [code,Set.mem_ofPred_eq,size_perm]
  exact pull_ex e fun _ => Iff.rfl

lemma family_perm (e : X ≃ X) (A B : Row X) :
    family (fun x y => A (e x) (e y)) (fun x y => B (e x) (e y)) = family A B := by
  ext s
  simp only [family,Set.mem_range,code_perm]
  exact pull_ex e fun _ => Iff.rfl

end OMA.S_mo_503481

namespace OMA.S_mo_503481
namespace PairLaws

variable {X : Type}

/-- Exact cardinality, certified by finitely many arbitrary parameters. -/
private def Enumerates {n : ℕ} (s : Fin n → X) (U : X → Prop) :=
  (∀ i j, s i = s j → i = j) ∧ ∀ x, U x ↔ ∃ i, s i = x

private theorem enumerates_iff (U : X → Prop) (n : ℕ) :
    (∃ s : Fin n → X, Enumerates s U) ↔ HasSize U n := by
  constructor
  · rintro ⟨s,h,hs⟩
    let f (i : Fin n) : Subtype U := ⟨s i,(hs _).mpr ⟨i,rfl⟩⟩
    have inj : Function.Injective f := fun i j e => h i j (congrArg Subtype.val e)
    have sur : Function.Surjective f := by
      intro x
      obtain ⟨i,hi⟩ := (hs x.val).mp x.property
      exact ⟨i,Subtype.ext hi⟩
    exact ⟨(Equiv.ofBijective f ⟨inj,sur⟩).symm⟩
  · rintro ⟨e⟩
    refine ⟨fun i => (e.symm i).val, fun _ _ he => e.symm.injective (Subtype.ext he),
      fun x => ⟨fun hx => ?_,?_⟩⟩
    · exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property

private theorem pairSizeUnique {n m : ℕ} {U : X → Prop} (h : HasSize U n)
    (k : HasSize U m) : n = m := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := k
  simpa only [Fintype.card_fin] using Fintype.card_congr (e.symm.trans f)

/-- A nonempty directed graph on a subset of U, with a source, no
dead ends and indegree at most one, certifies infinitude. -/
private def Endless (r : Row X) (U : X → Prop) :=
  (∀ x y, r x y → U x ∧ ∃ z, r y z) ∧
  (∀ x y z, r x z → r y z → x = y) ∧ (∃ x y, r x y ∧ ∀ z, ¬ r z x)

private theorem endless_iff (U : X → Prop) :
    (∃ r : Row X, Endless r U) ↔ ¬ ∃ n, HasSize U n := by
  constructor
  · rintro ⟨r,h,h1,x,y,hxy,h2⟩ ⟨n,⟨e⟩⟩
    let D := {a : X // ∃ b, r a b}
    let g : D → Subtype U := fun a =>
      ⟨a.val,by obtain ⟨b,hb⟩ := a.property; exact (h _ b hb).1⟩
    have gi : Function.Injective g := fun _ _ eq => Subtype.ext (congrArg (fun v : Subtype U => v.val) eq)
    let _ : Finite (Subtype U) := Finite.of_equiv _ e.symm
    let _ : Finite D := Finite.of_injective g gi
    let f : D → D := fun a => ⟨a.property.choose,(h _ _ a.property.choose_spec).2⟩
    have edge (a : D) : r a.val (f a).val := a.property.choose_spec
    have inj : Function.Injective f := by
      intro a b he
      exact Subtype.ext (h1 _ _ _ (edge a) (by rw [he]; exact edge b))
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj ⟨x,y,hxy⟩
    have hr := edge a
    rw [ha] at hr
    exact h2 _ hr
  · intro h
    have : Infinite (Subtype U) := by
      constructor
      intro fin
      let _ := Fintype.ofFinite (Subtype U)
      exact h ⟨_,⟨Fintype.equivFin (Subtype U)⟩⟩
    let e := Infinite.natEmbedding (Subtype U)
    let a (n : ℕ) := (e n).val
    have inj : Function.Injective a := fun _ _ eq => e.injective (Subtype.ext eq)
    refine ⟨fun x y => ∃ n : ℕ, a n = x ∧ a (n+1) = y,?_,?_,?_⟩
    · rintro x y ⟨n,rfl,rfl⟩
      exact ⟨(e n).property,_,n+1,rfl,rfl⟩
    · rintro x y z ⟨n,rfl,rfl⟩ ⟨m,rfl,eq⟩
      exact congrArg a (Nat.succ.inj (inj eq)).symm
    · refine ⟨a 0,a 1,⟨0,rfl,rfl⟩,?_⟩
      rintro z ⟨n,_,eq⟩
      exact Nat.succ_ne_zero n (inj eq)

private theorem no_mode [Nonempty X] (U : X → Prop) :
    ¬ mode (fun v => U (v 0)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v,_,_,col,yes⟩ := h.2 x x
  let w (i : Fin 5) := if i = 0 then v 0 else v 2
  have ne : v 2 ≠ v 0 := fun e => Bool.false_ne_true (col.1.mp e)
  have c : color false false false w := by
    simp [color,w,ne]
  exact h.1 (w 0) (w 1) ⟨w,rfl,rfl,c,yes⟩

private theorem pair_cyl (P : ℕ → ℕ → Prop) [Nonempty X] (U : X → Prop) :
    pairRun P X (fun v => U (v 0)) ↔ ∀ x, U x := by
  constructor
  · rintro ⟨_,h | h⟩
    · exact fun x => h (fun _ => x)
    · exact False.elim (no_mode U h.1)
  · exact fun h => ⟨inferInstance,Or.inl fun v => h (v 0)⟩

private theorem pair_full [Nonempty X] (R : Table X) (h : mode R) : ¬ ∀ v, R v := by
  intro all
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v,_,_,col,_⟩ := h.2 x x
  let w (i : Fin 5) := if i = 0 then v 0 else v 2
  have ne : v 2 ≠ v 0 := fun e => Bool.false_ne_true (col.1.mp e)
  have c : color false false false w := by simp [color,w,ne]
  exact h.1 (w 0) (w 1) ⟨w,rfl,rfl,c,all w⟩

private def plain : Old (fun _ => False) := fun _ => none

private def TrueFor (T : ConditionSlot) (f : Test ℕ) : Prop :=
  ∀ X, Nonempty X → ∀ M σ, f X M (T X) σ

private def Transfer (T D : ConditionSlot) (H : Condition) : Prop :=
  ∀ {f : Test ℕ}, Formula plain H f → TrueFor T f → TrueFor D f

private def AllCyl (T : ConditionSlot) : Prop := ∀ X, Nonempty X → Cyl X (T X)

private theorem defined_by (T : ConditionSlot)
    (empty : ∀ X, IsEmpty X → ∀ R, ¬ T X R)
    (perm : ∀ X (e : X ≃ X) R, T X (fun a => R (e ∘ a)) ↔ T X R)
    (hc : AllCyl T)
    (force : ∀ D : ConditionSlot, Transfer T D AnyQ →
      (AllCyl D → Transfer T D Cyl) → ∀ X, Nonempty X → ∀ R, D X R ↔ T X R) :
    ∃ q : Quant, One q ∧ ∃ h : q.arity = 5,
      ∀ X (R : Table X), q.run X (fun v => R (v ∘ Fin.cast h.symm)) ↔ T X R := by
  let Q : Quant := ⟨5,T,empty,perm⟩
  refine ⟨Q,?_,rfl,fun _ _ => Iff.rfl⟩
  refine ⟨{p | taut p Q},?_⟩
  rintro ⟨n,D,he,hp⟩ eq
  change n = 5 at eq
  subst n
  constructor
  · intro tr
    have pass (H : Condition) (ht : ∀ X, Nonempty X → H X (T X))
        (hd : ∀ X, Nonempty X → H X (D X)) : Transfer T D H := by
      intro f hf htau
      obtain ⟨p,hs⟩ := hf.as_law
      have hq := (hs Q T (fun _ _ => ⟨rfl,fun _ => Iff.rfl⟩) ht).mpr htau
      exact (hs ⟨5,D,he,hp⟩ D (fun _ _ => ⟨rfl,fun _ => Iff.rfl⟩) hd).mp (tr p hq)
    have dd : D = T := by
      funext X R
      apply propext
      cases isEmpty_or_nonempty X with
      | inl h => exact iff_of_false (he X h R) (empty X h R)
      | inr h =>
        exact force D (pass AnyQ (fun _ _ => trivial) (fun _ _ => trivial))
          (pass Cyl hc) X h R
    subst D
    rfl
  · intro e p ht
    rw [e]
    exact ht

private def pairInput (R : Table X) (U : X → Prop) (r : Row X) (x : X) : Val X where
  rel k _ v :=
    if h : k = 5 then R (v ∘ Fin.cast h.symm)
    else if h : k = 2 then r (v (Fin.cast h.symm 0)) (v (Fin.cast h.symm 1))
    else if h : k = 1 then U (v (Fin.cast h.symm 0)) else False
  fn _ _ _ := x

private def edge (M : Val X) (x y : X) := M.rel 2 0 ![x,y]
private def un (M : Val X) (x : X) := M.rel 1 0 (fun _ => x)

private theorem forced_cyl {T D : ConditionSlot} (hc : AllCyl T)
    (pass : Transfer T D AnyQ) : AllCyl D := by
  have top : Formula plain AnyQ (I := ℕ) (fun _ _ d _ => d (fun _ => True)) :=
    Formula.truth.query
  have test : Formula plain AnyQ (I := ℕ)
      (fun _ M d σ => d (fun v => un M (v 0)) → un M (σ 0)) :=
    (Formula.rel 1 0 (fun _ => Sum.inl (0 : Fin 5))).query.imp
      (Formula.rel 1 0 (fun _ => 0))
  intro X h U
  obtain ⟨x⟩ := h
  let M := pairInput (fun _ => False) U (fun _ _ => False) x
  constructor
  · intro hu y
    exact pass test (fun Y hy m _ ht => (hc Y hy (un m)).mp ht _) X ⟨x⟩ M (fun _ => y) hu
  · intro hall
    have e : (fun v : Fin 5 → X => U (v 0)) = (fun _ => True) :=
      funext fun v => propext (iff_true_intro (hall _))
    rw [e]
    exact pass top (fun Y hy _ _ => (hc Y hy (fun _ => True)).mpr (fun _ => trivial))
      X ⟨x⟩ M (fun _ => x)

private theorem query {I : Type} {H : Condition} :
    Formula plain H (I := I) (fun _ M d _ => d (M.rel 5 0)) :=
  (Formula.rel 5 0 (fun i => Sum.inl i)).query

private theorem full_form {I : Type} :
    Formula plain Cyl (I := I) (fun _ M _ _ => ∀ v, M.rel 5 0 v) := by
  apply ((Formula.rel 5 0 (fun i => Sum.inl i)).neg.ex5 (canCyl plain)).neg.congr
  intro X h M D hc σ
  exact not_exists_not

private theorem mode_form {I : Type} :
    Formula plain Cyl (I := I) (fun _ M _ _ => mode (M.rel 5 0)) := by
  let hc := canCyl plain
  let x : Option (Option I) := some none
  let y : Option (Option I) := none
  exact (((slot_form hc false false false 0 x y).neg.all hc).all hc).conj
    (((slot_form hc false false true 0 x y).all hc).all hc)

private theorem pairRun_perm (P : ℕ → ℕ → Prop) (X : Type) (e : X ≃ X) (R : Table X) :
    pairRun P X (fun v => R (e ∘ v)) ↔ pairRun P X R := by
  have h (a b c : Bool) (n : ℕ) :
      HasSize (fun x => slot a b c (fun v => R (e ∘ v)) x x) n ↔
      HasSize (fun x => slot a b c R x x) n := by
    let j : {x // slot a b c (fun v => R (e ∘ v)) x x} ≃ {x // slot a b c R x x} :=
      Equiv.subtypeEquiv e (fun x => slot_eqv e a b c R x x)
    exact ⟨fun ⟨f⟩ => ⟨j.symm.trans f⟩,fun ⟨f⟩ => ⟨j.trans f⟩⟩
  have all : (∀ v, R (e ∘ v)) ↔ ∀ v, R v := by
    constructor
    · intro h v
      simpa [Function.comp_def] using h (e.symm ∘ v)
    · exact fun h v => h _
  have sur (f : Row X) : (∀ x y, f (e x) (e y)) ↔ ∀ x y, f x y := by
    constructor
    · intro h x y
      simpa using h (e.symm x) (e.symm y)
    · exact fun h _ _ => h _ _
  have md : mode (fun v => R (e ∘ v)) ↔ mode R := by
    unfold mode
    simp only [slot_eqv]
    exact and_congr (sur (fun x y => ¬ slot false false false R x y))
      (sur (slot false false true R))
  simp only [pairRun,PairTest,leftSlot,rightSlot,h,all,md]

private theorem const_form {I : Type} (p : Prop) :
    Formula plain Cyl (I := I) (fun _ _ _ _ => p) := by
  by_cases hp : p
  · exact Formula.truth.congr (fun _ _ _ _ _ _ => by simp [hp])
  · exact Formula.truth.neg.congr (fun _ _ _ _ _ _ => by simp [hp])

private theorem enumerates_form {n : ℕ} (s : Fin n → ℕ) (c : Bool) :
    Formula plain Cyl (I := ℕ) (fun _ M _ σ =>
      Enumerates (σ ∘ s) (fun x => slot false true c (M.rel 5 0) x x)) := by
  have inj : Formula plain Cyl (I := ℕ)
      (fun _ _ _ σ => ∀ i j, σ (s i) = σ (s j) → i = j) :=
    Formula.finAll (fun i _ _ _ σ => ∀ j, σ (s i) = σ (s j) → i = j)
      (fun i => Formula.finAll (fun j _ _ _ σ => σ (s i) = σ (s j) → i = j)
        (fun j => (Formula.eq (s i) (s j)).imp (const_form (i = j))))
  let x : Option ℕ := none
  have mem : Formula plain Cyl (I := Option ℕ)
      (fun _ _ _ σ => ∃ i, σ (some (s i)) = σ x) := by
    apply (Formula.finAll (fun i _ _ _ σ => ¬ σ (some (s i)) = σ x)
      (fun i => (Formula.eq (some (s i)) x).neg)).neg.congr
    intro X _ M D _ σ
    simp
  exact inj.conj (((slot_form (canCyl plain) false true c 0 x x).iff mem).all (canCyl plain))

private theorem edge_form {I : Type} (x y : I) :
    Formula plain Cyl (fun _ M _ σ => edge M (σ x) (σ y)) := by
  apply (Formula.rel 2 0 ![x,y]).congr
  intro X _ M D _ σ
  have e : σ ∘ ![x,y] = ![σ x,σ y] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  rfl

private theorem endless_form (c : Bool) :
    Formula plain Cyl (I := ℕ) (fun _ M _ _ =>
      Endless (edge M) (fun x => slot false true c (M.rel 5 0) x x)) := by
  let x : Option (Option ℕ) := some none
  let y : Option (Option ℕ) := none
  let z : Option (Option (Option ℕ)) := none
  let hc := canCyl plain
  have first := (edge_form x y).imp
    ((slot_form hc false true c 0 x x).conj ((edge_form (some y) z).ex hc))
  have second := (edge_form (some x) z).imp
    ((edge_form (some y) z).imp (Formula.eq (some x) (some y)))
  have third := (edge_form x y).conj ((edge_form z (some x)).neg.all hc)
  exact ((first.all hc).all hc).conj
    ((((second.all hc).all hc).all hc).conj ((third.ex hc).ex hc))

private theorem pair_test {P : ℕ → ℕ → Prop} [Nonempty X] {R : Table X} (h : mode R) :
    pairRun P X R ↔ PairTest P (fun x => leftSlot R x x) (fun x => rightSlot R x x) :=
  ⟨fun ht => (ht.2.resolve_left (pair_full R h)).2,
   fun ht => ⟨inferInstance,Or.inr ⟨h,ht⟩⟩⟩

private theorem pair_finite {P : ℕ → ℕ → Prop} [Nonempty X] {R : Table X} (h : mode R)
    {n m : ℕ} (hs : HasSize (fun x => leftSlot R x x) n)
    (ht : HasSize (fun x => rightSlot R x x) m) : pairRun P X R ↔ P n m := by
  rw [pair_test h]
  constructor
  · rintro ⟨i,j,hi,hj,hp⟩
    rwa [← pairSizeUnique hi hs,← pairSizeUnique hj ht]
  · exact fun hp => ⟨n,m,hs,ht,hp⟩

private theorem endless_reject {P : ℕ → ℕ → Prop} {D : ConditionSlot}
    (pass : Transfer (pairRun P) D Cyl) [Nonempty X] (R : Table X)
    (hm : mode R) (c : Bool)
    (bad : ¬ ∃ n, HasSize (fun x => slot false true c R x x) n) : ¬ D X R := by
  obtain ⟨r,hr⟩ := (endless_iff _).mpr bad
  let x := Classical.choice ‹Nonempty X›
  refine pass (mode_form.imp ((endless_form c).imp query.neg)) ?_ X inferInstance
    (pairInput R (fun _ => False) r x) (fun _ => x) hm hr
  intro Y hy M σ md en t
  obtain ⟨n,m,hs,ht,_⟩ := (pair_test md).mp t
  have no := (endless_iff _).mp ⟨_,en⟩
  cases c
  · exact no ⟨n,hs⟩
  · exact no ⟨m,ht⟩

private theorem force_pair {P : ℕ → ℕ → Prop} {D : ConditionSlot}
    (pass : Transfer (pairRun P) D Cyl) [Nonempty X] (R : Table X) :
    D X R ↔ pairRun P X R := by
  let x := Classical.choice ‹Nonempty X›
  let M := pairInput R (fun _ => False) (fun _ _ => False) x
  by_cases hm : mode R
  case neg =>
    have out : D X R ↔ ∀ v, R v := by
      refine pass (mode_form.neg.imp (query.iff full_form)) ?_ X inferInstance M (fun _ => x) hm
      intro Y hy N σ hn
      simp [pairRun,hn,hy]
    simpa [pairRun,hm,‹Nonempty X›] using out
  have self : Transfer (pairRun P) (pairRun P) Cyl := fun {_} _ h => h
  by_cases a : ∃ n, HasSize (fun z => leftSlot R z z) n
  case neg =>
    exact iff_of_false (endless_reject pass R hm false a) (endless_reject self R hm false a)
  by_cases b : ∃ m, HasSize (fun z => rightSlot R z z) m
  case neg =>
    exact iff_of_false (endless_reject pass R hm true b) (endless_reject self R hm true b)
  obtain ⟨n,hn⟩ := a
  obtain ⟨m,hm'⟩ := b
  rw [pair_finite hm hn hm']
  obtain ⟨a,ha⟩ := (enumerates_iff _ _).mpr hn
  obtain ⟨b,hb⟩ := (enumerates_iff _ _).mpr hm'
  let s (i : Fin n) := i.val
  let t (j : Fin m) := n + j.val
  let σ (k : ℕ) :=
    if h : k < n then a ⟨k,h⟩ else if h : k - n < m then b ⟨k - n,h⟩ else x
  have hs : σ ∘ s = a := by
    funext i
    simp [σ,s,i.isLt]
  have ht : σ ∘ t = b := by
    funext j
    simp [σ,t,Nat.not_lt.mpr (Nat.le_add_right n j.val),j.isLt]
  refine pass (mode_form.imp ((enumerates_form s false).imp
    ((enumerates_form t true).imp (query.iff (const_form (P n m)))))) ?_ X inferInstance
      M σ hm ?_ ?_
  · intro Y hy N τ hn hu hv
    exact pair_finite hn ((enumerates_iff _ _).mp ⟨_,hu⟩) ((enumerates_iff _ _).mp ⟨_,hv⟩)
  · rw [hs]
    exact ha
  · rw [ht]
    exact hb

end PairLaws
open PairLaws

theorem pairs (P : ℕ → ℕ → Prop) :
    ∃ q : Quant, One q ∧ ∃ h : q.arity = 5,
      ∀ X (R : Table X), q.run X (fun v => R (v ∘ Fin.cast h.symm)) ↔ pairRun P X R := by
  have hc : AllCyl (pairRun P) := fun _ _ U => pair_cyl P U
  refine defined_by (pairRun P) (fun _ h _ t => ?_) (pairRun_perm P) hc ?_
  · obtain ⟨x⟩ := t.1
    exact h.false x
  · intro D base conditional X h R
    exact force_pair (conditional (forced_cyl hc base)) R

theorem universal :
    ∃ q : Quant, One q ∧ ∃ h : q.arity = 5,
      ∀ X (R : Table X), q.run X (fun v => R (v ∘ Fin.cast h.symm)) ↔
        Nonempty X ∧ ∀ v, R v := by
  let T : ConditionSlot := fun X R => Nonempty X ∧ ∀ v, R v
  have hc : AllCyl T := fun _ h _ =>
    ⟨fun ht x => ht.2 (fun _ => x),fun hall => ⟨h,fun _ => hall _⟩⟩
  refine defined_by T ?_ ?_ hc ?_
  · intro X h R t
    obtain ⟨x⟩ := t.1
    exact h.false x
  · intro X e R
    refine and_congr Iff.rfl ⟨?_,fun h _ => h _⟩
    intro h v
    simpa [Function.comp_def] using h (e.symm ∘ v)
  · intro D base conditional X h R
    have pass : Transfer T D Cyl := conditional (forced_cyl hc base)
    let x := Classical.choice h
    have eq : D X R ↔ ∀ v, R v := by
      refine pass (query.iff full_form) ?_ X h
        (pairInput R (fun _ => False) (fun _ _ => False) x) (fun _ => x)
      exact fun _ hy _ _ => ⟨fun t => t.2,fun t => ⟨hy,t⟩⟩
    exact eq.trans ⟨fun ht => ⟨h,ht⟩,fun ht => ht.2⟩

end OMA.S_mo_503481

namespace OMA.S_mo_503481

variable {A : Quant → Prop} {I : Type} {o : Old A}

/-- Suffices to characterize an operator among all operators of the same
arity satisfying all its laws. -/
def Entails (A : Quant → Prop) (F G : ConditionSlot) : Prop :=
  ∀ o : Old A, ∀ f : Test ℕ, Formula o AnyQ f →
    (∀ X, Nonempty X → ∀ M σ, f X M (F X) σ) →
    ∀ X, Nonempty X → ∀ M σ, f X M (G X) σ

def Identified (A : Quant → Prop) (F : ConditionSlot) : Prop :=
  ∀ G, Entails A F G → ∀ X, Nonempty X → ∀ R, G X R ↔ F X R

lemma step_of_identified {F : ConditionSlot}
    (hempty : ∀ X : Type, IsEmpty X → ∀ R, ¬F X R)
    (hperm : ∀ X (e : X ≃ X) (R : Table X), F X (fun v => R (e ∘ v)) ↔ F X R)
    (hi : Identified A F) :
    ∃ q : Quant, Step A q ∧ ∀ X, As5 q (F X) := by
  let q : Quant := ⟨5,F,hempty,hperm⟩
  have hq : ∀ X, As5 q (F X) := fun _ => ⟨rfl, fun _ => Iff.rfl⟩
  refine ⟨q, ⟨{p | taut p q}, ?_⟩, hq⟩
  rintro ⟨n,G,hG,gp⟩ hn
  change n = 5 at hn
  subst n
  constructor
  · intro hh
    have ent : Entails A F G := by
      intro o f hf h
      obtain ⟨p,hp⟩ := hf.as_law
      have hpq : taut p q := (hp q F (fun X _ => hq X) (fun _ _ => trivial)).mpr h
      exact (hp ⟨5,G,hG,gp⟩ G (fun _ _ => ⟨rfl, fun _ => Iff.rfl⟩)
        (fun _ _ => trivial)).mp (hh p hpq)
    have eg : G = F := by
      funext X R
      apply propext
      cases isEmpty_or_nonempty X with
      | inl he => exact iff_of_false (hG X he R) (hempty X he R)
      | inr ne => exact hi G ent X ne R
    subst G
    rfl
  · intro h p hp
    rw [h]
    exact hp

def input {X : Type} (M : Val X) : Table X := M.rel 5 0

def fromInput {X : Type} (x : X) (R : Table X) : Val X where
  rel := fun n _ v => if h : n = 5 then R (v ∘ Fin.cast h.symm) else False
  fn := fun _ _ _ => x

lemma Entails.onInput {F G : ConditionSlot} (he : Entails A F G)
    {P : (X : Type) → Table X → (Table X → Prop) → Prop}
    (hf : Formula o AnyQ (I := ℕ) (fun X M D _ => P X (input M) D))
    (h : ∀ X, Nonempty X → ∀ R, P X R (F X)) :
    ∀ X, Nonempty X → ∀ R, P X R (G X) := by
  rintro X ⟨x⟩ R
  exact he o _ hf (fun Y n M _ => h Y n (input M)) X ⟨x⟩ (fromInput x R) (fun _ => x)

abbrev L {X : Type} (M : Val X) := leftSlot (input M)
abbrev Bv {X : Type} (M : Val X) := rightSlot (input M)
abbrev Uv {X : Type} (M : Val X) := singleSlot (input M)

lemma lForm (hc : CanAll o AnyQ) (x y : I) :
    Formula o AnyQ (fun _ M _ σ => L M (σ x) (σ y)) :=
  slot_form hc false true false 0 x y

lemma bForm (hc : CanAll o AnyQ) (x y : I) :
    Formula o AnyQ (fun _ M _ σ => Bv M (σ x) (σ y)) :=
  slot_form hc false true true 0 x y

lemma uForm (hc : CanAll o AnyQ) (x : I) :
    Formula o AnyQ (fun _ M _ σ => Uv M (σ x)) :=
  slot_form hc true false false 0 x x

lemma inputQuery : Formula o AnyQ (I := I) (fun _ M D _ => D (input M)) :=
  (Formula.rel 5 0 (Sum.inl : Fin 5 → Fin 5 ⊕ I)).query

lemma packForm {a b : (X : Type) → Val X → (I → X) → Row X}
    {u : (X : Type) → Val X → (I → X) → X → Prop}
    (ha : Formula o AnyQ (I := Fin 5 ⊕ I) (fun X M _ σ =>
      a X M (σ ∘ Sum.inr) (σ (.inl 0)) (σ (.inl 1))))
    (hb : Formula o AnyQ (I := Fin 5 ⊕ I) (fun X M _ σ =>
      b X M (σ ∘ Sum.inr) (σ (.inl 0)) (σ (.inl 1))))
    (hu : Formula o AnyQ (I := Fin 5 ⊕ I) (fun X M _ σ =>
      u X M (σ ∘ Sum.inr) (σ (.inl 0)))) :
    Formula o AnyQ (I := Fin 5 ⊕ I) (fun X M _ σ =>
      pack (a X M (σ ∘ Sum.inr)) (b X M (σ ∘ Sum.inr))
        (u X M (σ ∘ Sum.inr)) (σ ∘ Sum.inl)) :=
  (color_form false false true Sum.inl).disj
    (((color_form false true false Sum.inl).conj ha).disj
    (((color_form false true true Sum.inl).conj hb).disj
      ((color_form true false false Sum.inl).conj hu)))

lemma falseForm : Formula o AnyQ (I := I) (fun _ _ _ _ => False) :=
  Formula.truth.neg.congr (fun _ _ _ _ _ _ => by simp)

lemma packFull (hc : CanAll o AnyQ) {u : (X : Type) → (I → X) → X → Prop}
    (hu : Formula o AnyQ (I := Fin 5 ⊕ I) (fun X _ _ σ => u X (σ ∘ Sum.inr) (σ (.inl 0)))) :
    Formula o AnyQ (I := Fin 5 ⊕ I) (fun X M _ σ =>
      pack (L M) (Bv M) (u X (σ ∘ Sum.inr)) (σ ∘ Sum.inl)) :=
  packForm (a := fun _ M _ => L M) (b := fun _ M _ => Bv M) (u := fun X _ => u X)
    (lForm (I := Fin 5 ⊕ I) hc (.inl 0) (.inl 1)) (bForm (I := Fin 5 ⊕ I) hc (.inl 0) (.inl 1)) hu

end OMA.S_mo_503481

namespace OMA.S_mo_503481

variable {A : Quant → Prop} {o : Old A} {I X : Type}

def PairsPresent : Prop :=
  (∃ q : Quant, One q ∧ ∀ X, As5 q (X := X) (fun R => Nonempty X ∧ ∀ v, R v)) ∧
  ∀ P, ∃ q : Quant, One q ∧ ∀ X, As5 q (pairRun P X)

def Ready (o : Old A) : Prop :=
  CanAll o AnyQ ∧
  HasOld o 1 (pairRun (fun n _ => n = 0)) ∧
  HasOld o 2 (pairRun (fun n m => m = n + 1)) ∧
  HasOld o 3 (pairRun (fun n m => n = m))

def Knows (o : Old A) (s : Bits) : Prop :=
  ∃ i, HasOld o i (pairRun (fun n _ => n ∈ s))

lemma stock (base : PairsPresent) (hA : ∀ q, One q → A q)
    (s t : Bits) (extra : Option {q // A q}) :
    ∃ o : Old A, Ready o ∧ Knows o s ∧ Knows o t ∧ o 6 = extra := by
  obtain ⟨⟨u, hu, univ⟩, pairs⟩ := base
  obtain ⟨a, ha, ca⟩ := pairs (fun n _ => n = 0)
  obtain ⟨b, hb, cb⟩ := pairs (fun n m => m = n + 1)
  obtain ⟨c, hC, cc⟩ := pairs (fun n m => n = m)
  obtain ⟨d, hd, cd⟩ := pairs (fun n _ => n ∈ s)
  obtain ⟨e, he, ce⟩ := pairs (fun n _ => n ∈ t)
  let o : Old A := fun i => match i with
    | 0 => some ⟨u,hA u hu⟩
    | 1 => some ⟨a,hA a ha⟩
    | 2 => some ⟨b,hA b hb⟩
    | 3 => some ⟨c,hA c hC⟩
    | 4 => some ⟨d,hA d hd⟩
    | 5 => some ⟨e,hA e he⟩
    | _ => extra
  refine ⟨o, ⟨Or.inr ⟨0, ⟨u,hA u hu⟩, rfl, ?_⟩,
    ⟨⟨a,hA a ha⟩, rfl, fun X _ => ca X⟩,
    ⟨⟨b,hA b hb⟩, rfl, fun X _ => cb X⟩,
    ⟨⟨c,hA c hC⟩, rfl, fun X _ => cc X⟩⟩,
    ⟨4, ⟨d,hA d hd⟩, rfl, fun X _ => cd X⟩,
    ⟨5, ⟨e,hA e he⟩, rfl, fun X _ => ce X⟩, rfl⟩
  intro X ne
  obtain ⟨h,hh⟩ := univ X
  exact ⟨h, fun R => (hh R).trans (and_iff_right ne)⟩

lemma Valid.allSizes {A B : Row X} (h : Valid A B) (n : ℕ) :
    ∃ x, HasSize (A x) n := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,k,l,hk,hl,rfl⟩ := h.2.1 x
    rw [size_unique hx hk]
    exact ⟨y,hl⟩

lemma Valid.sized {A B : Row X} (h : Valid A B) (x : X) :
    ∃ n, HasSize (A x) n := by
  obtain ⟨_,k,_,hk,_⟩ := h.2.1 x
  exact ⟨k,hk⟩

lemma Valid.nt {A B : Row X} (h : Valid A B) : Nontrivial X := by
  obtain ⟨x,hx⟩ := h.allSizes 0
  obtain ⟨y,hy⟩ := h.allSizes 1
  exact ⟨x,y, fun eq => Nat.zero_ne_one (size_unique hx (eq.symm ▸ hy))⟩

def Readable (P : ℕ → ℕ → Prop) (U V : X → Prop) := Nontrivial X ∧ PairTest P U V
def SizeIn (U : X → Prop) (s : Bits) := Readable (fun n _ => n ∈ s) U U

def ReadLaw : Prop :=
  ∀ (X : Type) [Nontrivial X] (P : ℕ → ℕ → Prop) (U V : X → Prop),
    pairRun P X (pack (fun x _ => U x) (fun x _ => V x) (fun _ => False)) ↔
      PairTest P U V

lemma readPair {P : ℕ → ℕ → Prop} {id : ℕ} (pr : ReadLaw) (hc : CanAll o AnyQ)
    (known : HasOld o id (pairRun P)) (x y : I) :
    Formula o AnyQ (fun _ M _ σ => Readable P (L M (σ x)) (L M (σ y))) := by
  have hp := packForm (I := I) (o := o)
    (a := fun _ M σ z _ => L M (σ x) z) (b := fun _ M σ z _ => L M (σ y) z)
    (u := fun _ _ _ _ => False)
    (lForm (I := Fin 5 ⊕ I) hc (.inr x) (.inl 0))
    (lForm (I := Fin 5 ⊕ I) hc (.inr y) (.inl 0)) falseForm
  have big : Formula o AnyQ (I := I) (fun X _ _ _ => Nontrivial X) := by
    apply (((Formula.eq (I := Option (Option I)) none (some none)).neg.ex hc).ex hc).congr
    intro X _ _ _ _ _
    exact ⟨fun ⟨x,y,e⟩ => ⟨y,x,e⟩, fun ⟨y,x,e⟩ => ⟨x,y,e⟩⟩
  apply (big.conj (hp.oldQuery known)).congr
  intro X h M D hd σ
  change (Nontrivial X ∧ _) ↔ (Nontrivial X ∧ _)
  apply and_congr_right
  intro nt
  exact pr X P (L M (σ x)) (L M (σ y))

lemma sizeKnown {s : Bits} (pr : ReadLaw) (hc : CanAll o AnyQ) (hk : Knows o s) (x : I) :
    Formula o AnyQ (fun _ M _ σ => SizeIn (L M (σ x)) s) := by
  obtain ⟨_,hk⟩ := hk
  exact readPair pr hc hk x x

lemma validForm (pr : ReadLaw) (h : Ready o) :
    Formula o AnyQ (I := I) (fun _ M _ _ => Valid (L M) (Bv M)) := by
  obtain ⟨hc, hz, hs, he⟩ := h
  have z := (readPair (I := Option I) pr hc hz none none).ex hc
  have s := ((readPair (I := Option (Option I)) pr hc hs (some none) none).ex hc).all hc
  let j : Option (Option (Option I)) := some (some none)
  have b := ((((readPair pr hc he (some none) none).imp
    ((bForm hc j (some none)).iff (bForm hc j none))).all hc).all hc).all hc
  apply (z.conj (s.conj b)).congr
  intro X _ M _ _ _
  constructor
  · rintro ⟨⟨x, nt, n, m, hn, _, rfl⟩,hs,hb⟩
    refine ⟨⟨x,hn⟩, ?_, fun z x y h => hb z x y ⟨nt,h⟩⟩
    intro y
    obtain ⟨k,_,hk⟩ := hs y
    exact ⟨k,hk⟩
  · intro h
    obtain ⟨x,hx⟩ := h.1
    refine ⟨⟨x,h.nt,0,0,hx,hx,rfl⟩, ?_, fun z x y hxy => h.2.2 z x y hxy.2⟩
    intro y
    obtain ⟨k,hk⟩ := h.2.1 y
    exact ⟨k,h.nt,hk⟩

end OMA.S_mo_503481

namespace OMA.S_mo_503481
namespace Level2

variable {X : Type} {a b : Row X} {u : X → Prop} {S H : Families} {s t : Bits}

def Coherent (a : Row X) (u : X → Prop) : Prop :=
  ∀ x y, Readable (fun n m => n = m) (a x) (a y) → (u x ↔ u y)

def Pattern (a : Row X) (u : X → Prop) (s : Bits) : Prop :=
  ∀ x, u x ↔ SizeIn (a x) s

lemma sizeBit (h : Valid a b) {x : X} {n : ℕ} (hn : HasSize (a x) n) :
    SizeIn (a x) s ↔ n ∈ s := by
  constructor
  · rintro ⟨_,k,_,hk,_,hs⟩
    exact (size_unique hk hn) ▸ hs
  · exact fun hs => ⟨h.nt,n,n,hn,hn,hs⟩

lemma hasPattern (h : Valid a b) (hu : Coherent a u) : Pattern a u (code a u) := by
  intro x
  obtain ⟨n,hn⟩ := h.sized x
  rw [sizeBit h hn]
  constructor
  · exact fun hx => ⟨x,hn,hx⟩
  · rintro ⟨y,hy,huy⟩
    exact (hu x y ⟨h.nt,n,n,hn,hy,rfl⟩).mpr huy

lemma uniquePattern (h : Valid a b) (hs : Pattern a u s) (ht : Pattern a u t) : s = t := by
  ext n
  obtain ⟨x,hx⟩ := h.allSizes n
  rw [← sizeBit h hx, ← hs x, ← sizeBit h hx, ← ht x]

lemma found (h : Valid a b) :
    s ∈ family a b ↔ ∃ z, Pattern a (b z) s := by
  have row (z) : Pattern a (b z) (code a (b z)) :=
    hasPattern h (fun x y he => h.2.2 z x y he.2)
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,row z⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,uniquePattern h (row z) hz⟩

def Agree (H S : Families) (s : Bits) : Prop := s ∈ H ↔ s ∈ S
def First (H S : Families) (s : Bits) : Prop :=
  ¬Agree H S s ∧ ∀ t, WellOrderingRel t s → Agree H S t

lemma first_of_ne (h : H ≠ S) : ∃ s, First H S s := by
  have ne : {s | ¬Agree H S s}.Nonempty := by
    by_contra no
    apply h
    exact Set.ext (fun s => by_contra fun n => no ⟨s,n⟩)
  obtain ⟨s,hs,he⟩ := (IsWellFounded.wf (α := Bits) (r := WellOrderingRel)).has_min _ ne
  exact ⟨s, hs, fun t lt => by_contra (fun hn => he t hn lt)⟩

lemma first_unique (hs : First H S s) (ht : First H S t) : s = t := by
  rcases trichotomous_of WellOrderingRel s t with lt|e|gt
  · exact False.elim (hs.1 (ht.2 s lt))
  · exact e
  · exact False.elim (ht.1 (hs.2 t gt))

def aux (S : Families) (a b : Row X) (x : X) : Prop :=
  ∃ s, First (family a b) S s ∧ SizeIn (a x) s

lemma aux_pattern (hs : First (family a b) S s) :
    Pattern a (aux S a b) s := by
  intro x
  constructor
  · rintro ⟨t,ht,hx⟩
    rwa [first_unique hs ht]
  · exact fun hx => ⟨s,hs,hx⟩

/-- The marker slot requests either the verdict or one bit of the first discrepancy. -/
def Reply (u : X → Prop) (e : Prop) (w : X → Prop) : Prop :=
  ((∀ x, ¬u x) ∧ e) ∨ (∃ x, (∀ y, u y ↔ y = x) ∧ w x)

def run (S : Families) (X : Type) (R : Table X) : Prop :=
  Valid (leftSlot R) (rightSlot R) ∧
    Reply (singleSlot R) (family (leftSlot R) (rightSlot R) = S)
      (aux S (leftSlot R) (rightSlot R))

abbrev answer (D : Table X → Prop) (a b : Row X) : Prop :=
  D (pack a b (fun _ => False))

abbrev bit (D : Table X → Prop) (a b : Row X) (x : X) : Prop :=
  D (pack a b (fun y => y = x))

lemma answer_iff (S) (h : Valid a b) :
    answer (run S X) a b ↔ family a b = S := by
  let _ := h.nt
  unfold answer run
  rw [packLeft,packRight,packSingle,and_iff_right h]
  exact ⟨fun e => e.elim (fun t => t.2) (fun ⟨x,hx,_⟩ => False.elim ((hx x).mpr rfl)),
    fun e => Or.inl ⟨fun _ => id,e⟩⟩

lemma bit_eq (S) (h : Valid a b) : bit (run S X) a b = aux S a b := by
  let _ := h.nt
  funext x
  apply propext
  unfold bit run
  rw [packLeft,packRight,packSingle,and_iff_right h]
  constructor
  · rintro (⟨ne,_⟩|⟨y,hy,haux⟩)
    · exact False.elim (ne x rfl)
    · exact ((hy x).mp rfl).symm ▸ haux
  · exact fun hx => Or.inr ⟨x,fun _ => Iff.rfl,hx⟩

structure Protocol (S : Families) (a b : Row X) (e : Prop) (w : X → Prop) : Prop where
  stable : Coherent a w
  off : e → ∀ x, ¬w x
  positive : ∀ s, e → Agree (family a b) S s
  negative : ∀ s, ¬e → Pattern a w s → First (family a b) S s

lemma protocol (S) (h : Valid a b) :
    Protocol S a b (answer (run S X) a b) (bit (run S X) a b) := by
  rw [bit_eq S h, propext (answer_iff S h)]
  constructor
  · rintro x y ⟨_,n,m,hx,hy,rfl⟩
    exact exists_congr fun s => and_congr_right fun _ =>
      (sizeBit h hx).trans (sizeBit h hy).symm
  · rintro e x ⟨s,hs,_⟩
    apply hs.1
    rw [e]
    exact Iff.rfl
  · intro s e
    rw [e]
    exact Iff.rfl
  · intro s ne hs
    obtain ⟨t,ht⟩ := first_of_ne ne
    exact (uniquePattern h (aux_pattern ht) hs) ▸ ht

lemma Protocol.unique {e : Prop} {w : X → Prop} (h : Valid a b)
    (hp : Protocol S a b e w) : e = (family a b = S) ∧ w = aux S a b := by
  by_cases he : e
  · have eq : family a b = S := Set.ext (fun s => hp.positive s he)
    refine ⟨propext (iff_of_true he eq),?_⟩
    funext x
    apply propext
    apply iff_of_false (hp.off he x)
    rintro ⟨s,hs,_⟩
    apply hs.1
    rw [eq]
    exact Iff.rfl
  · have hw := hasPattern h hp.stable
    have hs := hp.negative _ he hw
    refine ⟨propext (iff_of_false he ?_), ?_⟩
    · intro eq
      apply hs.1
      rw [eq]
      exact Iff.rfl
    · exact funext fun x => propext ((hw x).trans (aux_pattern hs x).symm)

end Level2
end OMA.S_mo_503481

namespace OMA.S_mo_503481

def SecondKnown : Prop :=
  ∀ S : Families, ∃ q : Quant, Two q ∧ ∃ h : q.arity = 5,
    ∀ X (A B : Row X), Valid A B →
      (q.run X (fun v => pack A B (fun _ => False) (v ∘ Fin.cast h.symm)) ↔
        family A B = S)

namespace LastStep

private def early (q : Quant) := One q ∨ Two q

private def accepts (F : Set Families) : ConditionSlot :=
  fun _ R => Valid (leftSlot R) (rightSlot R) ∧ family (leftSlot R) (rightSlot R) ∈ F

private lemma empty (F : Set Families) (X : Type) (he : IsEmpty X)
    (R : Table X) : ¬ accepts F X R := by
  intro h
  obtain ⟨x,_⟩ := h.1.1
  exact he.false x

private lemma perm (F : Set Families) (X : Type) (e : X ≃ X) (R : Table X) :
    accepts F X (fun v => R (e ∘ v)) ↔ accepts F X R := by
  have left : leftSlot (fun v => R (e ∘ v)) =
      fun x y => leftSlot R (e x) (e y) :=
    funext fun x => funext fun y => propext (slot_eqv e _ _ _ R x y)
  have right : rightSlot (fun v => R (e ∘ v)) =
      fun x y => rightSlot R (e x) (e y) :=
    funext fun x => funext fun y => propext (slot_eqv e _ _ _ R x y)
  unfold accepts
  rw [left,right,valid_perm,family_perm]

/-- Each comparison with one specified family is a single finite test.
Its true/false requirement is fixed when choosing the sentence. -/
private def clause (F : Set Families) (S : Families) (X : Type)
    (R : Table X) (D : Table X → Prop) : Prop :=
  (D R → Valid (leftSlot R) (rightSlot R)) ∧
    (Valid (leftSlot R) (rightSlot R) ∧ family (leftSlot R) (rightSlot R) = S →
      (D R ↔ S ∈ F))

private lemma familyClause (base : PairsPresent) (hk : SecondKnown)
    (F : Set Families) (S : Families) :
    ∃ o : Old early, Formula o AnyQ (I := ℕ) (fun X M D _ => clause F S X (input M) D) := by
  obtain ⟨q,hq,h,test⟩ := hk S
  obtain ⟨o,hr,_,_,ho⟩ := stock base (A := early) (fun _ t => Or.inl t)
    ∅ ∅ (some ⟨q,Or.inr hq⟩)
  have val := validForm (I := ℕ) (fun _ _ => packPair) hr
  let check : ConditionSlot := fun X R => q.run X (fun v => R (v ∘ Fin.cast h.symm))
  have known : HasOld o 6 check :=
    ⟨⟨q,Or.inr hq⟩,ho,fun X _ => ⟨h,fun R => Iff.rfl⟩⟩
  have packed := packFull (I := ℕ) hr.1 (u := fun _ _ _ => False) falseForm
  have entry : Formula o AnyQ (I := ℕ) (fun _ M _ _ =>
      Valid (L M) (Bv M) ∧ family (L M) (Bv M) = S) := by
    apply (val.conj (packed.oldQuery known)).congr
    intro X _ M D _ σ
    exact and_congr_right (fun valid => test X (L M) (Bv M) valid)
  have bit : Formula o AnyQ (I := ℕ) (fun _ _ _ _ => S ∈ F) := by
    by_cases yes : S ∈ F
    · exact Formula.truth.congr (fun _ _ _ _ _ _ => (iff_true_intro yes).symm)
    · exact falseForm.congr (fun _ _ _ _ _ _ => (iff_false_intro yes).symm)
  exact ⟨o,(inputQuery.imp val).conj (entry.imp (inputQuery.iff bit))⟩

private lemma identified (base : PairsPresent) (hk : SecondKnown)
    (F : Set Families) : Identified early (accepts F) := by
  intro G he X hx R
  let S := family (leftSlot R) (rightSlot R)
  obtain ⟨o,ho⟩ := familyClause base hk F S
  have ok (Y : Type) (_ : Nonempty Y) (T : Table Y) : clause F S Y T (accepts F Y) := by
    refine ⟨fun h => h.1, ?_⟩
    rintro ⟨valid,eq⟩
    unfold accepts
    rw [eq]
    exact and_iff_right valid
  have c := he.onInput (P := clause F S) ho ok X hx R
  exact ⟨fun h => ⟨c.1 h,(c.2 ⟨c.1 h,rfl⟩).mp h⟩,
    fun h => (c.2 ⟨h.1,rfl⟩).mpr h.2⟩

lemma arbitrary (base : PairsPresent) (hk : SecondKnown) (F : Set Families) :
    ∃ q : Quant, Three q ∧ ∃ e : q.arity = 5,
      ∀ X (A B : Row X), Valid A B →
        (q.run X (fun v => pack A B (fun _ => False) (v ∘ Fin.cast e.symm)) ↔
          family A B ∈ F) := by
  obtain ⟨q,hq,h⟩ := step_of_identified (empty F) (perm F) (identified base hk F)
  obtain ⟨e,_⟩ := h ℕ
  refine ⟨q,hq,e,?_⟩
  intro X A B good
  have : Nontrivial X := good.nt
  obtain ⟨_,eval⟩ := h X
  apply (eval (pack A B (fun _ => False))).trans
  unfold accepts
  rw [packLeft,packRight]
  exact and_iff_right good

end LastStep

theorem finish (base : PairsPresent) (hk : SecondKnown) :
    ∃ q : Quant, Three q ∧ ¬ (One q ∨ Two q) :=
  diagonal (LastStep.arbitrary base hk)

end OMA.S_mo_503481

namespace OMA.S_mo_503481
namespace Level2

variable {X I : Type} {o : Old One} {s t : Bits}

lemma answerForm (h : Ready o) :
    Formula o AnyQ (I := I) (fun _ M D _ => answer D (L M) (Bv M)) :=
  (packFull (I := I) h.1 (u := fun _ _ _ => False) falseForm).query

lemma bitForm (h : Ready o) (i : I) :
    Formula o AnyQ (fun _ M D σ => bit D (L M) (Bv M) (σ i)) :=
  (packFull (I := I) h.1 (u := fun _ σ y => y = σ i)
    (Formula.eq (Sum.inl (0 : Fin 5)) (Sum.inr i))).query

lemma replyForm (h : Ready o) :
    Formula o AnyQ (I := I) (fun _ M D _ => Reply (Uv M)
      (answer D (L M) (Bv M)) (bit D (L M) (Bv M))) := by
  have noneF := (uForm (I := Option I) h.1 none).neg.all h.1
  have sing := ((uForm (I := Option (Option I)) h.1 none).iff
    (Formula.eq none (some none))).all h.1
  exact (noneF.conj (answerForm h)).disj ((sing.conj (bitForm h none)).ex h.1)

def format (X : Type) (R : Table X) (D : Table X → Prop) : Prop :=
  D R ↔ Valid (leftSlot R) (rightSlot R) ∧ Reply (singleSlot R)
    (answer D (leftSlot R) (rightSlot R)) (bit D (leftSlot R) (rightSlot R))

lemma format_ok (S) (X : Type) (_ : Nonempty X) (R : Table X) : format X R (run S X) := by
  unfold format
  change (Valid _ _ ∧ _) ↔ _
  apply and_congr_right
  intro h
  rw [propext (answer_iff S h),bit_eq S h]

lemma stableForm (h : Ready o) :
    Formula o AnyQ (I := I) (fun _ M D _ => Coherent (L M) (bit D (L M) (Bv M))) := by
  have pair := readPair (I := Option (Option I)) (fun _ _ => packPair)
    h.1 h.2.2.2 (some none) none
  exact ((pair.imp ((bitForm h (some none)).iff (bitForm h none))).all h.1).all h.1

lemma patternForm (h : Ready o) (hs : Knows o s) :
    Formula o AnyQ (I := I) (fun _ M D _ => Pattern (L M) (bit D (L M) (Bv M)) s) :=
  ((bitForm (I := Option I) h none).iff
    (sizeKnown (fun _ _ => packPair) h.1 hs none)).all h.1

lemma matchForm (h : Ready o) (hs : Knows o s) :
    Formula o AnyQ (I := I) (fun _ M _ _ => ∃ z, Pattern (L M) (Bv M z) s) :=
  (((bForm (I := Option (Option I)) h.1 (some none) none).iff
    (sizeKnown (fun _ _ => packPair) h.1 hs none)).all h.1).ex h.1

lemma constantForm (p : Prop) : Formula o AnyQ (I := I) (fun _ _ _ _ => p) := by
  by_cases hp : p
  · exact Formula.truth.congr (fun _ _ _ _ _ _ => (iff_true_intro hp).symm)
  · exact falseForm.congr (fun _ _ _ _ _ _ => (iff_false_intro hp).symm)

/-- The indices s and t are parameters of the schema. Each use translates
into one finite expression containing only finitely many old symbols. -/
def clause (S : Families) (s t : Bits) (X : Type) (R : Table X)
    (D : Table X → Prop) : Prop :=
  let a := leftSlot R
  let b := rightSlot R
  let e := answer D a b
  let w := bit D a b
  Valid a b → Coherent a w ∧
    (e → ∀ x, ¬w x) ∧
    (e → Agree (family a b) S s) ∧
    ((¬e ∧ Pattern a w s) → ¬ Agree (family a b) S s ∧
      (WellOrderingRel t s → Agree (family a b) S t))

lemma clauseForm (S) (h : Ready o) (hs : Knows o s) (ht : Knows o t) :
    Formula o AnyQ (I := ℕ) (fun X M D _ => clause S s t X (input M) D) := by
  have hv := validForm (I := ℕ) (fun _ _ => packPair) h
  have st := stableForm (I := ℕ) h
  have e := answerForm (I := ℕ) h
  have off := (bitForm (I := Option ℕ) h none).neg.all h.1
  have checkS := (matchForm (I := ℕ) h hs).iff (constantForm (s ∈ S))
  have checkT := (matchForm (I := ℕ) h ht).iff (constantForm (t ∈ S))
  have test := (e.neg.conj (patternForm h hs)).imp (checkS.neg.conj
      ((constantForm (WellOrderingRel t s)).imp checkT))
  apply (hv.imp (st.conj ((e.imp off).conj ((e.imp checkS).conj test)))).congr
  intro X _ M D _ σ
  simp only [clause, L, Bv, Agree, ext1]
  apply imp_congr_right
  intro good
  rw [found good,found good]

lemma clause_ok (S : Families) (s t : Bits) (X : Type) (_ : Nonempty X) (R : Table X) :
    clause S s t X R (run S X) := by
  intro hv
  have h := protocol S hv
  refine ⟨h.stable,h.off,h.positive s,?_⟩
  rintro ⟨ne,hs⟩
  exact ⟨(h.negative s ne hs).1, (h.negative s ne hs).2 t⟩

lemma identified (base : PairsPresent) (S : Families) : Identified One (run S) := by
  intro G he X hx R
  obtain ⟨o, ready, _⟩ := stock base (A := One) (fun _ h => h) ∅ ∅ none
  have law : Formula o AnyQ (I := ℕ) (fun X M D _ => format X (input M) D) :=
    inputQuery.iff ((validForm (fun _ _ => packPair) ready).conj (replyForm ready))
  have ht (s t : Bits) : clause S s t X R (G X) := by
    obtain ⟨_,hr,hs,hk,_⟩ := stock base (A := One) (fun _ h => h) s t none
    exact he.onInput (P := clause S s t) (clauseForm S hr hs hk)
      (clause_ok S s t) X hx R
  rw [show G X R ↔ _ from he.onInput (P := format) law (format_ok S) X hx R]
  unfold run
  apply and_congr_right
  intro hv
  let a := leftSlot R
  let b := rightSlot R
  have hp : Protocol S a b (answer (G X) a b) (bit (G X) a b) := by
    refine ⟨(ht ∅ ∅ hv).1,(ht ∅ ∅ hv).2.1,fun s => (ht s ∅ hv).2.2.1,?_⟩
    exact fun s ne hs => ⟨((ht s s hv).2.2.2 ⟨ne,hs⟩).1,
      fun t => ((ht s t hv).2.2.2 ⟨ne,hs⟩).2⟩
  obtain ⟨he,hb⟩ := hp.unique hv
  rw [he,hb]

end Level2
end OMA.S_mo_503481

namespace OMA.S_mo_503481

lemma baseProvided : PairsPresent := by
  obtain ⟨u,h,e,hu⟩ := universal
  refine ⟨⟨u,h,fun X => ⟨e,hu X⟩⟩, ?_⟩
  intro P
  obtain ⟨q,hq,eq,h⟩ := pairs P
  exact ⟨q,hq,fun X => ⟨eq,h X⟩⟩

lemma run_perm (S : Families) (X : Type) (e : X ≃ X) (R : Table X) :
    Level2.run S X (fun v => R (e ∘ v)) ↔ Level2.run S X R := by
  have left : leftSlot (fun v => R (e ∘ v)) =
      fun x y => leftSlot R (e x) (e y) :=
    funext fun x => funext fun y => propext (slot_eqv e _ _ _ R x y)
  have right : rightSlot (fun v => R (e ∘ v)) =
      fun x y => rightSlot R (e x) (e y) :=
    funext fun x => funext fun y => propext (slot_eqv e _ _ _ R x y)
  have u : singleSlot (fun v => R (e ∘ v)) = fun x => singleSlot R (e x) :=
    funext fun x => propext (slot_eqv e _ _ _ R x x)
  unfold Level2.run
  rw [left,right,u,valid_perm,family_perm]
  apply and_congr_right
  intro _
  simp only [Level2.Reply,Level2.aux,SizeIn,Readable,pair_perm,family_perm]
  apply or_congr
  · exact and_congr (e.forall_congr_right (q := fun x => ¬singleSlot R x)) Iff.rfl
  · have sp (x : X) :
        (∀ y, singleSlot R (e y) ↔ y = x) ↔ (∀ y, singleSlot R y ↔ y = e x) := by
      conv_rhs => rw [← e.forall_congr_right]
      simp
    simp only [sp]
    conv_rhs => rw [← e.exists_congr_right]

end OMA.S_mo_503481

namespace OMA.S_mo_503481

lemma secondKnown (base : PairsPresent) : SecondKnown := by
  intro S
  have hempty (X : Type) (he : IsEmpty X) (R : Table X) : ¬Level2.run S X R := by
    intro h
    obtain ⟨x,_⟩ := h.1.1
    exact he.false x
  obtain ⟨q,hq,h⟩ := step_of_identified hempty (run_perm S) (Level2.identified base S)
  obtain ⟨e,_⟩ := h ℕ
  refine ⟨q,hq,e,?_⟩
  intro X A B good
  obtain ⟨_,eval⟩ := h X
  exact (eval _).trans (Level2.answer_iff S good)

end OMA.S_mo_503481

open OMA.S_mo_503481

theorem OMA.solution : type_of% @OMA.S_mo_503481.main := by
  exact finish baseProvided (secondKnown baseProvided)
