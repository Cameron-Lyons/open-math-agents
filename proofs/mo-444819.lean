import OMAStatements.S_mo_444819

/-!
# Characteristic sentences for arbitrary well-ordered times

We first identify the exact finite information carried by eventual
quantifier-free truth. A common bound excludes any finite set of
nonrecurring diagrams. This uses independent coordinates, including
at limit times. Two well-founded recursions then suffice. The first
is the carry rule in the statement. The second reconstructs the
intermediate history when composing Skolem responses. It never needs
to choose a winner for a play of limit length.
-/

namespace OMA.S_mo_444819

variable {L : Language} {n : ℕ}

def Expressed (P : Diagram L n → Prop) : Prop :=
  ∃ q : QF L n, ∀ d, evalQ d q ↔ P d

lemma negative {P : Diagram L n → Prop} (h : Expressed P) :
    Expressed (L := L) (n := n) (fun d => ¬P d) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨.neg q,fun d => not_congr (hq d)⟩

lemma finite_block {J : Type} [Finite J] (P : J → Diagram L n → Prop)
    (h : ∀ j, Expressed (P j)) : Expressed (L := L) (n := n) (fun d => ∀ j, P j d) := by
  suffices ∀ s : Set J, s.Finite →
      Expressed (L := L) (n := n) (fun d => ∀ j ∈ s, P j d) by
    simpa using this _ Set.finite_univ
  intro s fin
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨.yes,by simp [evalQ]⟩
  | @insert j s _ _ ih =>
    obtain ⟨a,ha⟩ := h j
    obtain ⟨b,hb⟩ := ih
    exact ⟨.conj a b,by simp [evalQ,ha,hb]⟩

lemma singles (d : Diagram L n) :
    Expressed (L := L) (n := n) (fun e => e = d) := by
  classical
  have lit (a : Atom L n) : Expressed (L := L) (n := n) (fun e => e a = d a) := by
    by_cases hd : d a
    · exact ⟨.atom a,by simp [evalQ,hd]⟩
    · exact ⟨.neg (.atom a),by simp [evalQ,hd]⟩
  obtain ⟨q,hq⟩ := finite_block (fun a e => e a = d a) lit
  exact ⟨q,fun e => (hq e).trans ⟨fun h => funext h,fun h a => congrFun h a⟩⟩

/-- Finite truth tables are genuinely quantifier-free. -/
lemma truth_table (P : Diagram L n → Prop) : Expressed P := by
  classical
  let J := {d : Diagram L n // ¬P d}
  obtain ⟨q,hq⟩ := finite_block (fun j : J => fun e => e ≠ j.val)
    (fun j => negative (singles j.val))
  refine ⟨q,fun e => (hq e).trans ?_⟩
  exact ⟨fun h => by_contra fun k => h ⟨e,k⟩ rfl,
    fun h j eq => j.property (eq ▸ h)⟩

end OMA.S_mo_444819

namespace OMA.S_mo_444819

variable {T : Type} [LinearOrder T] {t : T} {n : ℕ} {X Y : Type}
variable {v : Values t n X} {strict : Bool} {a b : Fin n → T} {x : Fin n → X}
variable {L : Language} {A : Model L X} {B : Model L Y}

lemma combine_legal (h : Legal strict v a) (k : Legal strict v b) :
    Legal strict v (fun i => max (a i) (b i)) := by
  intro i
  dsimp
  rcases max_choice (a i) (b i) with e|e
  · rw [e]
    exact h i
  · rw [e]
    exact k i

lemma earlier (le : ∀ i, a i ≤ b i) (h : Late v b x) : Late v a x := by
  intro i
  obtain ⟨r,hr,hi,eq⟩ := h i
  exact ⟨r,hr,(le i).trans hi,eq⟩

/-- Finitely many diagrams each missing from some late rectangle
can be excluded simultaneously. -/
lemma avoid (h : ∃ b, Legal strict v b) (s : Set (Diagram L n))
    (no : ∀ d ∈ s, d ∉ (colour strict A v).2) :
    ∃ b, Legal strict v b ∧ ∀ x, Late v b x → diag A x ∉ s := by
  classical
  have fin := Set.toFinite s
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,hb,by simp⟩
  | @insert d s _ _ ih =>
    obtain ⟨a,ha,miss⟩ := ih (fun e he => no e (Set.mem_insert_of_mem _ he))
    have excluded := no d (Set.mem_insert _ _)
    change ¬∀ b, Legal strict v b → ∃ x, Late v b x ∧ diag A x = d at excluded
    obtain ⟨b,hb,noneOf⟩ : ∃ b, Legal strict v b ∧ ¬∃ x, Late v b x ∧ diag A x = d := by
      by_contra nope
      exact excluded (fun b hb => by_contra fun n => nope ⟨b,hb,n⟩)
    refine ⟨_,combine_legal ha hb,?_⟩
    rintro x hx (eq|mem)
    · exact noneOf ⟨x,earlier (fun i => le_max_right _ _) hx,eq⟩
    · exact miss x (earlier (fun i => le_max_left _ _) hx) mem

def TailTest (strict : Bool) (A : Model L X) (v : Values t n X)
    (q : Diagram L n → Prop) : Prop :=
  ∃ b, Legal strict v b ∧ ∀ x, Late v b x → q (diag A x)

lemma eventual_iff (q : Diagram L n → Prop) :
    TailTest strict A v q ↔
      (colour strict A v).1 ∧ ∀ d ∈ (colour strict A v).2, q d := by
  constructor
  · rintro ⟨b,hb,all⟩
    refine ⟨⟨b,hb⟩,?_⟩
    intro d hd
    obtain ⟨x,hx,rfl⟩ := hd b hb
    exact all _ hx
  · rintro ⟨yes,ok⟩
    obtain ⟨b,hb,hx⟩ := avoid (A := A) yes {d | ¬q d}
      (fun d h hd => h (ok _ hd))
    exact ⟨b,hb,fun x h => by_contra fun bad => hx x h bad⟩

lemma available : (colour strict A v).1 ↔ TailTest strict A v (fun _ => True) := by
  rw [eventual_iff]
  simp

lemma recurs (d : Diagram L n) :
    d ∈ (colour strict A v).2 ↔ ¬TailTest strict A v (fun e => e ≠ d) := by
  classical
  constructor
  · intro h
    rintro ⟨b,hb,all⟩
    obtain ⟨x,hx,e⟩ := h b hb
    exact all x hx e
  · intro h b hb
    by_contra no
    exact h ⟨b,hb,fun x hx e => no ⟨x,hx,e⟩⟩

lemma compare_tables {w : Values t n Y} :
    (∀ q, TailTest strict A v q ↔ TailTest strict B w q) ↔
      colour strict A v = colour strict B w := by
  constructor
  · intro h
    apply Prod.ext
    · exact propext (available.trans ((h _).trans available.symm))
    · apply Set.ext
      intro d
      exact (recurs d).trans ((not_congr (h _)).trans (recurs d).symm)
  · intro eq q
    rw [eventual_iff,eventual_iff,eq]

lemma express_tail {q : QF L n} {P : Diagram L n → Prop}
    (h : ∀ d, evalQ d q ↔ P d) :
    Eventually strict A v q ↔ TailTest strict A v P := by
  simp only [Eventually,TailTest,h]

lemma compare_colours {w : Values t n Y} :
    (∀ q, Eventually strict A v q ↔ Eventually strict B w q) ↔
      colour strict A v = colour strict B w := by
  rw [← compare_tables]
  constructor
  · intro h P
    obtain ⟨q,hq⟩ := truth_table P
    exact (express_tail hq).symm.trans ((h q).trans (express_tail hq))
  · intro h q
    exact h (fun d => evalQ d q)

end OMA.S_mo_444819

namespace OMA.S_mo_444819

variable {T : Type} [LinearOrder T] {t : T} {n : ℕ} {I X Y : Type}

def firstGame (h : Past t (Record n I Y)) (b : Past t X) : Past t (Record n I X) :=
  fun i hi => ⟨(h i hi).i,(h i hi).dir,(h i hi).x,b i hi⟩

def secondGame (h : Past t (Record n I Y)) (b : Past t X) : Past t (Record n X Y) :=
  fun i hi => ⟨(h i hi).i,(h i hi).dir,b i hi,(h i hi).y⟩

variable [WellFoundedLT T] (f : Rule T n I X) (g : Rule T n X Y)

/-- Reconstruct the intermediate choice from the external history.
The two directions use opposite orders of evaluation. -/
noncomputable def middle (r : T) : Past r (Record n I Y) → Record n I Y → X :=
  wellFounded_lt.fix
    (C := fun s : T => Past s (Record n I Y) → Record n I Y → X)
    (fun s rec h m =>
      let b : Past s X := fun i hi => rec i hi (cut h i hi) (h i hi)
      if m.dir then (f s (firstGame h b) m.i).1 m.x
        else (g s (secondGame h b) m.i).2 m.y) r

noncomputable def inner (h : Past t (Record n I Y)) : Past t X :=
  fun r hr => middle f g r (cut h r hr) (h r hr)

lemma middle_eq (h : Past t (Record n I Y)) (m : Record n I Y) :
    middle f g t h m =
      if m.dir then (f t (firstGame h (inner f g h)) m.i).1 m.x
        else (g t (secondGame h (inner f g h)) m.i).2 m.y := by
  rw [middle,WellFounded.fix_eq]
  rfl

noncomputable def thread : Rule T n I Y :=
  fun r h i =>
    let b := inner f g h
    let early := f r (firstGame h b) i
    let late := g r (secondGame h b) i
    (late.1 ∘ early.1,early.2 ∘ late.2)

lemma split_move (h : Past t (Record n I Y)) (m : Record n I Y)
    (ob : Obeys (thread f g t h m.i) m) :
    Obeys (f t (firstGame h (inner f g h)) m.i)
      ⟨m.i,m.dir,m.x,middle f g t h m⟩ ∧
    Obeys (g t (secondGame h (inner f g h)) m.i)
      ⟨m.i,m.dir,middle f g t h m,m.y⟩ := by
  rw [middle_eq]
  cases e : m.dir <;> simp [Obeys,thread,e] at ob ⊢ <;> exact ob

/-- Every prefix, including a prefix of limit length, splits into
two compatible histories without making any new choices at the limit. -/
lemma split_play (h : Past t (Record n I Y)) (play : Follows (thread f g) h) :
    Follows f (firstGame h (inner f g h)) ∧ Follows g (secondGame h (inner f g h)) := by
  constructor
  · intro r hr
    exact (split_move f g (cut h r hr) (h r hr) (play r hr)).1
  · intro r hr
    exact (split_move f g (cut h r hr) (h r hr) (play r hr)).2

end OMA.S_mo_444819

namespace OMA.S_mo_444819

variable {T : Type} [LinearOrder T] {t : T} {n : ℕ} {X Y : Type}

def opposite (m : Record n Y X) : Record n X Y :=
  ⟨m.i,!m.dir,m.y,m.x⟩

def mirror (h : Past t (Record n Y X)) : Past t (Record n X Y) :=
  fun i hi => opposite (h i hi)

def reverseRule (f : Rule T n X Y) : Rule T n Y X :=
  fun r h i => (f r (mirror h) i).swap

lemma obey_mirror {w : (X → Y) × (Y → X)} {m : Record n Y X} :
    Obeys w.swap m → Obeys w (opposite m) := by
  cases e : m.dir <;> simp [Obeys,opposite,e]

lemma follows_mirror {f : Rule T n X Y} {h : Past t (Record n Y X)}
    (play : Follows (reverseRule f) h) : Follows f (mirror h) := by
  intro r hr
  exact obey_mirror (w := f r (mirror (cut h r hr)) (h r hr).i) (m := h r hr) (play r hr)

variable [WellFoundedLT T] {strict : Bool} {L : Language} {A : Model L X} {B : Model L Y}

lemma reversed (h : Duplicates strict T n A B) : Duplicates strict T n B A := by
  obtain ⟨f,win⟩ := h
  refine ⟨reverseRule f,?_⟩
  intro r play valid q
  exact (win r _ (follows_mirror valid) q).symm

lemma duplicates_self : Duplicates strict T n A A := by
  refine ⟨fun _ _ _ => (id,id),?_⟩
  intro r h follows q
  have e : leftMoves h = rightMoves h := by
    funext s hs
    have ob := follows s hs
    have eq : (h s hs).x = (h s hs).y := by
      cases ed : (h s hs).dir <;> simp [Obeys,ed] at ob
      · exact ob.symm
      · exact ob
    exact congrArg (fun x => ((h s hs).i,x)) eq
  rw [e]

end OMA.S_mo_444819

namespace OMA.S_mo_444819

variable {T : Type} [LinearOrder T] [WellFoundedLT T] {n : ℕ} {L : Language}
variable {X Y I : Type} {strict : Bool} {A : Model L X} {B : Model L Y}

/-- Preservation for arbitrary node tests. The branch in the sentence
and the history on the intermediate structure are both unchanged. -/
lemma transfer (dup : Duplicates strict T n A B) {φ : Sentence T L n I}
    (sat : Holds strict A φ) : Holds strict B φ := by
  obtain ⟨g,win⟩ := dup
  obtain ⟨f,accept⟩ := sat
  refine ⟨thread f g,?_⟩
  intro r h play
  obtain ⟨p,q⟩ := split_play f g h play
  have h1 := accept r _ p
  have e := compare_colours.mp (win r _ q)
  change colour strict A (history (rightMoves (firstGame h (inner f g h)))) =
    colour strict B (history (rightMoves h)) at e
  rw [← e]
  exact h1

/-- Build the colour table once. Its domain is the tree of syntactic
branches, with the elements of the source simply indexing the
infinitary conjunctions and disjunctions. -/
def characteristic (T : Type) [LinearOrder T] [WellFoundedLT T] (n : ℕ) (strict : Bool)
    (A : Model L X) : Sentence T L n X :=
  fun r w => {c | colour strict A (history (t := r) (fun i hi =>
    ((w i hi).1,(w i hi).2.2))) = c}

lemma characterize :
    Duplicates strict T n A B ↔ Holds strict B (characteristic T n strict A) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,fun r h e => compare_colours.mp (hf r h e)⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,fun r h e => compare_colours.mpr (hf r h e)⟩

end OMA.S_mo_444819

open OMA.S_mo_444819

theorem OMA.solution : type_of% @OMA.S_mo_444819.main := by
  intro T order wf n strict L X _ A
  have self : Holds strict A (characteristic T n strict A) :=
    characterize.mp duplicates_self
  have finite_colours : Finite (Colour L n) := by
    change Finite (Prop × (Diagram L n → Prop))
    infer_instance
  refine ⟨finite_colours,_,self,?_⟩
  intro Y _ B
  refine ⟨characterize,?_,?_⟩
  · exact fun h _ _ => ⟨transfer h,transfer (reversed h)⟩
  · exact fun h => characterize.mpr ((h X _).mp self)
