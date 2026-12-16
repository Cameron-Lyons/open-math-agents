import OMAStatements.S_mo_154570

namespace OMA.S_mo_154570

def generated (g : Family) : Set Tape := Set.range (sectionSet g)

def plug (f : ℕ → Expr) : Expr → Expr
  | .atom a => .atom a
  | .input j => f j
  | .sub t e => .sub t (plug f e)
  | .neg e => .neg (plug f e)
  | .both e d => .both (plug f e) (plug f d)
  | .some e => .some (plug f e)

theorem plug_ev (g : Family) (f : ℕ → Expr) (e : Expr) (n : ℕ) :
    ev g (plug f e) n ↔ ev (fun j => sectionSet g (f j)) e n := by
  induction e generalizing n with
  | input => rfl
  | atom => rfl
  | sub t e ih => exact ih _
  | neg e ih => exact not_congr (ih n)
  | both e d he hd => exact and_congr (he _) (hd _)
  | some e ih => exact exists_congr fun _ => ih _

theorem plug_set (g : Family) (f : ℕ → Expr) (e : Expr) :
    sectionSet g (plug f e) = sectionSet (fun j => sectionSet g (f j)) e :=
  Set.ext (plug_ev g f e)

def params : Expr → ℕ
  | .atom _ => 0
  | .input i => i+1
  | .neg e | .sub _ e | .some e => params e
  | .both e d => max (params e) (params d)

theorem plug_bound (e d : Expr) : params (plug (fun _ => d) e) ≤ params d := by
  induction e with
  | atom => exact Nat.zero_le _
  | input => exact le_rfl
  | both a b ha hb => exact max_le ha hb
  | neg _ h | sub _ _ h | some _ h => exact h

theorem generated_ACA (g : Family) : ACA (generated g) := by
  constructor
  · refine ⟨.both (.input 0) (.neg (.input 0)),?_⟩
    ext n
    simp [sectionSet,ev]
  · intro v hv e
    choose f hf using (show ∀ j, ∃ a, sectionSet g a = v j from hv)
    exact ⟨plug f e,(plug_set g f e).trans (by rw [funext hf])⟩

theorem arithmetic_subset {M : Set Tape} (h : ACA M) : Arithmetic ∅ ⊆ M := by
  rintro _ ⟨e,rfl⟩
  exact h.2 _ (fun _ => h.1) e

def checkPosition (b : Bool) : Expr :=
  .both (.atom (.letter b))
    (if b then .neg (.sub (.right .id) (.input 0))
          else .sub (.right .id) (.input 0))

def disagree : Expr := .some (.neg (.both (.neg (checkPosition true))
                                             (.neg (checkPosition false))))

theorem check_disagree (Y : Tape) (w : ℕ) :
    ev (fun _ => Y) disagree w ↔ ¬agreed Y (word w) := by
  simp only [disagree,checkPosition,ev,Basic.holds,Term.get,Nat.unpair_pair,bit,if_true,if_false,Bool.false_eq_true]
  constructor
  · rintro ⟨i,hi⟩ ha
    apply hi
    constructor
    · rintro ⟨h,hn⟩
      exact hn ((ha i true h).mpr rfl)
    · rintro ⟨h,hp⟩
      exact Bool.false_ne_true ((ha i false h).mp hp)
  · intro hn
    by_contra he
    apply hn
    intro i b hb
    cases b
    · refine iff_of_false ?_ (by decide)
      exact fun h => he ⟨i,fun hg => hg.2 ⟨hb,h⟩⟩
    · refine iff_of_true ?_ rfl
      by_contra h
      exact he ⟨i,fun hg => hg.1 ⟨hb,h⟩⟩

theorem unused (Y : Tape) (s : Word) : ∃ t, s <+: t ∧ ¬agreed Y t := by
  classical
  let b := !decide (s.length ∈ Y)
  refine ⟨s ++ [b],List.prefix_append _ _,?_⟩
  intro h
  have he := h s.length b List.getElem?_concat_length
  by_cases hy : s.length ∈ Y <;> simp [b,hy] at he

theorem not_generic (X Y : Tape) (h : Y ∈ Arithmetic X) : ¬Generic Y X := by
  obtain ⟨e,rfl⟩ := h
  let Z := sectionSet (fun _ => X) e
  let D := sectionSet (fun _ => Z) disagree
  have hd : D ∈ Arithmetic X := ⟨plug (fun _ => e) disagree,plug_set _ _ _⟩
  have iffD (s : Word) : Encodable.encode s ∈ D ↔ ¬agreed Z s := by
    change ev _ _ _ ↔ _
    rw [check_disagree,word,Encodable.encodek]
    rfl
  intro hg
  obtain ⟨s,hs,ht⟩ := hg D hd (fun u => by
    obtain ⟨v,hv,hf⟩ := unused Z u
    exact ⟨v,hv,(iffD v).mpr hf⟩)
  exact (iffD s).mp ht hs

theorem separation : ¬Principle (Arithmetic ∅) := by
  intro h
  obtain ⟨Y,hy,hg⟩ := h ∅ (generated_ACA (fun _ => ∅)).1
  exact not_generic _ _ hy hg

end OMA.S_mo_154570

namespace OMA.S_mo_154570

/-- The acceptance columns include every set Turing below the oracle.
Undefined or inconsistent programs cause no problem. -/
def reports : Expr :=
  .some (.both (.neg (.sub (.right .id) disagree))
    (.some (.sub
      (.pair (.left (.left (.left .id)))
        (.pair (.right (.left (.left .id)))
          (.pair (.right (.left .id)) (.right .id)))) (.atom (.run true)))))

def indexSet (Y : Tape) := sectionSet (fun _ => Y) reports

theorem index_eq (Y : Tape) (e i : ℕ) :
    Nat.pair e i ∈ indexSet Y ↔ Report Y e i true := by
  change ev (fun _ => Y) reports _ ↔ _
  simp only [reports,ev,Term.get,Basic.holds,Nat.unpair_pair,check_disagree,not_not,Report]
  constructor
  · rintro ⟨w,h,⟨t,ht⟩⟩
    exact ⟨w,t,h,ht⟩
  · rintro ⟨w,t,h,ht⟩
    exact ⟨w,h,t,ht⟩

theorem no_bound {M N : Set Tape} (ha : ACA M)
    (h : ∀ Z ∈ M, ∃ X ∈ N, ∀ a, Column Z a ≠ X) :
    ∀ Y ∈ M, ∃ X ∈ N, ¬Reduces X Y := by
  intro Y hy
  obtain ⟨X,hx,hd⟩ := h (indexSet Y) (ha.2 _ (fun _ => hy) reports)
  refine ⟨X,hx,?_⟩
  rintro ⟨e,he⟩
  apply hd e
  ext i
  change Nat.pair e i ∈ indexSet Y ↔ _
  rw [index_eq,he]
  simp

end OMA.S_mo_154570

namespace OMA.S_mo_154570

open Encodable (encode decode encodek)

variable {p q r j : ℕ}

theorem Ext.refl (p : ℕ) : Ext p p := fun _ => List.prefix_refl _

theorem Ext.trans (h : Ext p q) (g : Ext q r) : Ext p r := fun i => (h i).trans (g i)

theorem preserves {s t : Word} {i : ℕ} {b : Bool}
    (h : s <+: t) (h1 : s[i]? = some b) : t[i]? = some b := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h1
  exact List.prefix_iff_getElem?.mp h i hi

def edit (p j : ℕ) (s : Word) : ℕ :=
  let L := ((decode p : Option (List Word)).getD []).length
  encode (List.ofFn fun i : Fin (max L (j+1)) => if i.val = j then s else row p i)

theorem row_edit (p j i : ℕ) (s : Word) :
    row (edit p j s) i = if i = j then s else row p i := by
  let L := ((decode p : Option (List Word)).getD []).length
  unfold edit
  simp only [row,encodek,Option.getD_some,List.getElem?_ofFn]
  by_cases hl : i < max L (j+1)
  · rw [dif_pos hl]
    rfl
  · have h := max_le_iff.mp (le_of_not_gt hl)
    rw [dif_neg hl,if_neg (Nat.ne_of_gt h.2),List.getElem?_eq_none h.1]

theorem edit_self (p j : ℕ) (s : Word) : row (edit p j s) j = s := by
  rw [row_edit,if_pos rfl]

theorem edit_ext {s : Word} (h : Ext p q) (he : row p j <+: s) : Ext p (edit q j s) := by
  intro i
  rw [row_edit]
  split
  · subst i
    exact he
  · exact h i

def Apart (j p q : ℕ) := ∀ i, i ≠ j → row p i = row q i

theorem Apart.symm (h : Apart j p q) : Apart j q p :=
  fun i hi => (h i hi).symm

theorem apart_edit (p j : ℕ) (s : Word) : Apart j p (edit p j s) := by
  intro i hi
  rw [row_edit,if_neg hi]

theorem Apart.lift (h : Apart j p q) (g : Ext q r) : Ext p (edit r j (row p j)) := by
  intro i
  rw [row_edit]
  split
  · subst i
    exact List.prefix_refl _
  · rename_i hi
    rw [h i hi]
    exact g i

def forces : Expr → ℕ → ℕ → Prop
  | .atom a, _, n => a.holds n
  | .input i, s, n => (row s i)[n]? = some true
  | .sub t e, s, n => forces e s (t.get n)
  | .neg e, s, n => ∀ t, Ext s t → ¬forces e t n
  | .both e d, s, n => forces e s n ∧ forces d s n
  | .some e, s, n => ∃ k, forces e s (Nat.pair n k)

theorem persistent (e : Expr) (n : ℕ) (h : Ext p q) (f : forces e p n) :
    forces e q n := by
  induction e generalizing n with
  | atom => exact f
  | input i => exact preserves (h i) f
  | sub t e ih => exact ih _ f
  | neg => exact fun _ ht => f _ (h.trans ht)
  | both _ _ he hd => exact ⟨he _ f.1,hd _ f.2⟩
  | some _ ih =>
    obtain ⟨k,hk⟩ := f
    exact ⟨k,ih _ hk⟩

theorem independent (e : Expr) (b : params e ≤ j) (n : ℕ) (h : Apart j p q)
    (f : forces e p n) : forces e q n := by
  induction e generalizing p q n with
  | atom => exact f
  | input i =>
    rw [forces,← h i (Nat.ne_of_lt b)]
    exact f
  | sub t e ih => exact ih b _ h f
  | neg e ih =>
    intro r hr he
    exact f _ (h.lift hr) (ih b _ (apart_edit r j (row p j)) he)
  | both a d he hd =>
    obtain ⟨ha,hb⟩ := max_le_iff.mp (show max (params a) (params d) ≤ j from b)
    exact ⟨he ha _ h f.1,hd hb _ h f.2⟩
  | some _ ih =>
    obtain ⟨k,hk⟩ := f
    exact ⟨k,ih b _ h hk⟩

end OMA.S_mo_154570

namespace OMA.S_mo_154570

def represent : Expr → Expr
  | .atom a => .sub (.right .id) (.atom a)
  | .input j => .sub (.pair (.left .id) (.pair (.const j) (.right .id))) (.atom .setbit)
  | .sub t e => .sub (.pair (.left .id) (compose t (.right .id))) (represent e)
  | .neg e => .neg (.some (.both
      (.sub (.pair (.left (.left .id)) (.right .id)) (.atom .extend))
      (.sub (.pair (.right .id) (.right (.left .id))) (represent e))))
  | .both e d => .both (represent e) (represent d)
  | .some e => .some (.sub
      (.pair (.left (.left .id)) (.pair (.right (.left .id)) (.right .id))) (represent e))
where
  compose : Term → Term → Term
    | .id, x => x
    | .const i, _ => .const i
    | .pair s t, x => .pair (compose s x) (compose t x)
    | .left t, x => .left (compose t x)
    | .right t, x => .right (compose t x)

theorem get_compose (s t : Term) (n : ℕ) :
    (represent.compose s t).get n = s.get (t.get n) := by
  induction s <;> simp_all [Term.get,represent.compose]

/-- The forcing relation for a single arithmetic definition is arithmetic
uniformly in the condition and input. -/
theorem correct (g : Family) (e : Expr) (p n : ℕ) :
    ev g (represent e) (Nat.pair p n) ↔ forces e p n := by
  induction e generalizing p n with
  | atom | input => simp [represent,ev,Term.get,forces,Basic.holds]
  | sub t e ih => simp only [represent,ev,Term.get,get_compose,Nat.unpair_pair,ih,forces]
  | neg e ih =>
    simp only [represent,ev,Term.get,Nat.unpair_pair,ih,forces,Basic.holds]
    exact ⟨fun h q hq he => h ⟨q,hq,he⟩,fun h ⟨q,hq,he⟩ => h q hq he⟩
  | both _ _ he hd => exact and_congr (he _ _) (hd _ _)
  | some _ ih => simp only [represent,ev,Term.get,Nat.unpair_pair,ih,forces]

def diag (e : Expr) : Tape := {i | forces (.neg e) i.unpair.1 (Nat.pair i.unpair.2 i)}

theorem diag_arith (e : Expr) : diag e ∈ Arithmetic ∅ := by
  let t := Term.pair (.left .id) (.pair (.right .id) .id)
  refine ⟨.sub t (represent (.neg e)),?_⟩
  ext i
  exact correct _ _ _ _

def win (e : Expr) (a p : ℕ) := ∃ i,
  (i ∈ diag e ∧ forces (.neg e) p (Nat.pair a i)) ∨
  (i ∉ diag e ∧ forces e p (Nat.pair a i))

theorem win_dense (e : Expr) (a p : ℕ) : ∃ q, Ext p q ∧ win e a q := by
  have zero : Nat.pair p a ∈ diag e ↔ forces (.neg e) p (Nat.pair a (Nat.pair p a)) := by
    simp only [diag,Set.mem_ofPred_eq,Nat.unpair_pair]
  by_cases h : ∃ q, Ext p q ∧ forces e q (Nat.pair a (Nat.pair p a))
  · obtain ⟨q,hq,hf⟩ := h
    exact ⟨q,hq,Nat.pair p a,Or.inr ⟨fun hi => (zero.mp hi) q hq hf,hf⟩⟩
  · have hf : forces (.neg e) p (Nat.pair a (Nat.pair p a)) :=
      fun q hq h' => h ⟨q,hq,h'⟩
    exact ⟨p,Ext.refl _,Nat.pair p a,Or.inl ⟨zero.mpr hf,hf⟩⟩

end OMA.S_mo_154570

namespace OMA.S_mo_154570

open Encodable (encode)

def land (e : Expr) (j p : ℕ) :=
  ∃ t : Word, t <+: row p j ∧ forces e p (encode t)

def settle (D : ℕ → Prop) (p : ℕ) := D p ∨ ∀ q, Ext p q → ¬D q

theorem settle_dense (D : ℕ → Prop) (p : ℕ) : ∃ q, Ext p q ∧ settle D q := by
  by_cases h : ∃ q, Ext p q ∧ D q
  · obtain ⟨q,hq,h⟩ := h
    exact ⟨q,hq,Or.inl h⟩
  · exact ⟨p,Ext.refl _,Or.inr fun q hq h' => h ⟨q,hq,h'⟩⟩

inductive Task where
  | truth (e : Expr) (n : ℕ)
  | miss (e : Expr) (a : ℕ)
  | meet (e : Expr) (j : ℕ)
  deriving Countable

def task : Task → ℕ → Prop
  | .truth e n => settle (fun p => forces e p n)
  | .miss e a => win e a
  | .meet e j => settle (land e j)

theorem task_dense (k : Task) (p : ℕ) : ∃ q, Ext p q ∧ task k q := by
  cases k with
  | truth | meet => exact settle_dense _ _
  | miss => exact win_dense _ _ _

structure Run where
  uses : ℕ → Prop
  joint : ∀ p, uses p → ∀ q, uses q → ∃ r, uses r ∧ Ext p r ∧ Ext q r
  meets : ∀ k, ∃ p, uses p ∧ task k p

structure Condition where
  val : ℕ

instance : Preorder Condition where
  le p q := Ext p.val q.val
  le_refl p := Ext.refl p.val
  le_trans _ _ _ h k := Ext.trans h k

open Order

theorem run_exists : Nonempty Run := by
  let := Encodable.ofCountable Task
  let D : Task → Cofinal Condition := fun k =>
    ⟨{p | task k p.val},by
      intro p
      obtain ⟨q,hq,h⟩ := task_dense k p.val
      exact ⟨⟨q⟩,h,hq⟩⟩
  let G := idealOfCofinals (Condition.mk 0) D
  refine ⟨⟨fun p => Condition.mk p ∈ G,?_,?_⟩⟩
  · intro p hp q hq
    obtain ⟨r,hr,h1,h2⟩ := G.directed _ hp _ hq
    exact ⟨r.val,hr,h1,h2⟩
  · intro k
    obtain ⟨p,h,hp⟩ := cofinal_meets_idealOfCofinals (Condition.mk 0) D k
    exact ⟨p.val,hp,h⟩

def grid (G : Run) : Family :=
  fun j => {n | ∃ p, G.uses p ∧ (row p j)[n]? = some true}

theorem read_row {G : Run} {p : ℕ} (h : G.uses p) {s : Word} {j : ℕ}
    (hp : s <+: row p j) : agreed (grid G j) s := by
  intro i b hb
  have he := preserves hp hb
  constructor
  · rintro ⟨q,hq,hq'⟩
    obtain ⟨r,_,h1,h2⟩ := G.joint p h q hq
    exact Option.some.inj ((preserves (h1 j) he).symm.trans (preserves (h2 j) hq'))
  · rintro rfl
    exact ⟨p,h,he⟩

theorem truth (G : Run) (e : Expr) (n : ℕ) :
    ev (grid G) e n ↔ ∃ p, G.uses p ∧ forces e p n := by
  induction e generalizing n with
  | atom a =>
    obtain ⟨p,hp,_⟩ := G.meets (.truth (.atom a) n)
    exact ⟨fun h => ⟨p,hp,h⟩,fun ⟨_,_,h⟩ => h⟩
  | input j => rfl
  | sub t e ih => exact ih _
  | neg e ih =>
    rw [ev,ih]
    constructor
    · intro h
      obtain ⟨p,hp,hf⟩ := G.meets (.truth e n)
      exact ⟨p,hp,hf.resolve_left (fun h' => h ⟨p,hp,h'⟩)⟩
    · rintro ⟨p,hp,hf⟩ ⟨q,hq,hg⟩
      obtain ⟨r,_,h1,h2⟩ := G.joint p hp q hq
      exact hf r h1 (persistent _ _ h2 hg)
  | both e d he hd =>
    rw [ev,he,hd]
    constructor
    · rintro ⟨⟨p,hp,hf⟩,⟨q,hq,hg⟩⟩
      obtain ⟨r,hr,h1,h2⟩ := G.joint p hp q hq
      exact ⟨r,hr,persistent _ _ h1 hf,persistent _ _ h2 hg⟩
    · rintro ⟨p,hp,hf,hg⟩
      exact ⟨⟨p,hp,hf⟩,⟨p,hp,hg⟩⟩
  | some e ih =>
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨p,hp,hf⟩ := (ih _).mp hi
      exact ⟨p,hp,i,hf⟩
    · rintro ⟨p,hp,i,hf⟩
      exact ⟨i,(ih _).mpr ⟨p,hp,hf⟩⟩

end OMA.S_mo_154570

namespace OMA.S_mo_154570

open Encodable (encode)

/-- If the row is unused in the definition of a dense set, we may edit
that row alone in a joint extension, preserving the positive decision. -/
theorem meets_dense (G : Run) (e : Expr) (j : ℕ) (hj : params e ≤ j)
    (hd : ∀ s : Word, ∃ t, s <+: t ∧ encode t ∈ sectionSet (grid G) e) :
    ∃ t, agreed (grid G j) t ∧ encode t ∈ sectionSet (grid G) e := by
  obtain ⟨p,hp,h⟩ := G.meets (.meet e j)
  rcases (show settle (land e j) p from h) with ⟨t,ht,hf⟩|hn
  · exact ⟨t,read_row hp ht,(truth G e _).mpr ⟨p,hp,hf⟩⟩
  · obtain ⟨t,ht,hm⟩ := hd (row p j)
    obtain ⟨q,hq,hf⟩ := (truth G e _).mp hm
    obtain ⟨r,_,h1,h2⟩ := G.joint p hp q hq
    apply False.elim
    apply hn _ (edit_ext h1 ht)
    refine ⟨t,?_,independent e hj _ (apart_edit r j t) (persistent e _ h2 hf)⟩
    rw [edit_self]


theorem enough_generics (G : Run) : Principle (generated (grid G)) := by
  rintro _ ⟨d,rfl⟩
  let j := params d
  refine ⟨grid G j,⟨.input j,rfl⟩,?_⟩
  rintro _ ⟨e,rfl⟩
  rw [← plug_set (grid G) (fun _ => d) e]
  exact meets_dense G _ j (plug_bound e d)

theorem missing (G : Run) (e : Expr) (a : ℕ) :
    Column (sectionSet (grid G) e) a ≠ diag e := by
  intro h
  obtain ⟨p,hp,i,hi⟩ := G.meets (.miss e a)
  have eq : ev (grid G) e (Nat.pair a i) ↔ i ∈ diag e := by
    change i ∈ Column (sectionSet (grid G) e) a ↔ _
    rw [h]
  rcases hi with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ((truth G (.neg e) _).mpr ⟨p,hp,h2⟩) (eq.mpr h1)
  · exact h1 (eq.mp ((truth G e _).mpr ⟨p,hp,h2⟩))

end OMA.S_mo_154570

open OMA.S_mo_154570

theorem OMA.solution : type_of% @OMA.S_mo_154570.main := by
  obtain ⟨G⟩ := run_exists
  have ha := generated_ACA (grid G)
  refine ⟨Set.countable_range _,generated_ACA _,separation,generated (grid G),
    Set.countable_range _,ha,enough_generics G,?_⟩
  intro N hn
  have missed : ∀ Z ∈ generated (grid G), ∃ X ∈ N, ∀ a, Column Z a ≠ X := by
    rintro _ ⟨e,rfl⟩
    exact ⟨diag e,arithmetic_subset hn (diag_arith e),missing G e⟩
  exact ⟨missed,no_bound ha missed⟩
