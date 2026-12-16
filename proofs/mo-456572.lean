import OMAStatements.S_mo_456572

/-!
# A countably infinite SK antichain of computable matchings

Proof credit: @Cameron-Lyons

Each graph has a total involution exchanging partners and fixing
isolated points. Its edge test is computable. Its mate function realizes
every true sentence in the graph, using a finite search over possible
one-point extensions. A finite-injury construction makes the mate
function of any other graph unable to decide even isolation here.

The first section verifies the oracle simulation and the priority
construction. The second implements finite witness search and assembles
realizer indices. The last uses a single fixed sentence to separate the
degrees.
-/

namespace OMA.S_mo_456572

open Nat.Partrec (Code)
open Encodable (encode)

def seg (f : ℕ → ℕ) (l : ℕ) := (List.range l).map f

lemma seg_fn (f : ℕ → ℕ) (l : ℕ) : List.ofFn (fun i : Fin l => f i) = seg f l := by
  apply List.ext_getElem
  · simp [seg]
  · intros
    simp [seg]

def trial (e : ℕ) (f : ℕ → ℕ) (x k : ℕ) : Option ℕ :=
  e.casesOn (some x) fun j =>
    Code.evaln k.unpair.2 (Code.ofNatCode j) (Nat.pair x (encode (seg f k.unpair.1)))

def scan (u : ℕ → Option ℕ) : ℕ → Option ℕ :=
  Nat.rec none (fun k r => r <|> u k)

def sim (e : ℕ) (f : ℕ → ℕ) (x s : ℕ) : Option ℕ :=
  scan (trial e f x) s

lemma scan_more {u : ℕ → Option ℕ} {s t v : ℕ} (h : scan u s = some v)
    (le : s ≤ t) : scan u t = some v := by
  induction le with
  | refl => exact h
  | step _ ih => change (scan u _ <|> u _) = _; rw [ih]; rfl

lemma scan_complete {u : ℕ → Option ℕ} {v : ℕ} (h : v ∈ Nat.rfindOpt u) :
    ∃ s, scan u s = some v := by
  obtain ⟨k,hk,hv⟩ := Part.mem_bind_iff.mp h
  have hn : ∀ m < k, u m = none := by
    intro m hm
    have p := Nat.rfind_min hk hm
    cases eq : u m with
    | none => rfl
    | some b => simp [eq] at p
  have zero (m : ℕ) (hm : m ≤ k) : scan u m = none := by
    induction m with
    | zero => rfl
    | succ l ih =>
      change (scan u l <|> u l) = _
      rw [ih (Nat.le_of_succ_le hm),hn l hm]
      rfl
  refine ⟨k+1,?_⟩
  change (scan u k <|> u k) = _
  rw [zero k le_rfl]
  exact Part.mem_coe.mp hv

lemma sim_complete {f : ℕ → ℕ} {e x v : ℕ} (h : v ∈ oracleEval e f x) :
    ∃ s, sim e f x s = some v := by
  cases e with
  | zero =>
    have r : v = x := by simpa [oracleEval] using h
    exact ⟨1,congrArg some r.symm⟩
  | succ e =>
    apply scan_complete
    simpa only [oracleEval,seg_fn] using! h

lemma sim_agrees {f : ℕ → ℕ} {e x v w s : ℕ} (h : v ∈ oracleEval e f x)
    (hw : sim e f x s = some w) : v = w := by
  obtain ⟨t,ht⟩ := sim_complete h
  exact Option.some.inj ((scan_more ht (le_max_left t s)).symm.trans (scan_more hw (le_max_right t s)))

lemma sim_local {f g : ℕ → ℕ} {s : ℕ} (h : ∀ i < s, f i = g i) (e x : ℕ) :
    sim e f x s = sim e g x s := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have hs : seg f k.unpair.1 = seg g k.unpair.1 := by
      apply List.map_congr_left
      intro a ha
      exact h a ((List.mem_range.mp ha).trans_le ((Nat.unpair_left_le k).trans k.le_succ))
    change (sim e f x k <|> trial e f x k) = (sim e g x k <|> trial e g x k)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp only [trial,hs]

end OMA.S_mo_456572

namespace OMA.S_mo_456572

/-! The history consists of triples (requirement, witness label, stage).
The last two components of the requirement name the oracle and its program.
New edges always link a still isolated marker to a fresh point of tag one. -/

abbrev Log := List (ℕ × ℕ × ℕ)

def src (q : ℕ) := q.unpair.1
def tgt (q : ℕ) := q.unpair.2.unpair.1
def prog (q : ℕ) := q.unpair.2.unpair.2
def task (s : ℕ) := s.unpair.1
def mark (q t : ℕ) := Nat.pair 0 (Nat.pair q t)
def tip (s : ℕ) := Nat.pair 1 s

def initial (z : ℕ) :=
  if z.unpair.1 = 2 then Nat.pair 3 z.unpair.2
  else if z.unpair.1 = 3 then Nat.pair 2 z.unpair.2 else z

def now (L : Log) (i z : ℕ) : ℕ :=
  L.foldr (fun a r =>
    if src a.1 = i then
      if z = mark a.1 a.2.1 then tip a.2.2
      else if z = tip a.2.2 then mark a.1 a.2.1 else r
    else r) (initial z)

def reset (L : Log) (q : ℕ) : ℕ :=
  L.foldr (fun a r => if a.1 < q then a.2.2 + 1 else r) 0

def query (L : Log) (s : ℕ) : ℕ := mark (task s) (reset L (task s))

def testTag (L : Log) (s : ℕ) : ℕ :=
  ((sim (prog (task s)) (now L (tgt (task s))) (query L s) s).getD 0).unpair.1

def Ready (L : Log) (s : ℕ) : Prop :=
  src (task s) ≠ tgt (task s) ∧ now L (src (task s)) (query L s) = query L s ∧
    testTag L s = 1

instance (L : Log) (s : ℕ) : Decidable (Ready L s) := by
  unfold Ready
  infer_instance

def tick (s : ℕ) (L : Log) : Log :=
  if Ready L s then (task s, reset L (task s), s) :: L else L

def hist : ℕ → Log := Nat.rec [] tick

def mateAt (s : ℕ) := now (hist s)
def bound (q s : ℕ) := reset (hist s) q
def witness (s : ℕ) := query (hist s) s
def Acts (s : ℕ) := Ready (hist s) s

variable {s t q i j z w : ℕ}

lemma acts_info (h : Acts s) :
    src (task s) ≠ tgt (task s) ∧
    mateAt s (src (task s)) (witness s) = witness s ∧
    ∃ v, sim (prog (task s)) (mateAt s (tgt (task s))) (witness s) s = some v ∧
      v.unpair.1 = 1 := by
  refine ⟨h.1,h.2.1,?_⟩
  have tag := h.2.2
  change ((sim (prog (task s)) (mateAt s (tgt (task s))) (witness s) s).getD 0).unpair.1 = 1 at tag
  cases eq : sim (prog (task s)) (mateAt s (tgt (task s))) (witness s) s with
  | none => rw [eq] at tag; exact (show (0:ℕ) ≠ 1 from Nat.zero_ne_one) tag |>.elim
  | some v => rw [eq] at tag; exact ⟨v,rfl,tag⟩

lemma mark_ne_tip (q t s : ℕ) : mark q t ≠ tip s := by
  intro e
  have a := congrArg (fun x : ℕ => x.unpair.1) e
  simp [mark,tip] at a

lemma witness_eq (s : ℕ) : witness s = mark (task s) (bound (task s) s) := rfl

lemma wit_ne (s : ℕ) : witness s ≠ tip s :=
  mark_ne_tip _ _ _

lemma old (h : ¬ Acts s) : hist (s+1) = hist s := if_neg h

lemma move (h : Acts s) (i z : ℕ) :
    mateAt (s+1) i z =
    if src (task s) = i then
      if z = witness s then tip s else if z = tip s then witness s else mateAt s i z
    else mateAt s i z := by
  have eh : hist (s+1) = (task s,bound (task s) s,s) :: hist s := if_pos h
  unfold mateAt
  rw [eh]
  rfl

lemma no_move (h : ¬ Acts s) (i z : ℕ) : mateAt (s+1) i z = mateAt s i z := by
  unfold mateAt
  rw [old h]

lemma reset_move (h : Acts s) (q : ℕ) :
    bound q (s+1) = if task s < q then s+1 else bound q s := by
  have eh : hist (s+1) = (task s,bound (task s) s,s) :: hist s := if_pos h
  unfold bound
  rw [eh]
  rfl

lemma no_reset (h : ¬ Acts s) (q : ℕ) : bound q (s+1) = bound q s := by
  unfold bound
  rw [old h]

lemma tip_fresh (i : ℕ) (h : s ≤ t) : mateAt s i (tip t) = tip t := by
  induction s with
  | zero => change initial _ = _; simp [initial,tip]
  | succ s ih =>
    have e : tip t ≠ tip s := by
      intro f
      have a := congrArg (fun z : ℕ => z.unpair.2) f
      simp [tip] at a
      omega
    have a : tip t ≠ witness s := Ne.symm (mark_ne_tip _ _ _)
    by_cases act : Acts s
    · rw [move act]
      simp [a,e,ih (Nat.le_of_succ_le h)]
    · rw [no_move act,ih (Nat.le_of_succ_le h)]

lemma reserved (s i r n : ℕ) (hr : 2 ≤ r) :
    mateAt s i (Nat.pair r n) = initial (Nat.pair r n) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have a : Nat.pair r n ≠ witness s := by
      intro f
      have e := congrArg (fun z : ℕ => z.unpair.1) f
      simp [witness_eq,mark] at e
      omega
    have b : Nat.pair r n ≠ tip s := by
      intro f
      have e := congrArg (fun z : ℕ => z.unpair.1) f
      simp [tip] at e
      omega
    by_cases act : Acts s
    · rw [move act]
      simp [a,b,ih]
    · rw [no_move act,ih]

lemma initial_inv (z : ℕ) : initial (initial z) = z := by
  generalize h : z.unpair = ab
  obtain ⟨a,b⟩ := ab
  have hd := Nat.pair_eq_of_unpair_eq h
  subst z
  by_cases h2 : a = 2
  · subst a; simp [initial]
  by_cases h3 : a = 3
  · subst a; simp [initial]
  simp [initial,h2,h3]

lemma mate_inv (s i z : ℕ) : mateAt s i (mateAt s i z) = z := by
  induction s generalizing z with
  | zero => exact initial_inv z
  | succ s ih =>
    by_cases act : Acts s
    · by_cases a : src (task s) = i
      · subst i
        have b := (acts_info act).2.1
        have c := tip_fresh (src (task s)) (le_refl s)
        by_cases w : z = witness s
        · subst z; simp [move act, Ne.symm (wit_ne s)]
        by_cases v : z = tip s
        · subst z; simp [move act, Ne.symm (wit_ne s)]
        have x : mateAt s (src (task s)) z ≠ witness s := by
          intro e
          exact w ((ih z).symm.trans ((congrArg (mateAt s _) e).trans b))
        have y : mateAt s (src (task s)) z ≠ tip s := by
          intro e
          exact v ((ih z).symm.trans ((congrArg (mateAt s _) e).trans c))
        simp [move act,w,v,x,y,ih]
      · simp [move act,a,ih]
    · simp only [no_move act,ih]

end OMA.S_mo_456572

namespace OMA.S_mo_456572
open Nat.Partrec (Code)
open Primrec (fst snd const unpair)

/-! Effectivity of the stage construction, including the bounded
simulation on initial segments of the current oracle. -/

lemma pr_src : Primrec src := fst.comp unpair
lemma pr_tgt : Primrec tgt := fst.comp (unpair.comp (snd.comp unpair))
lemma pr_prog : Primrec prog := snd.comp (unpair.comp (snd.comp unpair))
lemma pr_task : Primrec task := fst.comp unpair
lemma pr_mark : Primrec₂ mark :=
  Primrec₂.natPair.comp (const 0) (Primrec₂.natPair.comp fst snd)
lemma pr_tip : Primrec tip := Primrec₂.natPair.comp (const 1) Primrec.id
lemma pr_initial : Primrec initial :=
  Primrec.ite (Primrec.eq.comp (fst.comp unpair) (const 2))
    (Primrec₂.natPair.comp (const 3) (snd.comp unpair))
    (Primrec.ite (Primrec.eq.comp (fst.comp unpair) (const 3))
      (Primrec₂.natPair.comp (const 2) (snd.comp unpair)) Primrec.id)

variable {X : Type} [Primcodable X]

lemma pr_reset {L : X → Log} {q : X → ℕ} (h : Primrec L) (k : Primrec q) :
    Primrec (fun a => reset (L a) (q a)) := by
  let g (a : X) (v : (ℕ × ℕ × ℕ) × ℕ) := if v.1.1 < q a then v.1.2.2+1 else v.2
  have hg : Primrec₂ g := by
    have t : Primrec fun w : X × (ℕ × ℕ × ℕ) × ℕ => w.2.1 := fst.comp snd
    exact Primrec.ite (Primrec.nat_lt.comp (fst.comp t) (k.comp fst))
      (Primrec.succ.comp (snd.comp (snd.comp t))) (snd.comp snd)
  exact Primrec.list_foldr h (const 0) hg

lemma pr_now {L : X → Log} {i z : X → ℕ} (h : Primrec L) (u : Primrec i) (v : Primrec z) :
    Primrec (fun a => now (L a) (i a) (z a)) := by
  let g (a : X) (w : (ℕ × ℕ × ℕ) × ℕ) :=
    if src w.1.1 = i a then
      if z a = mark w.1.1 w.1.2.1 then tip w.1.2.2
      else if z a = tip w.1.2.2 then mark w.1.1 w.1.2.1 else w.2
    else w.2
  have hg : Primrec₂ g := by
    have t : Primrec fun w : X × (ℕ × ℕ × ℕ) × ℕ => w.2.1 := fst.comp snd
    have b := pr_mark.comp (fst.comp t) (fst.comp (snd.comp t))
    have c := pr_tip.comp (snd.comp (snd.comp t))
    exact Primrec.ite (Primrec.eq.comp (pr_src.comp (fst.comp t)) (u.comp fst))
      (Primrec.ite (Primrec.eq.comp (v.comp fst) b) c
        (Primrec.ite (Primrec.eq.comp (v.comp fst) c) b (snd.comp snd))) (snd.comp snd)
  exact Primrec.list_foldr h (pr_initial.comp v) hg

lemma pr_trial {L : X → Log} {i e x k : X → ℕ} (h : Primrec L) (b : Primrec i)
    (p : Primrec e) (w : Primrec x) (r : Primrec k) :
    Primrec (fun a => trial (e a) (now (L a) (i a)) (x a) (k a)) := by
  have arr : Primrec₂ (fun (a : X) z => now (L a) (i a) z) :=
    pr_now (h.comp fst) (b.comp fst) snd
  have hs : Primrec (fun a => seg (now (L a) (i a)) (k a).unpair.1) :=
    Primrec.list_map (Primrec.list_range.comp (fst.comp (unpair.comp r))) arr
  have arg := Primrec₂.natPair.comp w (Primrec.encode.comp hs)
  have budget := snd.comp (unpair.comp r)
  have progCode : Primrec Code.ofNatCode := Primrec.ofNat Code
  have execute : Primrec₂ fun (a : X) j =>
      Code.evaln (k a).unpair.2 (Code.ofNatCode j)
        (Nat.pair (x a) (Encodable.encode (seg (now (L a) (i a)) (k a).unpair.1))) :=
    Code.primrec_evaln.comp (((budget.comp fst).pair (progCode.comp snd)).pair (arg.comp fst))
  exact Primrec.nat_casesOn p (Primrec.option_some.comp w) execute

lemma pr_sim {L : X → Log} {i e x s : X → ℕ} (h : Primrec L) (b : Primrec i)
    (p : Primrec e) (w : Primrec x) (r : Primrec s) :
    Primrec (fun a => sim (e a) (now (L a) (i a)) (x a) (s a)) := by
  have hs : Primrec₂ fun (a : X) (v : ℕ × Option ℕ) =>
      v.2 <|> trial (e a) (now (L a) (i a)) (x a) v.1 :=
    Primrec.option_orElse.comp (snd.comp snd)
      (pr_trial (h.comp fst) (b.comp fst) (p.comp fst) (w.comp fst) (fst.comp snd))
  exact Primrec.nat_rec' r (const none) hs

lemma pr_tick : Primrec₂ tick := by
  have s : Primrec fun a : ℕ × Log => a.1 := fst
  have L : Primrec fun a : ℕ × Log => a.2 := snd
  have q := pr_task.comp s
  have i := pr_src.comp q
  have j := pr_tgt.comp q
  have t := pr_reset L q
  have x := pr_mark.comp q t
  have y := pr_sim L j (pr_prog.comp q) x s
  have tag := fst.comp (unpair.comp (Primrec.option_getD.comp y (const 0)))
  have ready : PrimrecPred fun a : ℕ × Log => Ready a.2 a.1 :=
    (Primrec.eq.comp i j).not.and
      ((Primrec.eq.comp (pr_now L i x) x).and (Primrec.eq.comp tag (const 1)))
  exact Primrec.ite ready (Primrec.list_cons.comp (q.pair (t.pair s)) L) L

lemma pr_hist : Primrec hist := Primrec.nat_rec₁ [] pr_tick

end OMA.S_mo_456572

namespace OMA.S_mo_456572

variable {i s t x y : ℕ}

lemma moved_stays (h : mateAt s i x ≠ x) (le : s ≤ t) :
    mateAt t i x = mateAt s i x := by
  induction le with
  | refl => rfl
  | @step k _ ih =>
    by_cases a : Acts k
    · rw [move a]
      split
      next e =>
        subst i
        have nx : x ≠ witness k := by
          intro ex
          subst x
          exact h (ih.symm.trans (acts_info a).2.1)
        have nt : x ≠ tip k := by
          intro ex
          subst x
          exact h (ih.symm.trans (tip_fresh _ le_rfl))
        rw [if_neg nx,if_neg nt,ih]
      next => exact ih
    · rw [no_move a,ih]

lemma settles (i x : ℕ) : ∃ y s, ∀ t ≥ s, mateAt t i x = y := by
  by_cases h : ∃ s, mateAt s i x ≠ x
  · obtain ⟨s,hs⟩ := h
    exact ⟨_,s,fun _ ht => moved_stays hs ht⟩
  · exact ⟨x,0,fun t _ => Classical.byContradiction fun ne => h ⟨t,ne⟩⟩

noncomputable def mate (i x : ℕ) := Classical.choose (settles i x)

lemma eventual (i x : ℕ) : ∃ s, ∀ t ≥ s, mateAt t i x = mate i x :=
  Classical.choose_spec (settles i x)

lemma limit_eq (h : ∀ t ≥ s, mateAt t i x = y) : mate i x = y := by
  obtain ⟨k,hk⟩ := eventual i x
  exact (hk (max s k) (le_max_right _ _)).symm.trans (h _ (le_max_left _ _))

lemma into_limit (a : mateAt s i x = y) (ne : x ≠ y) : mate i x = y :=
  limit_eq (s := s) fun _ ht =>
    (moved_stays (fun e => ne (e.symm.trans a)) ht).trans a

lemma mate_invol (i : ℕ) : Function.Involutive (mate i) := by
  intro x
  obtain ⟨s,hs⟩ := eventual i x
  apply limit_eq (s := s)
  intro t ht
  rw [← hs t ht,mate_inv]

lemma limit_reserved (i r n : ℕ) (hr : 2 ≤ r) :
    mate i (Nat.pair r n) = initial (Nat.pair r n) :=
  limit_eq (s := 0) fun t _ => reserved t i r n hr

lemma segment_settles (i m : ℕ) :
    ∃ S, ∀ s ≥ S, ∀ x < m, mateAt s i x = mate i x := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨S,u⟩ := ih
    obtain ⟨T,v⟩ := eventual i n
    refine ⟨max S T,?_⟩
    intro s hs x hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with lt | rfl
    · exact u s ((le_max_left _ _).trans hs) x lt
    · exact v s ((le_max_right _ _).trans hs)

/-- A pair with endpoints x and y can only have been added by stage x+y. -/
lemma seen_early (h : mateAt t i x = y) (ht : x+y+1 ≤ t) :
    mateAt (x+y+1) i x = y := by
  induction ht with
  | refl => exact h
  | @step k hk ih =>
    have lb : x+y+1 ≤ k := hk
    apply ih
    by_cases a : Acts k
    · rw [move a] at h
      have big : k ≤ tip k := Nat.right_le_pair _ _
      split at h
      next =>
        split at h
        · omega
        · rw [if_neg (show x ≠ tip k by omega)] at h; exact h
      next => exact h
    · rwa [no_move a] at h

def adjacent (i x y : ℕ) : Prop := x ≠ y ∧ mateAt (x+y+1) i x = y
instance (i x y : ℕ) : Decidable (adjacent i x y) := by unfold adjacent; infer_instance

lemma edge_iff (i x y : ℕ) : adjacent i x y ↔ x ≠ y ∧ mate i x = y := by
  constructor
  · exact fun h => ⟨h.1,into_limit h.2 h.1⟩
  · rintro ⟨ne,e⟩
    obtain ⟨s,hs⟩ := eventual i x
    exact ⟨ne,seen_early ((hs (max s (x+y+1)) (le_max_left _ _)).trans e) (le_max_right _ _)⟩

def graph (i : ℕ) : Presentation where
  functions := []
  relations := [2]
  act := fun _ _ => 0
  test := fun _ l => decide (adjacent i (l.getD 0 0) (l.getD 1 0))
  computable_act := (Primrec.const 0).to_comp
  computable_test := by
    have l : Primrec fun w : ℕ × List ℕ => w.2 := Primrec.snd
    have x := (Primrec.list_getD 0).comp l (Primrec.const 0)
    have y := (Primrec.list_getD 0).comp l (Primrec.const 1)
    have k := Primrec.succ.comp (Primrec.nat_add.comp x y)
    have f := pr_now (pr_hist.comp k) (Primrec.const i) x
    have p : PrimrecPred fun w : ℕ × List ℕ => adjacent i (w.2.getD 0 0) (w.2.getD 1 0) :=
      (Primrec.eq.comp x y).not.and (Primrec.eq.comp f y)
    exact p.decide.to_comp

end OMA.S_mo_456572

namespace OMA.S_mo_456572

variable {q s t u x : ℕ}

lemma bound_le (q s : ℕ) : bound q s ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases a : Acts k
    · rw [reset_move a]; split
      · exact le_rfl
      · exact ih.trans k.le_succ
    · rw [no_reset a]; exact ih.trans k.le_succ

lemma bound_mono (q : ℕ) (le : s ≤ t) : bound q s ≤ bound q t := by
  induction le with
  | refl => exact le_rfl
  | @step k _ ih =>
    by_cases a : Acts k
    · rw [reset_move a]
      split
      · exact ih.trans ((bound_le q k).trans k.le_succ)
      · exact ih
    · rw [no_reset a]; exact ih

def Quiet (q s : ℕ) := ∀ t ≥ s, Acts t → q ≤ task t

lemma same_bound (h : Quiet q s) (le : s ≤ t) : bound q t = bound q s := by
  induction le with
  | refl => rfl
  | @step k ks ih =>
    by_cases a : Acts k
    · rw [reset_move a, if_neg (not_lt.mpr (h k ks a)), ih]
    · rw [no_reset a,ih]

lemma adds_edge (a : Acts s) : mateAt (s+1) (src (task s)) (witness s) = tip s := by
  rw [move a,if_pos rfl,if_pos rfl]

lemma acts_once (a : Acts s) (b : Acts t) (lt : s < t)
    (h : witness t = witness s) (e : task t = task s) : False := by
  have z := (acts_info b).2.1
  rw [h,e] at z
  have ns : mateAt (s+1) (src (task s)) (witness s) ≠ witness s :=
    (adds_edge a) ▸ (wit_ne s).symm
  exact ns ((moved_stays ns lt).symm.trans z)

/-- Finite injury. Once smaller priorities have stopped acting, this
requirement keeps the same marker and can act at most once. -/
lemma quiet_exists (q : ℕ) : ∃ S, Quiet q S := by
  induction q with
  | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨S,hS⟩ := ih
    by_cases h : ∃ s ≥ S, Acts s ∧ task s = q
    · obtain ⟨s,hs,a,eq⟩ := h
      refine ⟨s+1,?_⟩
      intro t ht b
      have H : S ≤ t := hs.trans (Nat.le_of_succ_le ht)
      rcases Nat.eq_or_lt_of_le (hS t H b) with he|lt
      · have same : witness t = witness s := by
          rw [witness_eq,witness_eq,eq,← he,same_bound hS H,same_bound hS hs]
        exact (acts_once a b ht same (he.symm.trans eq.symm)).elim
      · exact lt
    · refine ⟨S,?_⟩
      intro t ht b
      exact lt_of_le_of_ne (hS t ht b) (fun e => h ⟨t,ht,b,e.symm⟩)

lemma origin_at (i q t n : ℕ) (h : mateAt n i (mark q t) ≠ mark q t) :
    ∃ s, Acts s ∧ task s = q ∧ bound q s = t := by
  induction n with
  | zero =>
    change initial _ ≠ _ at h
    simp [initial,mark] at h
  | succ k ih =>
    by_cases a : Acts k
    · by_cases w : mark q t = witness k
      · rw [witness_eq,mark,mark,Nat.pair_eq_pair,Nat.pair_eq_pair] at w
        exact ⟨k,a,w.2.1.symm,by rw [w.2.1]; exact w.2.2.symm⟩
      · rw [move a,if_neg w,if_neg (mark_ne_tip _ _ _),ite_self] at h
        exact ih h
    · rw [no_move a] at h
      exact ih h

lemma origin (i q t : ℕ) (h : mate i (mark q t) ≠ mark q t) :
    ∃ s, Acts s ∧ task s = q ∧ bound q s = t := by
  obtain ⟨n,hg⟩ := eventual i (mark q t)
  exact origin_at i q t n (by rwa [hg n le_rfl])

lemma safe_after (a : Acts s) (mx : ∀ k, bound (task s) k ≤ bound (task s) s)
    (h : s < t) (b : Acts t) : task s < task t := by
  have eq : bound (task s) t = bound (task s) s :=
    le_antisymm (mx t) (bound_mono _ h.le)
  rcases lt_trichotomy (task s) (task t) with lt|same|larger
  · exact lt
  · have w : witness t = witness s := by rw [witness_eq,witness_eq,← same,eq]
    exact (acts_once a b h w same.symm).elim
  · have H := mx (t+1)
    rw [reset_move b,if_pos larger] at H
    exact (Nat.not_succ_le_self t (H.trans ((bound_le _ _).trans h.le))).elim

lemma secure (a : Acts s) (mx : ∀ k, bound (task s) k ≤ bound (task s) s)
    (x : ℕ) (hx : x < s) :
    mateAt s (tgt (task s)) x = mate (tgt (task s)) x := by
  symm
  apply limit_eq (s := s)
  intro t ht
  induction ht with
  | refl => rfl
  | @step k hk ih =>
    by_cases b : Acts k
    · rw [move b]
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · rw [if_neg (acts_info a).1]
      · have r := safe_after a mx lt b
        have h1 := bound_mono (task k) (show s+1 ≤ k from lt)
        rw [reset_move a,if_pos r] at h1
        have h2 : bound (task k) k ≤ witness k :=
          (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
        have h3 : k ≤ tip k := Nat.right_le_pair _ _
        rw [if_neg (show x ≠ witness k by omega),if_neg (show x ≠ tip k by omega),ite_self,ih]
    · rw [no_move b,ih]

end OMA.S_mo_456572

namespace OMA.S_mo_456572

def Predicts (i j e : ℕ) : Prop :=
  ∀ x, ∃ d ∈ oracleEval e (mate j) x, (d.unpair.1 = 1 ↔ mate i x = x)

lemma not_fixed_if_predicts (q S : ℕ) (hS : Quiet q S) (ne : src q ≠ tgt q)
    (p : Predicts (src q) (tgt q) (prog q)) :
    mate (src q) (mark q (bound q S)) ≠ mark q (bound q S) := by
  let x := mark q (bound q S)
  intro fixed
  obtain ⟨v,hv,tag⟩ := p x
  have first := tag.mpr fixed
  obtain ⟨b,hb⟩ := sim_complete hv
  obtain ⟨u,hu⟩ := segment_settles (tgt q) b
  let k := Nat.pair q (max S (max b u))
  have big := Nat.right_le_pair q (max S (max b u))
  have later : S ≤ k := (le_max_left _ _).trans big
  have budget : b ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans big)
  have stable : u ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans big)
  have sch : task k = q := by simp [k,task]
  have w : witness k = x := by rw [witness_eq,sch,same_bound hS later]
  have free : mateAt k (src q) x = x := by
    by_contra nn
    exact nn ((into_limit rfl (Ne.symm nn)).symm.trans fixed)
  have output : sim (prog q) (mateAt k (tgt q)) x k = some v := by
    apply scan_more (s := b) _ budget
    exact (sim_local (hu k stable) _ _).trans hb
  have a : Acts k := by
    unfold Acts Ready
    change src (task k) ≠ tgt (task k) ∧ mateAt k (src (task k)) (witness k) = witness k ∧
      ((sim (prog (task k)) (mateAt k (tgt (task k))) (witness k) k).getD 0).unpair.1 = 1
    rw [sch,w,output]
    exact ⟨ne,free,first⟩
  have bad := into_limit (adds_edge a) (wit_ne k)
  rw [sch,w] at bad
  exact wit_ne k (w.trans ((show mate (src q) x = x from fixed).symm.trans bad))

/-- No program using the mate function of a different graph decides
which points remain isolated. The final marker would have had to move.
But a move protects the very computation predicting that it stays fixed. -/
lemma no_prediction (i j e : ℕ) (ne : i ≠ j) : ¬ Predicts i j e := by
  intro p
  let q := Nat.pair i (Nat.pair j e)
  have a1 : src q = i := by simp [src,q]
  have a2 : tgt q = j := by simp [tgt,q]
  have a3 : prog q = e := by simp [prog,q]
  have different : src q ≠ tgt q := by rwa [a1,a2]
  have works : Predicts (src q) (tgt q) (prog q) := by rwa [a1,a2,a3]
  obtain ⟨S,hS⟩ := quiet_exists q
  have fixed := not_fixed_if_predicts q S hS different works
  obtain ⟨s,a,eq,same⟩ := origin _ _ _ fixed
  have mx (k : ℕ) : bound (task s) k ≤ bound (task s) s := by
    rw [eq,same]
    rcases le_total k S with h|h
    · exact bound_mono q h
    · exact (same_bound hS h).le
  obtain ⟨v,run,tag⟩ := (acts_info a).2.2
  rw [sim_local (secure a mx)] at run
  rw [eq,a2,a3] at run
  obtain ⟨d,hd,hiff⟩ := p (witness s)
  have yes := hiff.mp ((congrArg (fun z : ℕ => z.unpair.1) (sim_agrees hd run)).trans tag)
  rw [witness_eq,eq,same,← a1] at yes
  exact fixed yes

end OMA.S_mo_456572

namespace OMA.S_mo_456572
open Primrec (fst snd const)
open Nat.Partrec (Code)
open Encodable (encode)

/-- A bounded algorithm on initial segments, with correct output on every
success and eventual success on all sufficiently long initial segments. -/
def Reads (f : ℕ → ℕ) {X Y : Type} [Primcodable X] [Primcodable Y] (g : X → Y) : Prop :=
  ∃ a : X → List ℕ → Option Y, Primrec₂ a ∧
    (∀ x k y, a x (seg f k) = some y → y = g x) ∧
    ∀ x, ∃ l, ∀ k ≥ l, a x (seg f k) = some (g x)

namespace Reads

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] {f : ℕ → ℕ}

lemma basic {g : X → Y} (h : Primrec g) : Reads f g :=
  ⟨fun x _ => some (g x), Primrec.option_some.comp (h.comp fst),
    fun _ _ _ e => (Option.some.inj e).symm,fun _ => ⟨0,fun _ _ => rfl⟩⟩

lemma self (f : ℕ → ℕ) : Reads f f := by
  refine ⟨fun x l => l[x]?,Primrec.list_getElem?.comp snd fst,?_,?_⟩
  · intro x k y h
    by_cases lt : x < k
    · simp [seg,List.getElem?_range lt] at h
      exact h.symm
    · have e : (seg f k)[x]? = none := List.getElem?_eq_none (by simp [seg,Nat.le_of_not_lt lt])
      cases e.symm.trans h
  · exact fun x => ⟨x+1,fun _ lt => by simp [seg,List.getElem?_range (show x < _ from lt)]⟩

lemma comp {a : Y → Z} {b : X → Y} (ha : Reads f a) (hb : Reads f b) :
    Reads f (fun x => a (b x)) := by
  obtain ⟨g,pg,sg,tg⟩ := ha
  obtain ⟨h,ph,sh,th⟩ := hb
  have p : Primrec₂ (fun (u : X × List ℕ) y => g y u.2) := pg.comp snd (snd.comp fst)
  refine ⟨fun x l => (h x l).bind (fun y => g y l),Primrec.option_bind ph p,?_,?_⟩
  · intro x k z eq
    obtain ⟨y,hy,hz⟩ := Option.bind_eq_some_iff.mp eq
    rw [sh x k y hy] at hz
    exact sg _ _ _ hz
  · intro x
    obtain ⟨r,hr⟩ := th x
    obtain ⟨s,hs⟩ := tg (b x)
    refine ⟨max r s,fun k hk => ?_⟩
    dsimp only
    rw [hr k ((le_max_left _ _).trans hk)]
    exact hs k ((le_max_right _ _).trans hk)

lemma pair {a : X → Y} {b : X → Z} (ha : Reads f a) (hb : Reads f b) :
    Reads f (fun x => (a x,b x)) := by
  obtain ⟨g,pg,sg,tg⟩ := ha
  obtain ⟨h,ph,sh,th⟩ := hb
  have combine : Primrec₂ (fun (w : X × List ℕ) (y : Y) => (h w.1 w.2).map (Prod.mk y)) := by
    have p : Primrec₂ (fun (u : (X × List ℕ) × Y) (z : Z) => (u.2,z)) :=
      (snd.comp fst).pair snd
    exact Primrec.option_map (Primrec.comp ph fst) p
  refine ⟨fun x l => (g x l).bind (fun y => (h x l).map (Prod.mk y)),
    Primrec.option_bind pg combine,?_,?_⟩
  · intro x k z eq
    obtain ⟨u,hu,hz⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [sg x k u hu,sh x k v hv]
  · intro x
    obtain ⟨r,hr⟩ := tg x
    obtain ⟨s,hs⟩ := th x
    refine ⟨max r s,fun k hk => ?_⟩
    dsimp only
    rw [hr k ((le_max_left _ _).trans hk),hs k ((le_max_right _ _).trans hk)]
    rfl

lemma lift₂ {U : Type} [Primcodable U] {k : Y → Z → U} (p : Primrec₂ k)
    {a : X → Y} {b : X → Z} (ha : Reads f a) (hb : Reads f b) :
    Reads f (fun x => k (a x) (b x)) :=
  (basic (show Primrec (Function.uncurry k) from p)).comp (ha.pair hb)

lemma branch {a b : X → Y} {t : X → Bool}
    (h : Reads f t) (p : Reads f a) (q : Reads f b) :
    Reads f (fun x => bif t x then a x else b x) :=
  (basic (show Primrec (fun w : Bool × Y × Y => bif w.1 then w.2.1 else w.2.2) from
    Primrec.cond fst (fst.comp snd) (snd.comp snd))).comp (h.pair (p.pair q))

end Reads

lemma code_option {g : ℕ → Option ℕ} (p : Primrec g) :
    ∃ c : Code, ∀ x y, y ∈ c.eval x ↔ g x = some y := by
  have pp : Computable₂ fun x (_ : ℕ) => g x := (p.comp fst).to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt pp))
  refine ⟨c,?_⟩
  intro x y
  rw [hc]
  exact (Nat.rfindOpt_mono (fun _ t => t)).trans
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩

lemma from_trial {f : ℕ → ℕ} {j x v : ℕ}
    (ok : ∀ l y, y ∈ (Code.ofNatCode j).eval (Nat.pair x (encode (seg f l))) → y = v)
    (hit : ∃ l, v ∈ (Code.ofNatCode j).eval (Nat.pair x (encode (seg f l)))) :
    v ∈ oracleEval (j+1) f x := by
  obtain ⟨l,h⟩ := hit
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp h
  have ht : trial (j+1) f x (Nat.pair l k) = some v := by
    simp only [trial,Nat.unpair_pair]; exact hk
  have dom := Nat.rfindOpt_dom.mpr (show ∃ n a, a ∈ trial (j+1) f x n from ⟨_,v,ht⟩)
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨m,hm⟩ := Nat.rfindOpt_spec hy
  have eq := ok m.unpair.1 y (Code.evaln_sound hm)
  subst y
  simpa only [oracleEval,seg_fn] using! hy

/-- Specialize a program to the current tuple of parameters. At a universal
quantifier the result must itself be an index, uniformly in the tuple. -/
lemma bind_index {f : ℕ → ℕ} {r : List ℕ → ℕ} (h : Reads f r) :
    ∃ b : List ℕ → ℕ, Primrec b ∧ ∀ v x, r (x::v) ∈ oracleEval (b v) f x := by
  obtain ⟨g,p,ok,hit⟩ := h
  let unpack := Denumerable.ofNat (List ℕ)
  have pk : Primrec unpack := Primrec.ofNat _
  let alg := fun n : ℕ => g (n.unpair.2.unpair.1 :: unpack n.unpair.1)
    (unpack n.unpair.2.unpair.2)
  have pg : Primrec alg := p.comp
    (Primrec.list_cons.comp (fst.comp (Primrec.unpair.comp (snd.comp Primrec.unpair)))
      (pk.comp (fst.comp Primrec.unpair)))
    (pk.comp (snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))))
  obtain ⟨c,hc⟩ := code_option pg
  let b := fun v : List ℕ => encode (Code.curry c (encode v)) + 1
  refine ⟨b,Primrec.succ.comp (Primrec.encode.comp
    (Code.primrec₂_curry.comp (const c) Primrec.encode)),?_⟩
  intro v x
  have ev (l y : ℕ) : y ∈ (Code.ofNatCode (encode (Code.curry c (encode v)))).eval
      (Nat.pair x (encode (seg f l))) ↔ g (x::v) (seg f l) = some y := by
    have rt : Code.ofNatCode (encode (Code.curry c (encode v))) = Code.curry c (encode v) :=
      Denumerable.ofNat_encode (Code.curry c (encode v))
    rw [rt,Code.eval_curry,hc]
    simp only [alg,unpack,Nat.unpair_pair,Denumerable.ofNat_encode]
  obtain ⟨l,hl⟩ := hit (x::v)
  exact from_trial (fun k y hy => ok _ k y ((ev k y).mp hy)) ⟨l,(ev l _).mpr (hl l le_rfl)⟩

end OMA.S_mo_456572

namespace OMA.S_mo_456572

/-! An involution commuting with the mate function acts by graph
automorphisms. Each formula mentions only a finite set of parameters. -/

def Symmetry (i : ℕ) (σ : ℕ → ℕ) : Prop :=
  Function.Involutive σ ∧ σ 0 = 0 ∧ ∀ x, σ (mate i x) = mate i (σ x)

def Fixes (σ : ℕ → ℕ) (L : List ℕ) : Prop := ∀ x ∈ L, σ x = x

lemma fixes_append {L K : List ℕ} {σ : ℕ → ℕ} (h : Fixes σ (L ++ K)) :
    Fixes σ L ∧ Fixes σ K :=
  ⟨fun x hx => h x (List.mem_append_left _ hx),fun x hx => h x (List.mem_append_right _ hx)⟩

lemma fixed_list {L : List ℕ} {σ : ℕ → ℕ} (h : Fixes σ L) : L.map σ = L := by
  exact (List.map_congr_left h).trans (List.map_id L)

variable {i : ℕ} {σ : ℕ → ℕ}

lemma get_map (a : Symmetry i σ) (v : List ℕ) (k : ℕ) :
    (v.map σ)[k]?.getD 0 = σ (v[k]?.getD 0) := by
  rw [List.getElem?_map]
  cases v[k]? with
  | some _ => rfl
  | none => exact a.2.1.symm

lemma term_data (i : ℕ) (t : Term) :
    (∃ L, ∀ σ, Symmetry i σ → Fixes σ L → ∀ v,
      t.value (graph i) (v.map σ) = σ (t.value (graph i) v)) ∧
    Primrec (fun v => t.value (graph i) v) := by
  cases t with
  | var k =>
    exact ⟨⟨[],fun _ a _ v => get_map a v k⟩,
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const k))
        (Primrec.const 0)⟩
  | param x => exact ⟨⟨[x],fun _ _ h _ => (h x (by simp)).symm⟩,Primrec.const x⟩
  | app _ _ _ => exact ⟨⟨[],fun _ a _ _ => a.2.1.symm⟩,Primrec.const 0⟩

def args (i : ℕ) {k : ℕ} (ts : Fin k → Term) (v : List ℕ) :=
  List.ofFn fun j => (ts j).value (graph i) v

lemma args_data (i : ℕ) {k : ℕ} (ts : Fin k → Term) :
    (∃ L, ∀ σ, Symmetry i σ → Fixes σ L → ∀ v,
      args i ts (v.map σ) = (args i ts v).map σ) ∧ Primrec (args i ts) := by
  induction k with
  | zero =>
    simp only [args,List.ofFn_zero,List.map_nil]
    exact ⟨⟨[],fun _ _ _ _ => trivial⟩,Primrec.const _⟩
  | succ k ih =>
    obtain ⟨⟨L,h⟩,a⟩ := term_data i (ts 0)
    obtain ⟨⟨K,g⟩,b⟩ := ih (fun j => ts j.succ)
    have e : args i ts = fun v => (ts 0).value (graph i) v :: args i (fun j : Fin k => ts j.succ) v := by
      funext v
      simp only [args,List.ofFn_succ]
    rw [e]
    refine ⟨⟨L++K,?_⟩,Primrec.list_cons.comp a b⟩
    intro σ sy fx v
    obtain ⟨f1,f2⟩ := fixes_append fx
    simp only [List.map_cons,h σ sy f1,g σ sy f2]

lemma adj_map (a : Symmetry i σ) (x y : ℕ) : adjacent i (σ x) (σ y) ↔ adjacent i x y := by
  simp only [edge_iff,← a.2.2,ne_eq,a.1.injective.eq_iff]

lemma atom_data (i : ℕ) (u : Atom) :
    (∃ L, ∀ σ, Symmetry i σ → Fixes σ L → ∀ v,
      u.holds (graph i) (v.map σ) ↔ u.holds (graph i) v) ∧
    ∃ t : List ℕ → Bool, Primrec t ∧ ∀ v, t v = true ↔ u.holds (graph i) v := by
  cases u with
  | equal s t =>
    obtain ⟨⟨L,h⟩,a⟩ := term_data i s
    obtain ⟨⟨K,g⟩,b⟩ := term_data i t
    refine ⟨⟨L++K,?_⟩,_,(Primrec.eq.comp a b).decide,?_⟩
    · intro σ sy fx v
      obtain ⟨f1,f2⟩ := fixes_append fx
      rw [Atom.holds,Atom.holds,h _ sy f1,g _ sy f2,sy.1.injective.eq_iff]
    · intro v; exact decide_eq_true_iff
  | relation _ _ ts =>
    obtain ⟨⟨L,h⟩,p⟩ := args_data i ts
    let u := fun v => (args i ts v).getD 0 0
    let w := fun v => (args i ts v).getD 1 0
    have x : Primrec u := (Primrec.list_getD 0).comp p (Primrec.const 0)
    have y : Primrec w := (Primrec.list_getD 0).comp p (Primrec.const 1)
    have k := Primrec.succ.comp (Primrec.nat_add.comp x y)
    have f := pr_now (pr_hist.comp k) (Primrec.const i) x
    have test : PrimrecPred fun v => adjacent i (u v) (w v) :=
      (Primrec.eq.comp x y).not.and (Primrec.eq.comp f y)
    refine ⟨⟨L,?_⟩,_,test.decide,fun _ => Iff.rfl⟩
    intro σ sy fx v
    change decide (adjacent i (u (v.map σ)) (w (v.map σ))) = true ↔
      decide (adjacent i (u v) (w v)) = true
    simp only [decide_eq_true_eq,u,w,h σ sy fx,List.getD_eq_getElem?_getD,get_map sy,adj_map sy]

lemma formula_finite (i : ℕ) (p : Formula) :
    ∃ L, ∀ σ, Symmetry i σ → Fixes σ L → ∀ v,
      p.holds (graph i) (v.map σ) ↔ p.holds (graph i) v := by
  induction p with
  | atom a =>
    obtain ⟨L,h⟩ := (atom_data i a).1
    exact ⟨L,fun σ sy fx v => h σ sy fx v⟩
  | negAtom a =>
    obtain ⟨L,h⟩ := (atom_data i a).1
    exact ⟨L,fun σ sy fx v => not_congr (h σ sy fx v)⟩
  | conj _ _ ih ik =>
    obtain ⟨L,h⟩ := ih
    obtain ⟨K,g⟩ := ik
    exact ⟨L++K,fun σ sy fx v => and_congr (h σ sy (fixes_append fx).1 v)
      (g σ sy (fixes_append fx).2 v)⟩
  | disj _ _ ih ik =>
    obtain ⟨L,h⟩ := ih
    obtain ⟨K,g⟩ := ik
    exact ⟨L++K,fun σ sy fx v => or_congr (h σ sy (fixes_append fx).1 v)
      (g σ sy (fixes_append fx).2 v)⟩
  | ex p ih =>
    obtain ⟨L,h⟩ := ih
    refine ⟨L,?_⟩
    intro σ sy fx v
    rw [Formula.holds,Formula.holds]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := sy.1.surjective y
      exact ⟨z,(h _ sy fx (z::v)).mp hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨σ y,(h _ sy fx (y::v)).mpr hy⟩
  | all p ih =>
    obtain ⟨L,h⟩ := ih
    refine ⟨L,?_⟩
    intro σ sy fx v
    rw [Formula.holds,Formula.holds]
    constructor
    · exact fun g y => (h _ sy fx (y::v)).mp (g (σ y))
    · intro g y
      obtain ⟨z,rfl⟩ := sy.1.surjective y
      exact (h _ sy fx (z::v)).mpr (g z)

end OMA.S_mo_456572

namespace OMA.S_mo_456572

def exch (m : ℕ → ℕ) (x y z : ℕ) :=
  if z = x then y else if z = y then x else if z = m x then m y
    else if z = m y then m x else z

lemma exchange_comm {m : ℕ → ℕ} (inv : Function.Involutive m) {x y : ℕ}
    (same : m x = x ↔ m y = y) (z : ℕ) :
    exch m x y (m z) = m (exch m x y z) := by
  have ix := inv x
  have iy := inv y
  have iz := inv z
  unfold exch
  grind

lemma exchange_inv {m : ℕ → ℕ} (inv : Function.Involutive m) {x y : ℕ}
    (same : m x = x ↔ m y = y) : Function.Involutive (exch m x y) := by
  have a : exch m x y x = y := by simp [exch]
  have b : exch m x y y = x := by unfold exch; split <;> simp_all
  have c := exchange_comm inv same x
  have d := exchange_comm inv same y
  intro z
  by_cases e : z = x
  · rw [e,a,b]
  by_cases g : z = y
  · rw [g,b,a]
  by_cases k : z = m x
  · rw [k,c,a,d,b]
  by_cases l : z = m y
  · rw [l,d,b,c,a]
  have fr : exch m x y z = z := by simp [exch,e,g,k,l]
  rw [fr,fr]

def high (L : List ℕ) := L.foldr max 0 + 1

lemma pr_high : Primrec high := by
  have p : Primrec₂ (fun (_ : List ℕ) (v : ℕ × ℕ) => max v.1 v.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.succ.comp (Primrec.list_foldr Primrec.id (Primrec.const 0) p)

lemma high_gt {L : List ℕ} {x : ℕ} (h : x ∈ L) : x < high L := by
  unfold high
  apply Nat.lt_succ_of_le
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

noncomputable def spare (i x : ℕ) (L : List ℕ) :=
  Nat.pair (if mate i x = x then 4 else 2) (high L)

lemma spare_info (i x : ℕ) (L : List ℕ) :
    (mate i x = x ↔ mate i (spare i x L) = spare i x L) ∧
    high L ≤ spare i x L ∧ high L ≤ mate i (spare i x L) := by
  by_cases e : mate i x = x
  · rw [spare,if_pos e,limit_reserved _ _ _ (by decide)]
    simp [initial, e, Nat.right_le_pair]
  · rw [spare,if_neg e,limit_reserved _ _ _ (by decide)]
    simp [initial, e, Nat.right_le_pair,Nat.pair_eq_pair]

lemma replace_point (i x : ℕ) (L : List ℕ) (hz : 0 ∈ L) (hx : x ∉ L) (hm : mate i x ∉ L) :
    ∃ σ, Symmetry i σ ∧ Fixes σ L ∧ σ x = spare i x L := by
  let y := spare i x L
  obtain ⟨same,hy,hy'⟩ := spare_info i x L
  have fixes : Fixes (exch (mate i) x y) L := by
    intro z hz
    have c : z ≠ x := by rintro rfl; contradiction
    have d : z ≠ mate i x := by rintro rfl; contradiction
    have a : z ≠ y := ne_of_lt ((high_gt hz).trans_le hy)
    have b : z ≠ mate i y := ne_of_lt ((high_gt hz).trans_le hy')
    simp [exch,c,d,a,b]
  exact ⟨_,⟨exchange_inv (mate_invol i) same,fixes 0 hz,exchange_comm (mate_invol i) same⟩,
    fixes,by simp [exch]⟩

end OMA.S_mo_456572

namespace OMA.S_mo_456572

abbrev Selector := List ℕ → ℕ

def protectedList (L v : List ℕ) := (0::L) ++ v

lemma pr_protected (L : List ℕ) : Primrec (protectedList L) :=
  Primrec.list_append.comp (Primrec.const (0 :: L)) Primrec.id

def access (L : List ℕ) (k : ℕ) : Selector := fun v => (protectedList L v).getD k 0

def freshPoint (L : List ℕ) (r : ℕ) : Selector :=
  fun v => Nat.pair r (high (protectedList L v))

/-- For each fixed tuple length we have a finite list of oracle-computable
representatives covering all possible one-point extensions up to symmetry. -/
lemma representatives (i : ℕ) (p : Formula) (n : ℕ) :
    ∃ C : List Selector, (∀ c ∈ C, Reads (mate i) c) ∧
    ∀ v : List ℕ, v.length = n → ∀ x, ∃ c ∈ C,
      (p.holds (graph i) (x::v) ↔ p.holds (graph i) (c v::v)) := by
  obtain ⟨L,inv⟩ := formula_finite i p
  let basic := (List.range ((0::L).length + n)).map (access L)
  let paired := basic.map (fun c => fun v => mate i (c v))
  let C := (basic ++ paired) ++ [freshPoint L 2,freshPoint L 4]
  have hb : ∀ c ∈ basic, Reads (mate i) c := by
    intro c hc
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    exact Reads.basic ((Primrec.list_getD 0).comp (pr_protected L) (Primrec.const k))
  refine ⟨C,?_,?_⟩
  · intro c hc
    have hf (r : ℕ) : Reads (mate i) (freshPoint L r) :=
      Reads.basic (Primrec₂.natPair.comp (Primrec.const _) (pr_high.comp (pr_protected L)))
    rcases List.mem_append.mp hc with h|h
    · rcases List.mem_append.mp h with m|m
      · exact hb _ m
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
        exact (Reads.self _).comp (hb _ ha)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact hf 2
      · exact hf 4
  · intro v len x
    let D := protectedList L v
    have named (z : ℕ) (hz : z ∈ D) : ∃ c ∈ basic, c v = z := by
      obtain ⟨k,hk,eq⟩ := List.getElem_of_mem hz
      have lt : k < (0::L).length + n := by simp [D,protectedList,len] at hk ⊢; omega
      refine ⟨access L k,List.mem_map.mpr ⟨k,List.mem_range.mpr lt,rfl⟩,?_⟩
      change D.getD k 0 = z
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,eq]
      rfl
    by_cases hx : x ∈ D
    · obtain ⟨c,hc,ec⟩ := named x hx
      exact ⟨c,List.mem_append_left _ (List.mem_append_left _ hc),by rw [ec]⟩
    by_cases hm : mate i x ∈ D
    · obtain ⟨c,hc,ec⟩ := named _ hm
      refine ⟨fun u => mate i (c u),List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨c,hc,rfl⟩)),?_⟩
      simp only [ec,mate_invol i x]
    obtain ⟨σ,hσ,fix,moved⟩ := replace_point i x D (by simp [D,protectedList]) hx hm
    have hz : Fixes σ ((0::L)++v) := fix
    obtain ⟨hl,hv⟩ := fixes_append hz
    have hp := inv σ hσ (fun a ha => hl a (List.mem_cons_of_mem _ ha)) (x::v)
    rw [List.map_cons,fixed_list hv,moved] at hp
    let r := if mate i x = x then 4 else 2
    have hfr : freshPoint L r ∈ C := by
      apply List.mem_append_right
      unfold r
      split <;> simp
    exact ⟨freshPoint L r,hfr,hp.symm⟩

lemma choose_from {f : ℕ → ℕ} {b : List ℕ → Bool} (hb : Reads f b)
    (C : List Selector) (hc : ∀ c ∈ C, Reads f c) :
    ∃ W : Selector, Reads f W ∧
      ∀ v, (∃ c ∈ C, b (c v::v) = true) → b (W v::v) = true := by
  induction C with
  | nil =>
    refine ⟨fun _ => 0,Reads.basic (Primrec.const 0),?_⟩
    simp
  | cons c C ih =>
    obtain ⟨W,rW,correct⟩ := ih (fun a h => hc a (List.mem_cons_of_mem _ h))
    have rc := hc c (List.mem_cons_self ..)
    have test := hb.comp (Reads.lift₂ Primrec.list_cons rc (Reads.basic Primrec.id))
    refine ⟨_,Reads.branch test rc rW,?_⟩
    rintro v ⟨a,ha,eq⟩
    change b ((bif b (c v::v) then c v else W v)::v) = true
    cases h : b (c v::v) with
    | true => exact h
    | false =>
      rcases List.mem_cons.mp ha with rfl|g
      · rw [eq] at h; contradiction
      · exact correct v ⟨a,g,eq⟩

lemma witness_search {i n : ℕ} {p : Formula} {b : List ℕ → Bool}
    (hb : Reads (mate i) b) (answer : Bool)
    (test : ∀ v x y, List.length v = n →
      (p.holds (graph i) (x::v) ↔ p.holds (graph i) (y::v)) → b (x::v) = b (y::v)) :
    ∃ W : Selector, Reads (mate i) W ∧
      ∀ v, List.length v = n → (∃ x, b (x::v) = answer) → b (W v::v) = answer := by
  let u := fun v => decide (b v = answer)
  have ru : Reads (mate i) u := (Reads.basic (Primrec.dom_bool (fun x => decide (x = answer)))).comp hb
  obtain ⟨C,hc,rep⟩ := representatives i p n
  obtain ⟨W,rw',choose⟩ := choose_from ru C hc
  refine ⟨W,rw',?_⟩
  rintro v len ⟨x,hx⟩
  obtain ⟨c,mem,good⟩ := rep v len x
  exact of_decide_eq_true (choose v ⟨c,mem,decide_eq_true ((test v x _ len good).symm.trans hx)⟩)

end OMA.S_mo_456572

namespace OMA.S_mo_456572

def Realizable (i : ℕ) (p : Formula) (n : ℕ) : Prop :=
  ∃ (b : List ℕ → Bool) (r : List ℕ → ℕ),
    Reads (mate i) b ∧ Reads (mate i) r ∧
    (∀ v : List ℕ, v.length = n → (b v = true ↔ p.holds (graph i) v)) ∧
    ∀ v : List ℕ, v.length = n → p.holds (graph i) v → p.realizes (graph i) (mate i) v (r v)

variable {i n : ℕ} {p q : Formula}

lemma search_sub {b : List ℕ → Bool} (read : Reads (mate i) b)
    (truth : ∀ v : List ℕ, v.length = n+1 → (b v = true ↔ p.holds (graph i) v))
    (answer : Bool) :
    ∃ W : Selector, Reads (mate i) W ∧
      ∀ v, List.length v = n → (∃ x, b (x::v) = answer) → b (W v::v) = answer := by
  apply witness_search (p := p) read
  intro v x y len e
  have iff : b (x::v) = true ↔ b (y::v) = true :=
    (truth _ (by simp [len])).trans (e.trans (truth _ (by simp [len])).symm)
  revert iff
  cases b (x::v) <;> cases b (y::v) <;> simp

lemma do_exists (h : Realizable i p (n+1)) : Realizable i (.ex p) n := by
  obtain ⟨b,r,hb,hr,test,ok⟩ := h
  obtain ⟨W,pr,find⟩ := search_sub hb test true
  have ins : Reads (mate i) (fun v => W v :: v) :=
    Reads.lift₂ Primrec.list_cons pr (Reads.basic Primrec.id)
  have pick (v : List ℕ) (len : v.length = n) (yes : (Formula.ex p).holds (graph i) v) :
      b (W v::v) = true := by
    rw [Formula.holds] at yes
    obtain ⟨x,hx⟩ := yes
    exact find v len ⟨x,(test _ (by simp [len])).mpr hx⟩
  refine ⟨_,_,hb.comp ins,Reads.lift₂ Primrec₂.natPair (hr.comp ins) pr,?_,?_⟩
  · intro v len
    exact ⟨fun h => ⟨W v,(test _ (by simp [len])).mp h⟩,pick v len⟩
  · intro v len h
    simp only [Formula.realizes,Nat.unpair_pair]
    exact ok _ (by simp [len]) ((test _ (by simp [len])).mp (pick v len h))

lemma do_all (h : Realizable i p (n+1)) : Realizable i (.all p) n := by
  obtain ⟨b,r,hb,hr,test,ok⟩ := h
  obtain ⟨W,pr,find⟩ := search_sub hb test false
  obtain ⟨program,pc,run⟩ := bind_index hr
  have ins : Reads (mate i) (fun v => W v :: v) :=
    Reads.lift₂ Primrec.list_cons pr (Reads.basic Primrec.id)
  refine ⟨_,program,hb.comp ins,Reads.basic pc,?_,?_⟩
  · intro v len
    rw [Formula.holds]
    constructor
    · intro t x
      apply (test _ (by simp [len])).mp
      cases e : b (x::v) with
      | true => rfl
      | false =>
        have a := find v len ⟨x,e⟩
        change b (W v::v) = true at t
        rw [t] at a
        contradiction
    · exact fun h => (test (W v::v) (by simp [len])).mpr (h _)
  · intro v len h
    rw [Formula.holds] at h
    rw [Formula.realizes]
    exact fun x => ⟨_,run v x,ok _ (by simp [len]) (h x)⟩

lemma do_and (hp : Realizable i p n) (hq : Realizable i q n) :
    Realizable i (.conj p q) n := by
  obtain ⟨b,r,hb,hr,t,s⟩ := hp
  obtain ⟨c,w,hc,hw,u,v⟩ := hq
  refine ⟨_,_,Reads.lift₂ (Primrec.dom_bool₂ Bool.and) hb hc,
    Reads.lift₂ Primrec₂.natPair hr hw,?_,?_⟩
  · intro z len
    simp only [Formula.holds,Bool.and_eq_true,t _ len,u _ len]
  · intro z len h
    rw [Formula.holds] at h
    simp only [Formula.realizes,Nat.unpair_pair]
    exact ⟨s _ len h.1,v _ len h.2⟩

lemma do_or (hp : Realizable i p n) (hq : Realizable i q n) :
    Realizable i (.disj p q) n := by
  obtain ⟨b,r,hb,hr,t,s⟩ := hp
  obtain ⟨c,w,hc,hw,u,v⟩ := hq
  have left := Reads.lift₂ Primrec₂.natPair (Reads.basic (Primrec.const 1)) hr
  have right := Reads.lift₂ Primrec₂.natPair (Reads.basic (Primrec.const 2)) hw
  refine ⟨_,_,Reads.lift₂ (Primrec.dom_bool₂ Bool.or) hb hc,
    Reads.branch hb left right,?_,?_⟩
  · intro z len
    simp only [Formula.holds,Bool.or_eq_true,t _ len,u _ len]
  · intro z len h
    rw [Formula.holds] at h
    cases e : b z with
    | true =>
      simp only [Formula.realizes,Bool.cond_true,Nat.unpair_pair]
      exact Or.inl ⟨trivial,s _ len ((t _ len).mp e)⟩
    | false =>
      have np : ¬ p.holds (graph i) z := fun a => Bool.false_ne_true (e.symm.trans ((t _ len).mpr a))
      simp only [Formula.realizes,Bool.cond_false,Nat.unpair_pair]
      exact Or.inr ⟨trivial,v _ len (h.resolve_left np)⟩

lemma realizer (i : ℕ) (p : Formula) (n : ℕ) : Realizable i p n := by
  induction p generalizing n with
  | atom a =>
    obtain ⟨b,hb,t⟩ := (atom_data i a).2
    exact ⟨b,_,Reads.basic hb,Reads.basic (Primrec.const 0),fun v _ => t v,fun _ _ h => h⟩
  | negAtom a =>
    obtain ⟨b,hb,t⟩ := (atom_data i a).2
    refine ⟨_,_,Reads.basic ((Primrec.dom_bool Bool.not).comp hb),Reads.basic (Primrec.const 0),
      ?_,fun _ _ h => h⟩
    intro v _
    rw [Formula.holds,← t]
    simp
  | conj _ _ ih ik => exact do_and (ih _) (ik _)
  | disj _ _ ih ik => exact do_or (ih _) (ik _)
  | ex _ ih => exact do_exists (ih _)
  | all _ ih => exact do_all (ih _)

end OMA.S_mo_456572

namespace OMA.S_mo_456572

def link : Atom :=
  .relation 0 2 (fun j => if j.val = 0 then .var 1 else .var 0)

def ask : Formula := .all (.disj (.all (.negAtom link)) (.ex (.atom link)))

lemma ask_valid (i : ℕ) : ask.valid (graph i) 0 := by
  have h : link.valid (graph i) 2 := by
    refine ⟨rfl,?_⟩
    intro j
    dsimp only
    split <;> simp [Term.valid]
  exact ⟨h,h⟩

lemma link_iff (i x y : ℕ) : link.holds (graph i) [y,x] ↔ x ≠ y ∧ mate i x = y := by
  change decide (adjacent i x y) = true ↔ _
  exact decide_eq_true_iff.trans (edge_iff i x y)

lemma ask_true (i : ℕ) : ask.holds (graph i) [] := by
  intro x
  by_cases h : mate i x = x
  · left
    intro y hy
    obtain ⟨ne,e⟩ := (link_iff i x y).mp hy
    exact ne (h.symm.trans e)
  · exact Or.inr ⟨mate i x,(link_iff i x _).mpr ⟨Ne.symm h,rfl⟩⟩

lemma prediction {i j e : ℕ} (h : ask.realizes (graph i) (mate j) [] e) : Predicts i j e := by
  intro x
  obtain ⟨d,hd,r⟩ := h x
  refine ⟨d,hd,?_⟩
  rcases r with ⟨first,left⟩|⟨second,right⟩
  · refine ⟨fun _ => ?_, fun _ => first⟩
    by_contra ne
    obtain ⟨_,_,no⟩ := left (mate i x)
    exact no ((link_iff i x _).mpr ⟨Ne.symm ne,rfl⟩)
  · obtain ⟨ne,edge⟩ := (link_iff i x _).mp right
    exact ⟨fun h => ((show (2:ℕ) ≠ 1 by decide) (second.symm.trans h)).elim,fun eq => (ne (eq.symm.trans edge)).elim⟩

/-- Each oracle for which all true sentences have realizers is inherited
downward along an SK reduction. -/
def Enough (A : Presentation) (f : ℕ → ℕ) : Prop :=
  ∀ p : Formula, p.valid A 0 → p.holds A [] → ∃ e, p.realizes A f [] e

lemma downwards {A B : Presentation} {f : ℕ → ℕ} (ab : SKLe A B)
    (ok : Enough B f) : Enough A f := by
  obtain ⟨_,_,_,reduce⟩ := ab
  intro p valid truep
  obtain ⟨q,v,_,t,back⟩ := reduce p valid truep
  obtain ⟨e,he⟩ := ok q v t
  obtain ⟨d,_,hd⟩ := back f e he
  exact ⟨d,hd⟩

lemma own (i : ℕ) : Enough (graph i) (mate i) := by
  intro p _ hp
  obtain ⟨_,r,_,_,_,ok⟩ := realizer i p 0
  exact ⟨r [],ok [] rfl hp⟩

lemma identifies {i j : ℕ} (h : Enough (graph i) (mate j)) : i = j := by
  obtain ⟨e,he⟩ := h ask (ask_valid i) (ask_true i)
  by_contra ne
  exact no_prediction i j e ne (prediction he)

lemma antichain (i j : ℕ) (h : SKLe (graph i) (graph j)) : i = j :=
  identifies (downwards h (own j))

lemma escapes (l : List Presentation) :
    ∃ N, ∀ i ≥ N, ∀ B ∈ l, ¬ (SKLe (graph i) B ∧ SKLe B (graph i)) := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons A l ih =>
    obtain ⟨N,hn⟩ := ih
    by_cases h : ∃ j, SKLe (graph j) A ∧ SKLe A (graph j)
    · obtain ⟨j,_,aj⟩ := h
      refine ⟨max N (j+1),?_⟩
      rintro i hi B hb ⟨ib,bi⟩
      rcases List.mem_cons.mp hb with rfl|g
      · have eq := identifies (downwards ib (downwards aj (own j)))
        exact Nat.not_lt_of_ge eq.le ((le_max_right _ _).trans hi)
      · exact hn _ ((le_max_left _ _).trans hi) _ g ⟨ib,bi⟩
    · refine ⟨N,?_⟩
      intro i hi B hb eq
      rcases List.mem_cons.mp hb with rfl|g
      · exact h ⟨i,eq⟩
      · exact hn _ hi _ g eq

end OMA.S_mo_456572

open OMA.S_mo_456572

theorem OMA.solution : type_of% @OMA.S_mo_456572.main := by
  refine ⟨⟨graph 0,graph 1,fun h => Nat.zero_ne_one (antichain _ _ h),
    fun h => Nat.zero_ne_one (antichain _ _ h).symm⟩,?_⟩
  intro l
  obtain ⟨n,hn⟩ := escapes l
  exact ⟨graph n,hn n le_rfl⟩
