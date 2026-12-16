import OMAStatements.S_mo_451783

/-!
# Realizability and effective isomorphism

First prove well-foundedness and the certificate criterion. An effective
isomorphism gives a uniform recurrent realizer for every thin mask.

For the converse, allow arbitrary masks as intermediate objects. Freeze
finitely many rows, then suppose successful certificates for one index
exist under every finite prescription elsewhere. Starting with a fresh
row, an effective search extends a finite prescription one move at a time.
Each move locks in two program outputs and hence the next pair of moves in
the partial isomorphism. Density gives termination and correctness for
every finite portion. This yields an effective isomorphism, even though
the infinite sequence of prescriptions need not admit a thin extension.

Finally freeze more rows to block each unwanted index in turn, preserving
every previous restriction. The limit mask is thin.
-/

namespace OMA.S_mo_451783

def Closed (A B : Diagram) (W : Mask) (R : State → Prop) : Prop :=
  ∀ u, R u → Clause A B W R u

def HasTree (A B : Diagram) (W : Mask) (e : ℕ) : Prop :=
  ∃ R : State → Prop, Closed A B W R ∧ R (start e)

variable {A B : Diagram} {W : Mask} {e : ℕ} {R S : State → Prop}

lemma child_big (p k : ℕ) : p < child p k := by
  unfold child
  apply lt_of_lt_of_le _ (Nat.right_le_pair _ _)
  omega

lemma accessible (h : Thin W) (u : State) (nonzero : u.2.2.1 ≠ 0) :
    Acc (Below W) u := by
  let r := u.2.2.1.unpair.1
  obtain ⟨N,hn⟩ := h r
  have go (m : ℕ) (v : State) (row : v.2.2.1.unpair.1 = r)
      (nz : v.2.2.1 ≠ 0) (size : N ≤ m + v.2.2.1) : Acc (Below W) v := by
    induction m generalizing v with
    | zero =>
      constructor
      rintro w ⟨k,_,_,_,active,_⟩
      have gt : N ≤ v.2.2.1 + k + 1 := by omega
      unfold branch child at active
      rw [if_neg nz,row] at active
      exact (active (hn _ gt)).elim
    | succ m ih =>
      constructor
      rintro w ⟨k,y,z,c,_,rfl⟩
      apply ih
      · change (child v.2.2.1 k).unpair.1 = _
        rw [child,if_neg nz,Nat.unpair_pair]
        exact row
      · exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (child_big _ _))
      · change N ≤ m + child v.2.2.1 k
        have gt := child_big v.2.2.1 k
        omega
  exact go N u rfl nonzero (Nat.le_add_right _ _)

lemma no_infinite_path (h : Thin W) : WellFounded (Below W) := by
  constructor
  intro u
  constructor
  rintro v ⟨k,y,z,c,_,rfl⟩
  apply accessible h
  exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (child_big _ _))

lemma lift_clause {u : State} (b : Clause A B W R u)
    (h : ∀ v, Below W v u → R v → S v) : Clause A B W S u := by
  refine ⟨b.1,?_⟩
  intro j
  obtain ⟨d,hd,use⟩ := b.2 j
  refine ⟨d,hd,?_⟩
  intro k eq active z
  obtain ⟨c,hc,sub⟩ := use k eq active z
  exact ⟨c,hc,h _ ⟨k,d.unpair.2,z,c,active,rfl⟩ sub⟩

lemma at_intro {u : State} (a : Clause A B W (AtNode A B W) u) :
    AtNode A B W u := by
  intro R h
  exact h u (lift_clause a (fun _ _ p => p R h))

lemma at_elim : Closed A B W (AtNode A B W) := by
  intro u h
  apply h (Clause A B W (AtNode A B W))
  intro v a
  exact lift_clause a (fun _ _ p => at_intro p)

/-- For a well-founded formula one may equivalently exhibit the set of
reachable successful calls. This equivalence justifies the certificates
used for both directions of the argument. -/
lemma certificate (h : Thin W) : Realizes A B W e ↔ HasTree A B W e := by
  constructor
  · exact fun a => ⟨_,at_elim,a⟩
  · rintro ⟨P,closed,startP⟩
    have all (u : State) : P u → AtNode A B W u := by
      apply (no_infinite_path h).induction u
      intro v ih a
      exact at_intro (lift_clause (closed v a) ih)
    exact all _ startP

end OMA.S_mo_451783

namespace OMA.S_mo_451783

open Nat.Partrec (Code)
open Encodable (encode)
open Primrec (fst snd const)

lemma existsCode {f : ℕ → ℕ} (h : Computable f) :
    ∃ c : Code, ∀ x, c.eval x = Part.some (f x) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  exact ⟨c,fun x => congrFun hc x⟩

lemma decodeCode (c : Code) : Code.ofNatCode (encode c) = c :=
  Denumerable.ofNat_encode c

/-- The same index works at every active node. Its output supplies f(n)
and a program on z returning the disjunction pair (index,g(z)). -/
lemma recurrent {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    ∃ e d : ℕ, (∀ x, (Code.ofNatCode e).eval x = Part.some (Nat.pair d (f x.unpair.1))) ∧
      ∀ z, (Code.ofNatCode d).eval z = Part.some (Nat.pair e (g z)) := by
  have aux : Computable (fun x : ℕ => Nat.pair x.unpair.1 (g x.unpair.2)) :=
    Primrec₂.natPair.to_comp.comp (fst.comp Primrec.unpair).to_comp
      (hg.comp (snd.comp Primrec.unpair).to_comp)
  obtain ⟨a,ha⟩ := existsCode aux
  let program := fun c : Code => encode (a.curry (encode c))
  have pr : Primrec program :=
    Primrec.encode.comp (Code.primrec₂_curry.comp (const a) Primrec.encode)
  have fn : Computable₂ (fun (c : Code) (x : ℕ) => Nat.pair (program c) (f x.unpair.1)) :=
    Primrec₂.natPair.to_comp.comp (pr.comp fst).to_comp
      (hf.comp (fst.comp (Primrec.unpair.comp snd)).to_comp)
  obtain ⟨c,hc⟩ := Code.fixed_point₂ (f := fun c x =>
    Part.some (Nat.pair (program c) (f x.unpair.1))) (Computable.partrec fn)
  refine ⟨encode c,program c,?_,?_⟩
  · intro x
    rw [decodeCode]
    exact congrFun hc x
  · intro z
    simp only [program,decodeCode,Code.eval_curry,ha,Nat.unpair_pair]

lemma answer {f : ℕ → ℕ} {u : State} {d : ℕ} (h : ∀ a, (Code.ofNatCode u.1).eval a =
    Part.some (Nat.pair d (f a.unpair.1))) (W : Mask) (j : ℕ) :
    Nat.pair d (f u.2.1) ∈ response W u j := by
  have ev (l : ℕ) : (Code.ofNatCode u.1).eval (input u j (seg W l)) =
      Part.some (Nat.pair d (f u.2.1)) := by simp only [h,input,Nat.unpair_pair]
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp (Part.eq_some_iff.mp (ev 0))
  have htrial : trial W u j (Nat.pair 0 k) = some (Nat.pair d (f u.2.1)) := by
    simp only [trial,Nat.unpair_pair]; exact hk
  have dom : (response W u j).Dom := Nat.rfindOpt_dom.mpr ⟨_,_,htrial⟩
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨s,hs⟩ := Nat.rfindOpt_spec hb
  have eq := Part.mem_unique (Code.evaln_sound hs) (Part.eq_some_iff.mp (ev s.unpair.1))
  exact eq ▸ hb

lemma realize_iso {A B : Diagram} (h : Iso A B) (W : Mask) : ∃ e, HasTree A B W e := by
  obtain ⟨f,g,hf,hg,left,right,same⟩ := h
  obtain ⟨e,d,act,back⟩ := recurrent hf hg
  let R := fun u : State => u.1 = e ∧ ∀ t ∈ u.2.2.2, f t.1 = t.2
  refine ⟨e,R,?_,rfl,by simp [start]⟩
  rintro u ⟨eq,ok⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx y hy
    rw [← ok x hx,← ok y hy,left.injective.eq_iff]
  · intro w sub
    rw [same,List.map_map]
    exact congrArg B (List.map_congr_left (fun t ht => ok t (sub t ht)))
  · intro j
    have h := answer (u := u) (d := d) (f := f) (by rwa [eq]) W j
    refine ⟨_,h,?_⟩
    intro k _ _ z
    rw [Nat.unpair_pair]
    refine ⟨_,Part.eq_some_iff.mp (back z),?_⟩
    simp only [R,advance,Nat.unpair_pair]
    refine ⟨trivial,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact right z
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    · exact ok x hx

end OMA.S_mo_451783

namespace OMA.S_mo_451783

/-! A condition freezes all rows below its first component, using a
finite vector extended by zeros. On the other rows we can prescribe
any additional finite vector. -/

abbrev Condition := ℕ × List ℕ

def patch (c : Condition) (a : List ℕ) (z : ℕ) :=
  if z.unpair.1 < c.1 then c.2.getD z 0 else a.getD z 0

def Fits (c : Condition) (a : List ℕ) (W : Mask) : Prop :=
  ∀ z, z.unpair.1 < c.1 ∨ z < a.length → W z = patch c a z

def Frozen (c : Condition) (W : Mask) : Prop :=
  ∀ z, z.unpair.1 < c.1 → W z = c.2.getD z 0

variable {z n : ℕ} {a b : List ℕ} {c : Condition} {W : Mask} {u : State}

lemma get_seg (h : z < n) : (seg W n).getD z 0 = W z := by
  rw [seg,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]
  rfl

lemma get_end (h : a.length ≤ z) : a.getD z 0 = 0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]; rfl

lemma fits_smaller (h : Fits c (a++b) W) : Fits c a W := by
  intro z e
  rw [h z (e.imp_right (fun lt => by simp; omega))]
  unfold patch
  split
  · rfl
  · have hz : z < a.length := e.resolve_left (by assumption)
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hz]

lemma extend_fit (h : Fits c a W) (N : ℕ) :
    ∃ b, N ≤ (a++b).length ∧ Fits c (a++b) W := by
  let b := (List.range N).map (fun n => W (a.length + n))
  refine ⟨b,by simp [b],?_⟩
  intro z e
  by_cases r : z.unpair.1 < c.1
  · rw [h z (Or.inl r)]
    simp only [patch,if_pos r]
  rcases lt_or_ge z a.length with lt|ge
  · rw [h z (Or.inr lt)]
    simp only [patch,if_neg r,List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
  · have l := e.resolve_left r
    simp [b] at l
    have il : z - a.length < N := by omega
    simp only [patch,if_neg r,List.getD_eq_getElem?_getD,List.getElem?_append_right ge,
      b,List.getElem?_map,List.getElem?_range il,Option.map_some,Option.getD_some,
      Nat.add_sub_of_le ge]

def Fresh (c : Condition) (u : State) := u.2.2.1 = 0 ∨ c.1 ≤ u.2.2.1.unpair.1

def pick (c : Condition) (a : List ℕ) := c.1 + a.length

def position (c : Condition) (u : State) (a : List ℕ) := branch u (pick c a)

def forceOn (c : Condition) (u : State) (a : List ℕ) :=
  (a ++ (List.range (position c u a - a.length)).map (fun _ => 0)) ++ [1]

lemma room (c : Condition) (u : State) (a : List ℕ) : a.length < position c u a := by
  unfold position branch child
  apply lt_of_lt_of_le _ (Nat.right_le_pair _ _)
  unfold pick
  omega

lemma new_row (h : Fresh c u) (a : List ℕ) :
    c.1 ≤ (position c u a).unpair.1 := by
  unfold position branch child
  rw [Nat.unpair_pair]
  dsimp only
  split
  · unfold pick; omega
  · exact h.resolve_left (by assumption)

lemma force_old (h : Fits c (forceOn c u a) W) : Fits c a W :=
  fits_smaller (fits_smaller h)

lemma forced_on (f : Fresh c u) (h : Fits c (forceOn c u a) W) :
    W (position c u a) ≠ 0 := by
  have big := room c u a
  have len : (a ++ (List.range (position c u a - a.length)).map (fun _ => 0)).length =
      position c u a := by simp; omega
  have inrange : position c u a < (forceOn c u a).length := by
    rw [forceOn,List.length_append,len]
    exact Nat.lt_succ_self _
  rw [h _ (Or.inr inrange),patch,if_neg (not_lt_of_ge (new_row f a)),forceOn,
    List.getD_eq_getElem?_getD,List.getElem?_append_right len.le,len,Nat.sub_self]
  exact Nat.one_ne_zero

end OMA.S_mo_451783

namespace OMA.S_mo_451783

open Nat.Partrec (Code)

def scan (u : ℕ → Option ℕ) : ℕ → Option ℕ :=
  Nat.rec none (fun k r => r <|> u k)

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

def runTo (c : Condition) (a : List ℕ) (u : State) (j : ℕ) :=
  scan (trial (patch c a) u j) a.length

lemma runTo_correct {c : Condition} {a : List ℕ} {W : Mask} {u : State} {j : ℕ}
    (h : Fits c a W) : runTo c a u j = scan (trial W u j) a.length := by
  have go (s : ℕ) (hs : s ≤ a.length) :
      scan (trial (patch c a) u j) s = scan (trial W u j) s := by
    induction s with
    | zero => rfl
    | succ k ih =>
      have same : seg (patch c a) k.unpair.1 = seg W k.unpair.1 := by
        apply List.map_congr_left
        intro i hi
        exact (h i (Or.inr ((List.mem_range.mp hi).trans_le
          ((Nat.unpair_left_le _).trans (Nat.le_of_succ_le hs))))).symm
      change (scan _ k <|> trial (patch c a) u j k) = (scan _ k <|> trial W u j k)
      rw [ih (Nat.le_of_succ_le hs)]
      simp only [trial,same]
  exact go _ le_rfl

lemma runTo_unique {c : Condition} {a : List ℕ} {W : Mask} {u : State} {j d v : ℕ}
    (h : Fits c a W) (y : d ∈ response W u j) (run : runTo c a u j = some v) : d = v := by
  rw [runTo_correct h] at run
  obtain ⟨t,ht⟩ := scan_complete y
  exact Option.some.inj ((scan_more ht (le_max_left t a.length)).symm.trans
    (scan_more run (le_max_right t a.length)))

abbrev Config := State × List ℕ

def askIndex (c : Condition) (x : Config) := Nat.pair 0 (pick c x.2)

def enlarged (c : Condition) (x : Config) (b : List ℕ) :=
  forceOn c x.1 x.2 ++ b

def secondRun (n d z : ℕ) :=
  Code.evaln n (Code.ofNatCode d.unpair.1) z

def attempt (c : Condition) (x : Config) (b : List ℕ) : Option Config :=
  let a := enlarged c x b
  (runTo c a x.1 (askIndex c x)).bind fun d =>
    (secondRun a.length d x.1.2.1).map fun v =>
      (advance x.1 (pick c x.2) d.unpair.2 x.1.2.1 v,a)

noncomputable def step (c : Condition) (x : Config) : Part Config :=
  Nat.rfindOpt fun n => attempt c x (Denumerable.ofNat (List ℕ) n)

lemma step_spec {c : Condition} {x y : Config} (h : y ∈ step c x) :
    ∃ b, attempt c x b = some y := by
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec h
  exact ⟨_,hn⟩

lemma can_step {c : Condition} {x : Config} {W : Mask} {d v : ℕ}
    (h : Fits c (forceOn c x.1 x.2) W)
    (ans : d ∈ response W x.1 (askIndex c x))
    (out : v ∈ (Code.ofNatCode d.unpair.1).eval x.1.2.1) :
    (step c x).Dom := by
  obtain ⟨s,hs⟩ := scan_complete ans
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp out
  obtain ⟨b,large,hb⟩ := extend_fit h (max s t)
  have run : runTo c (enlarged c x b) x.1 (askIndex c x) = some d :=
    (runTo_correct hb).trans (scan_more hs ((le_max_left _ _).trans large))
  have next : secondRun (enlarged c x b).length d x.1.2.1 = some v :=
    Code.evaln_mono ((le_max_right _ _).trans large) ht
  apply Nat.rfindOpt_dom.mpr
  refine ⟨Encodable.encode b,(advance x.1 (pick c x.2) d.unpair.2 x.1.2.1 v,enlarged c x b),?_⟩
  simp only [Denumerable.ofNat_encode,attempt,run,Option.bind_some,next,Option.map_some]
  rfl

end OMA.S_mo_451783

namespace OMA.S_mo_451783

open Nat.Partrec (Code)
open Primrec (fst snd const unpair)
open Primrec₂ (natPair)

variable {X : Type} [Primcodable X]

lemma pr_child : Primrec₂ child :=
  natPair.comp (Primrec.ite (Primrec.eq.comp fst (const 0)) (Primrec.succ.comp snd)
    (fst.comp (unpair.comp fst))) (Primrec.succ.comp (Primrec.nat_add.comp fst snd))

lemma pr_pick (c : Condition) : Primrec (pick c) :=
  Primrec.nat_add.comp (const _) Primrec.list_length

lemma pr_pos (c : Condition) : Primrec₂ (position c) :=
  pr_child.comp (fst.comp (snd.comp (snd.comp fst))) ((pr_pick c).comp snd)

lemma pr_on (c : Condition) : Primrec₂ (forceOn c) := by
  have p : Primrec fun x : Config => position c x.1 x.2 := pr_pos c
  have sz := Primrec.nat_sub.comp p (Primrec.list_length.comp snd)
  have zeroes : Primrec₂ (fun (_ : Config) (_ : ℕ) => (0:ℕ)) := const 0
  exact Primrec.list_concat.comp (Primrec.list_append.comp snd
    (Primrec.list_map (Primrec.list_range.comp sz) zeroes)) (const 1)

lemma pr_patch (c : Condition) : Primrec₂ (patch c) :=
  Primrec.ite (Primrec.nat_lt.comp (fst.comp (unpair.comp snd)) (const c.1))
    ((Primrec.list_getD 0).comp (const c.2) snd)
    ((Primrec.list_getD 0).comp fst snd)

lemma pr_trial (c : Condition) {a : X → List ℕ} {u : X → State} {j s : X → ℕ}
    (pa : Primrec a) (pu : Primrec u) (pj : Primrec j) (ps : Primrec s) :
    Primrec fun w => trial (patch c (a w)) (u w) (j w) (s w) := by
  have cv : Primrec Code.ofNatCode := Primrec.ofNat Code
  have inputVec : Primrec₂ (fun (w : X) z => patch c (a w) z) :=
    (pr_patch c).comp (pa.comp fst) snd
  have points := Primrec.list_map (Primrec.list_range.comp (fst.comp (unpair.comp ps))) inputVec
  have header := Primrec.encode.comp (((snd.comp (snd.comp pu))).pair pj)
  have arg := natPair.comp (fst.comp (snd.comp pu))
    (natPair.comp header (Primrec.encode.comp points))
  exact Code.primrec_evaln.comp (((snd.comp (unpair.comp ps)).pair
    (cv.comp (fst.comp pu))).pair arg)

lemma pr_run (c : Condition) {a : X → List ℕ} {u : X → State} {j : X → ℕ}
    (pa : Primrec a) (pu : Primrec u) (pj : Primrec j) :
    Primrec fun w => runTo c (a w) (u w) (j w) := by
  have h : Primrec₂ fun (w : X) (v : ℕ × Option ℕ) =>
      v.2 <|> trial (patch c (a w)) (u w) (j w) v.1 :=
    Primrec.option_orElse.comp (snd.comp snd)
      (pr_trial c (pa.comp fst) (pu.comp fst) (pj.comp fst) (fst.comp snd))
  exact Primrec.nat_rec' (Primrec.list_length.comp pa) (const none) h

lemma pr_advance {u : X → State} {k y z v : X → ℕ} (pu : Primrec u) (pk : Primrec k)
    (py : Primrec y) (pz : Primrec z) (pv : Primrec v) :
    Primrec fun w => advance (u w) (k w) (y w) (z w) (v w) := by
  have n := fst.comp (snd.comp pu)
  have old := snd.comp (snd.comp pu)
  have h := pr_child.comp (fst.comp old) pk
  have m := unpair.comp pv
  have l := Primrec.list_cons.comp ((snd.comp m).pair pz)
    (Primrec.list_cons.comp (n.pair py) (snd.comp old))
  exact (fst.comp m).pair ((Primrec.succ.comp n).pair (h.pair l))

lemma pr_second {x y z : X → ℕ} (px : Primrec x) (py : Primrec y) (pz : Primrec z) :
    Primrec fun w => secondRun (x w) (y w) (z w) :=
  have code : Primrec Code.ofNatCode := Primrec.ofNat Code
  Code.primrec_evaln.comp ((px.pair (code.comp (fst.comp (unpair.comp py)))).pair pz)

lemma pr_attempt (c : Condition) : Primrec₂ (attempt c) := by
  have x : Primrec fun t : Config × List ℕ => t.1 := fst
  have u := fst.comp x
  have q := (pr_pick c).comp (snd.comp x)
  have n := fst.comp (snd.comp u)
  have a : Primrec fun t : Config × List ℕ => enlarged c t.1 t.2 :=
    Primrec.list_append.comp ((pr_on c).comp u (snd.comp x)) snd
  have j := natPair.comp (const 0) q
  have h := pr_run c a u j
  have body : Primrec₂ fun (t : Config × List ℕ) (d : ℕ) =>
      (secondRun (enlarged c t.1 t.2).length d t.1.1.2.1).map (fun v =>
        (advance t.1.1 (pick c t.1.2) d.unpair.2 t.1.1.2.1 v,enlarged c t.1 t.2)) := by
    have k := pr_second (Primrec.list_length.comp (a.comp fst)) snd (n.comp fst)
    have push : Primrec₂ fun (w : (Config × List ℕ) × ℕ) (v : ℕ) =>
        (advance w.1.1.1 (pick c w.1.1.2) w.2.unpair.2 w.1.1.1.2.1 v,
          enlarged c w.1.1 w.1.2) :=
      (pr_advance (u.comp (fst.comp fst)) (q.comp (fst.comp fst))
        (snd.comp (unpair.comp (snd.comp fst))) (n.comp (fst.comp fst)) snd).pair
        (a.comp (fst.comp fst))
    exact Primrec.option_map k push
  exact Primrec.option_bind h body

lemma recursive_step (c : Condition) : Partrec (step c) := by
  have p : Primrec₂ fun x n => attempt c x (Denumerable.ofNat (List ℕ) n) :=
    (pr_attempt c).comp fst ((Primrec.ofNat _).comp snd)
  exact Partrec.rfindOpt p.to_comp

end OMA.S_mo_451783

namespace OMA.S_mo_451783

open Nat.Partrec (Code)

/-- Density for a fixed putative realizer. The hypothesis ranges over
all finite prescriptions on the unfrozen rows. -/
def Dense (A B : Diagram) (e : ℕ) (c : Condition) : Prop :=
  ∀ a, ∃ W, Fits c a W ∧ HasTree A B W e

def Reached (A B : Diagram) (e : ℕ) (c : Condition) (x : Config) : Prop :=
  Fresh c x.1 ∧ ∀ W, Fits c x.2 W → ∀ R, Closed A B W R → R (start e) → R x.1

def Extends (x y : Config) : Prop :=
  ∃ v w, y.1.2.1 = x.1.2.1 + 1 ∧
    y.1.2.2.2 = (v,x.1.2.1) :: (x.1.2.1,w) :: x.1.2.2.2

variable {A B : Diagram} {e : ℕ} {c : Condition} {x y : Config}

lemma matched (h : Dense A B e c) (r : Reached A B e c x) :
    Match A B x.1.2.2.2 := by
  obtain ⟨W,fit,R,closed,first⟩ := h x.2
  exact (closed _ (r.2 W fit R closed first)).1

lemma possible (h : Dense A B e c) (r : Reached A B e c x) : (step c x).Dom := by
  obtain ⟨W,fit,R,closed,first⟩ := h (forceOn c x.1 x.2)
  have here := r.2 W (force_old fit) R closed first
  obtain ⟨d,hd,next⟩ := (closed _ here).2 (askIndex c x)
  obtain ⟨v,hv,_⟩ := next (pick c x.2) rfl (forced_on r.1 fit) x.1.2.1
  exact can_step fit hd hv

lemma progress (r : Reached A B e c x) (h : y ∈ step c x) :
    Reached A B e c y ∧ Extends x y := by
  obtain ⟨b,hb⟩ := step_spec h
  obtain ⟨d,hd,out⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp out
  refine ⟨⟨Or.inr (new_row r.1 x.2),?_⟩,v.unpair.2,d.unpair.2,rfl,rfl⟩
  intro W fit R closed first
  have small : Fits c (forceOn c x.1 x.2) W := fits_smaller fit
  have here := r.2 W (force_old small) R closed first
  obtain ⟨d',hd',next⟩ := (closed _ here).2 (askIndex c x)
  have eq : d' = d := runTo_unique fit hd' hd
  subst d'
  obtain ⟨v',hv',hr⟩ := next (pick c x.2) rfl (forced_on r.1 small) x.1.2.1
  have same : v' = v := Part.mem_unique hv' (Code.evaln_sound hv)
  subst v'
  exact hr

noncomputable def walk (e : ℕ) (c : Condition) : ℕ → Part Config :=
  Nat.rec (Part.some (start e,[])) fun _ h => h.bind (step c)

lemma pr_walk (e : ℕ) (c : Condition) : Partrec (walk e c) := by
  have next : Partrec₂ (fun (_ : ℕ) (p : ℕ × Config) => step c p.2) :=
    (recursive_step c).comp (Primrec.snd.comp Primrec.snd).to_comp
  exact Partrec.nat_rec Primrec.id.to_comp (Primrec.const (start e,([] : List ℕ))).to_comp.partrec next

lemma reaches (h : Dense A B e c) (n : ℕ) :
    ∃ z ∈ walk e c n, Reached A B e c z ∧ z.1.2.1 = n := by
  induction n with
  | zero => exact ⟨(start e,[]),Part.mem_some _,⟨Or.inl rfl,fun _ _ _ _ r => r⟩,rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,r,eq⟩ := ih
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (possible h r)
    obtain ⟨s,_,_,round,_⟩ := progress r hy
    exact ⟨y,Part.mem_bind_iff.mpr ⟨z,hz,hy⟩,s,round.trans (congrArg Nat.succ eq)⟩

/-- An effective run is extracted solely by finite searches. Its oracle
answers at successive stages need only be compatible on the exposed bits. -/
lemma extract (h : Dense A B e c) :
    ∃ L : ℕ → Tuple, Computable L ∧ (∀ n, Match A B (L n)) ∧
      ∀ n, ∃ v w, L (n+1) = (v,n) :: (n,w) :: L n := by
  choose z mem r eq using reaches h
  have p : Computable z := (pr_walk e c).of_eq_tot mem
  refine ⟨fun n => (z n).1.2.2.2, (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to_comp.comp p,
    fun n => matched h (r n),?_⟩
  intro n
  have hs : z (n+1) ∈ (walk e c n).bind (step c) := mem (n+1)
  obtain ⟨y,hy,hz⟩ := Part.mem_bind_iff.mp hs
  have same := Part.mem_unique hy (mem n)
  subst y
  obtain ⟨v,w,_,grow⟩ := (progress (r n) hz).2
  exact ⟨v,w,by simpa only [eq n] using grow⟩

end OMA.S_mo_451783

namespace OMA.S_mo_451783

open Primrec (fst snd const)

variable {A B : Diagram}

lemma chain_iso (L : ℕ → Tuple) (p : Computable L) (matchesAt : ∀ n, Match A B (L n))
    (add : ∀ n, ∃ v w, L (n+1) = (v,n) :: (n,w) :: L n) : Iso A B := by
  let f := fun n => ((L (n+1)).getD 1 (0,0)).2
  let g := fun n => ((L (n+1)).getD 0 (0,0)).1
  have next : Computable fun n => L (n+1) := p.comp Primrec.succ.to_comp
  have pc : Computable f := snd.to_comp.comp
    ((Primrec.list_getD (0,0)).to_comp.comp next (const 1).to_comp)
  have qc : Computable g := fst.to_comp.comp
    ((Primrec.list_getD (0,0)).to_comp.comp next (const 0).to_comp)
  have member (n : ℕ) : (n,f n) ∈ L (n+1) ∧ (g n,n) ∈ L (n+1) := by
    obtain ⟨v,w,eq⟩ := add n
    simp [f,g,eq]
  have more (n k : ℕ) (le : n ≤ k) (x : ℕ × ℕ) (h : x ∈ L n) : x ∈ L k := by
    induction le with
    | refl => exact h
    | @step r _ ih =>
      obtain ⟨v,w,eq⟩ := add r
      rw [eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)
  have together (n m : ℕ) : n = g m ↔ f n = m :=
    (matchesAt (max (n+1) (m+1))).1 _
      (more _ _ (le_max_left _ _) _ (member n).1) _
      (more _ _ (le_max_right _ _) _ (member m).2)
  refine ⟨f,g,pc,qc,fun n => ((together n (f n)).mpr rfl).symm,
    fun m => (together (g m) m).mp rfl,?_⟩
  intro v
  have bound : ∃ n, ∀ i ∈ v, (i,f i) ∈ L n := by
    induction v with
    | nil => exact ⟨0,by simp⟩
    | cons x v ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (x+1) n,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · exact more _ _ (le_max_left _ _) _ (member i).1
      · exact more _ _ (le_max_right _ _) _ (hn i mem)
  obtain ⟨n,hn⟩ := bound
  have h : ∀ y ∈ v.map (fun i => (i,f i)), y ∈ L n := by
    intro y mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact hn i hi
  simpa [Function.comp_def] using (matchesAt n).2 _ h

theorem dense_iso {e : ℕ} {c : Condition} (h : Dense A B e c) : Iso A B := by
  obtain ⟨L,p,v,ext⟩ := extract h
  exact chain_iso L p v ext

end OMA.S_mo_451783

namespace OMA.S_mo_451783

open Nat.Partrec (Code)
open Encodable (encode)

/-- There are only countably many computable presentations to handle. -/
lemma list_diagrams : ∃ D : ℕ → Diagram, ∀ B : Diagram, Computable₂ B → ∃ j, D j = B := by
  classical
  let D := fun (j : ℕ) (v : List ℕ) (k : ℕ) =>
    decide (encode true ∈ (Code.ofNatCode j).eval (encode (v,k)))
  refine ⟨D,?_⟩
  intro B hb
  let val := Function.uncurry B
  have p : Computable val := hb
  have ev := Computable.encode.comp (p.comp (Primrec.ofNat (List ℕ × ℕ)).to_comp)
  obtain ⟨c,hc⟩ := existsCode ev
  refine ⟨encode c,?_⟩
  funext v k
  simp only [D,decodeCode,hc,Denumerable.ofNat_encode,val,Function.uncurry_apply_pair,
    Part.mem_some_iff,Encodable.encode_injective.eq_iff]
  cases B v k <;> decide

def freeze (c : Condition) (a : List ℕ) : Condition :=
  (max c.1 a.length + 1,seg (patch c a) (max c.2.length a.length))

lemma freeze_get (c : Condition) (a : List ℕ) (z : ℕ) :
    (freeze c a).2.getD z 0 = patch c a z := by
  rcases lt_or_ge z (max c.2.length a.length) with lt|ge
  · exact get_seg lt
  · have h : (freeze c a).2.length ≤ z := by simpa [freeze,seg] using ge
    rw [get_end h]
    unfold patch
    split
    · exact (get_end ((le_max_left _ _).trans ge)).symm
    · exact (get_end ((le_max_right _ _).trans ge)).symm

lemma freeze_fit {c : Condition} {a : List ℕ} {W : Mask}
    (h : Frozen (freeze c a) W) : Fits c a W := by
  intro z hz
  apply Eq.trans _ (freeze_get c a z)
  apply h
  change z.unpair.1 < max c.1 a.length + 1
  rcases hz with lt|lt
  · exact (lt.trans_le (le_max_left _ _)).trans (Nat.lt_succ_self _)
  · exact ((Nat.unpair_left_le z).trans lt.le).trans_lt (Nat.lt_succ_of_le (le_max_right _ _))

lemma freeze_preserves {c : Condition} {a : List ℕ} {W : Mask}
    (h : Frozen (freeze c a) W) : Frozen c W := by
  intro z hz
  rw [freeze_fit h z (Or.inl hz),patch,if_pos hz]

lemma fuse (g : ℕ → Condition → List ℕ) :
    ∃ W : Mask, Thin W ∧ ∀ n, ∃ c, Frozen (freeze c (g n c)) W := by
  let seq : ℕ → Condition := Nat.rec (0,[]) fun n c => freeze c (g n c)
  have stepEq (n : ℕ) : seq (n+1) = freeze (seq n) (g n (seq n)) := rfl
  have increase (n : ℕ) : (seq n).1 < (seq (n+1)).1 :=
    Nat.lt_succ_of_le (le_max_left _ _)
  have bound (n : ℕ) : n ≤ (seq n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (increase n))
  have stable {n m : ℕ} (le : n ≤ m) {W : Mask} (h : Frozen (seq m) W) :
      Frozen (seq n) W := by
    induction le with
    | refl => exact h
    | @step k _ ih => exact ih (freeze_preserves (show Frozen (freeze (seq k) (g k (seq k))) W from h))
  let W := fun z : ℕ => (seq (z.unpair.1+1)).2.getD z 0
  have fr (n : ℕ) : Frozen (seq n) W := by
    intro z hz
    let m := z.unpair.1 + 1
    let U := fun k => (seq (max n m)).2.getD k 0
    have h : Frozen (seq (max n m)) U := fun _ _ => rfl
    have h1 := stable (le_max_left n m) h z hz
    have h2 := stable (le_max_right n m) h z (bound m)
    exact h2.symm.trans h1
  refine ⟨W,?_,fun n => ⟨seq n,fr (n+1)⟩⟩
  intro r
  refine ⟨(seq (r+1)).2.length,?_⟩
  intro k hk
  have lt : (Nat.pair r k).unpair.1 < (seq (r+1)).1 := by
    rw [Nat.unpair_pair]
    exact bound (r+1)
  exact (fr (r+1) _ lt).trans (get_end (hk.trans (Nat.right_le_pair _ _)))

lemma block_one (A B : Diagram) (e : ℕ) (c : Condition) :
    ∃ a, ∀ W, Frozen (freeze c a) W → HasTree A B W e → Iso A B := by
  classical
  by_cases h : Dense A B e c
  · exact ⟨[],fun _ _ _ => dense_iso h⟩
  · unfold Dense at h
    obtain ⟨a,ha⟩ := not_forall.mp h
    exact ⟨a,fun W f r => (ha ⟨W,freeze_fit f,r⟩).elim⟩

end OMA.S_mo_451783

open OMA.S_mo_451783

theorem OMA.solution : type_of% @OMA.S_mo_451783.main := by
  intro A _
  obtain ⟨D,onto⟩ := list_diagrams
  choose g hg using fun (n : ℕ) c => block_one A (D n.unpair.1) n.unpair.2 c
  obtain ⟨W,thin,all⟩ := fuse g
  refine ⟨W,thin,no_infinite_path thin,?_⟩
  intro B hb
  simp only [certificate thin]
  refine ⟨?_,fun h => realize_iso h W⟩
  rintro ⟨e,he⟩
  obtain ⟨j,rfl⟩ := onto B hb
  obtain ⟨c,hc⟩ := all (Nat.pair j e)
  have force := hg _ c W hc
  rw [Nat.unpair_pair] at force
  exact force he
