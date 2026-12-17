import OMAStatements.S_mo_264131
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

namespace OMA.S_mo_264131

open Nat.Partrec (Code)

variable {s t g h c x j : ℕ}

theorem base_step (n : ℕ) : base (n+1) = base n + slots n * width n := by
  rw [base]
  rfl

theorem base_mono : Monotone base := by
  intro i k ik
  induction ik with
  | refl => exact le_rfl
  | step m ih => rw [base_step];exact ih.trans (Nat.le_add_right _ _)

def patch (g c : ℕ) :=
  (List.range (width g)).map fun j => base g + c * width g + j

theorem cells_eq (s) : cells s = patch (group s) (slot s) := rfl

theorem in_cells : x ∈ cells s ↔ ∃ j < width (group s), pos s j = x := by
  simp [cells]

theorem patch_index (a b) (ha : x ∈ patch g a) (hb : x ∈ patch g b) : a = b := by
  simp only [patch,List.mem_map,List.mem_range] at ha hb
  obtain ⟨i,hi,e⟩ := ha
  obtain ⟨j,hj,f⟩ := hb
  rcases lt_trichotomy a b with ab|ab|ab
  · have t := Nat.mul_le_mul_right (width g) (show a+1 ≤ b from ab)
    rw [Nat.add_mul,one_mul] at t
    omega
  · exact ab
  · have t := Nat.mul_le_mul_right (width g) (show b+1 ≤ a from ab)
    rw [Nat.add_mul,one_mul] at t
    omega

theorem low_cell (hx : x ∈ cells s) : base (group s) ≤ x := by
  obtain ⟨j,_,rfl⟩ := in_cells.mp hx
  unfold pos
  omega

theorem high_cell (hs : slot s < slots (group s)) (hx : x ∈ cells s)
    (hsg : group s < g) : x < base g := by
  obtain ⟨j,hj,rfl⟩ := in_cells.mp hx
  refine lt_of_lt_of_le ?_ (base_mono (show group s + 1 ≤ g from hsg))
  have t := Nat.mul_le_mul_right (width (group s)) (show slot s + 1 ≤ _ from hs)
  rw [Nat.add_mul,one_mul] at t
  rw [base_step]
  unfold pos
  omega

theorem pos_inj {i} (e : pos s i = pos s j) : i = j := Nat.add_left_cancel e

theorem countAsks (s) : (asks s).length ≤ width (group s) * bound (group s) := by
  let f x := queries (bound (group s)) (output s x)
  have hw (l : List ℕ) : (l.flatMap f).length ≤ l.length * bound (group s) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      have h : (f a).length ≤ bound (group s) := by
        simp only [f,queries,List.length_take]
        exact min_le_left _ _
      omega
  have z := hw (cells s)
  rw [show (cells s).length = width (group s) by simp [cells]] at z
  exact z

theorem asks_small (h : group s < g) : (asks s).length ≤ width g * g := by
  have k : bound (group s) ≤ group s :=
    (Nat.unpair_right_le _).trans (Nat.unpair_right_le _)
  exact (countAsks s).trans (Nat.mul_le_mul (Nat.succ_le_succ (base_mono h.le)) (k.trans h.le))

theorem freeSlot (live : ℕ → Bool)
    (one : ∀ s t, live s = true → live t = true → group s = group t → s = t) (g : ℕ) :
    ∃ c < slots g, ∀ s, live s = true → group s < g → ∀ x ∈ patch g c, x ∉ asks s := by
  by_contra bad
  have hit (c : Fin (slots g)) :
      ∃ s, live s = true ∧ group s < g ∧
        ∃ i < width g * g, (asks s).getD i 0 ∈ patch g c.val := by
    have e : ¬ ∀ s, live s = true → group s < g → ∀ x ∈ patch g c.val, x ∉ asks s :=
      fun h => bad ⟨c.val,c.isLt,h⟩
    push Not at e
    obtain ⟨s,hs,sg,x,hx,h⟩ := e
    obtain ⟨i,hi,ex⟩ := List.mem_iff_getElem.mp h
    refine ⟨s,hs,sg,i,hi.trans_le (asks_small sg),?_⟩
    simpa [List.getD,hi,ex] using hx
  choose s hs sg i hi hx using hit
  let f (c : Fin (slots g)) : Fin g × Fin (width g * g) :=
    (⟨group (s c),sg c⟩,⟨i c,hi c⟩)
  have inj : Function.Injective f := by
    intro a b e
    have es := one _ _ (hs a) (hs b) (congrArg (fun z => z.1.val) e)
    have ei : i a = i b := congrArg (fun z => z.2.val) e
    have p := hx a
    rw [es,ei] at p
    exact Fin.ext (patch_index _ _ p (hx b))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at le
  unfold slots at le
  omega

end OMA.S_mo_264131

namespace OMA.S_mo_264131

open Nat.Partrec (Code)

def clean (s t : ℕ) :=
  group t ≠ group s ∧ (¬ group t < group s ∨ ∀ x ∈ cells s, x ∉ asks t)

instance clean_dec : DecidableRel clean := by
  intro s t
  unfold clean
  infer_instance

def ready (s : ℕ) (L : List ℕ) :=
  slot s < slots (group s) ∧ (∀ x ∈ cells s, (run s x).isSome = true) ∧
    ∀ t ∈ L, clean s t

instance ready_dec : DecidableRel ready := by
  intro s L
  unfold ready
  infer_instance

def history : ℕ → List ℕ :=
  Nat.rec [] (fun n L => if ready n L then n::L else L)

def liveAt (s : ℕ) := decide (ready s (history s))

variable {s t : ℕ}

theorem active : liveAt s = true ↔ ready s (history s) := decide_eq_true_iff

theorem earlier (n : ℕ) : s ∈ history n ↔ s < n ∧ liveAt s = true := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    change s ∈ (if ready n (history n) then n::history n else history n) ↔ _
    split
    next h =>
      rw [List.mem_cons,ih]
      by_cases e : s = n
      · subst s; simp [active.mpr h]
      · rw [or_iff_right e]
        exact and_congr_left fun _ => by omega
    next h =>
      rw [ih]
      exact and_congr_left fun a => by
        have ne : s ≠ n := by rintro rfl; exact h (active.mp a)
        omega

theorem priorClean (lt : s < t) (hs : liveAt s = true) (ht : liveAt t = true) :
    clean t s :=
  (active.mp ht).2.2 s ((earlier t).mpr ⟨lt,hs⟩)

theorem uniqueActive (s t : ℕ) (hs : liveAt s = true) (ht : liveAt t = true)
    (e : group s = group t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact ((priorClean h hs ht).1 e).elim
  · exact h
  · exact ((priorClean h ht hs).1 e.symm).elim

theorem settle (g : ℕ) (h : ∀ x, ∃ y, y ∈ (prog g).eval x) (L : List ℕ) :
    ∃ n, ∀ s ≥ n, ∀ x ∈ L, (Code.evaln s (prog g) x).isSome = true := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨y,hy⟩ := h a
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hy
    obtain ⟨n,hn⟩ := ih
    refine ⟨max k n,?_⟩
    intro s hs x hx
    rcases List.mem_cons.mp hx with rfl|h'
    · have e : Code.evaln s (prog g) x = some y :=
        Code.evaln_mono ((le_max_left _ _).trans hs) hk
      rw [e];rfl
    · exact hn s ((le_max_right _ _).trans hs) x h'

theorem cover (g : ℕ) (h : ∀ x, ∃ y, y ∈ (prog g).eval x) :
    ∃ s, liveAt s = true ∧ group s = g := by
  by_contra fail
  obtain ⟨c,hc,fresh⟩ := freeSlot liveAt uniqueActive g
  obtain ⟨n,hn⟩ := settle g h (patch g c)
  let s := Nat.pair g (Nat.pair c n)
  have gs : group s = g := by simp [group,s]
  have cs : slot s = c := by simp [slot,s]
  have ns : n ≤ s := (Nat.right_le_pair c n).trans (Nat.right_le_pair g _)
  have eq : cells s = patch g c := by rw [cells_eq,gs,cs]
  refine fail ⟨s,active.mpr ⟨by rwa [gs,cs],?_,?_⟩,gs⟩
  · simp only [run,gs,eq]
    exact hn s ns
  · intro t ht
    have a := ((earlier s).mp ht).2
    unfold clean
    rw [gs,eq]
    refine ⟨fun e => fail ⟨t,a,e⟩,?_⟩
    exact or_iff_not_imp_left.mpr fun lt => fresh t a (not_not.mp lt)

end OMA.S_mo_264131

namespace OMA.S_mo_264131

open Nat.Partrec (Code)
open Primrec (unpair fst snd const nat_mul nat_add succ id)

theorem pr_column : Primrec column := fst.comp unpair
theorem pr_group : Primrec group := fst.comp unpair
theorem pr_slot : Primrec slot := fst.comp (unpair.comp (snd.comp unpair))
theorem pr_bound : Primrec bound := snd.comp (unpair.comp (snd.comp unpair))
theorem pr_code : Primrec Code.ofNatCode := Primrec.ofNat Code
theorem pr_prog : Primrec prog := pr_code.comp pr_slot

def nextBase (a : ℕ × ℕ) :=
  a.2 + (a.1 * ((a.2 + 1) * a.1) + 1) * (a.2 + 1)

theorem pr_base : Primrec base := by
  have h : Primrec nextBase :=
    nat_add.comp snd (nat_mul.comp
      (succ.comp (nat_mul.comp fst (nat_mul.comp (succ.comp snd) fst))) (succ.comp snd))
  have step : Primrec₂ (fun (_ : ℕ) u => nextBase u) := h.comp snd
  apply (Primrec.nat_rec' Primrec.id (const 0) step).of_eq
  intro n
  change Nat.rec 0 (fun k v => nextBase (k,v)) n = base n
  induction n with
  | zero => rfl
  | succ n ih => rw [base];exact congrArg (fun z => nextBase (n,z)) ih

theorem pr_width : Primrec width := succ.comp pr_base

theorem pr_slots : Primrec slots :=
  succ.comp (nat_mul.comp Primrec.id (nat_mul.comp pr_width Primrec.id))

theorem pr_pos : Primrec₂ pos :=
  nat_add.comp (nat_add.comp (pr_base.comp (pr_group.comp fst))
    (nat_mul.comp (pr_slot.comp fst) (pr_width.comp (pr_group.comp fst)))) snd

theorem pr_cells : Primrec cells :=
  Primrec.list_map (Primrec.list_range.comp (pr_width.comp pr_group)) pr_pos

theorem pr_run : Primrec₂ run :=
  Code.primrec_evaln.comp ((fst.pair (pr_prog.comp (pr_group.comp fst))).pair snd)

theorem pr_output : Primrec₂ output := Primrec.option_getD.comp pr_run (const 0)

theorem pr_queries : Primrec₂ queries :=
  Primrec.list_take.comp fst (Primrec.option_getD.comp
    (Primrec.decode.comp (fst.comp (unpair.comp snd))) (const []))

theorem pr_asks : Primrec asks := by
  have q : Primrec₂ (fun s x => queries (bound (group s)) (output s x)) :=
    pr_queries.comp (pr_bound.comp (pr_group.comp fst)) pr_output
  exact Primrec.list_flatMap pr_cells q

theorem pr_mem {A : Type} [Primcodable A] :
    PrimrecRel (fun (a : A) (L : List A) => a ∈ L) := by
  have e : PrimrecRel (@Eq A) := Primrec.eq
  exact (e.exists_mem_list.comp snd fst).of_eq fun _ => by simp

theorem pr_clean : PrimrecRel clean := by
  have e : PrimrecRel (fun x s => x ∉ asks s) :=
    (pr_mem.comp fst (pr_asks.comp snd)).not
  have t := pr_group.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have s := pr_group.comp (Primrec.fst (α := ℕ) (β := ℕ))
  exact ((Primrec.eq.comp t s).not).and
    ((Primrec.nat_lt.comp t s).not.or (e.forall_mem_list.comp (pr_cells.comp fst) snd))

theorem pr_ready : PrimrecRel ready := by
  have k : PrimrecRel fun x s => (run s x).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (pr_run.comp snd fst)) (const true)
  have t : PrimrecRel fun t s => clean s t := pr_clean.comp snd fst
  exact (Primrec.nat_lt.comp (pr_slot.comp fst) (pr_slots.comp (pr_group.comp fst))).and
    ((k.forall_mem_list.comp (pr_cells.comp fst) fst).and (t.forall_mem_list.comp snd fst))

theorem pr_history : Primrec history := by
  have h : Primrec₂ (fun (_ : ℕ) (u : ℕ × List ℕ) =>
      if ready u.1 u.2 then u.1::u.2 else u.2) :=
    Primrec.ite (pr_ready.comp (fst.comp snd) (snd.comp snd))
      (Primrec.list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  exact Primrec.nat_rec' Primrec.id (const []) h

theorem schedule : Good liveAt := by
  refine ⟨(pr_ready.comp Primrec.id pr_history).decide,?_,uniqueActive,?_,cover⟩
  · intro s hs
    exact ⟨(active.mp hs).1,(active.mp hs).2.1⟩
  · intro s t st hs ht gh
    exact (priorClean st hs ht).2.resolve_left (not_not.mpr gh)

end OMA.S_mo_264131

namespace OMA.S_mo_264131

open Nat.Partrec (Code)
open Primrec (fst snd const unpair)
open Encodable (encode)

variable {live : ℕ → Bool}

theorem recover (c : Code) : Code.ofNatCode (encode c) = c :=
  Denumerable.ofNat_encode c

def task (i k : ℕ) (c : Code) := Nat.pair i (Nat.pair (encode c) k)

theorem task_spec (i k : ℕ) (c : Code) :
    column (task i k c) = i ∧ prog (task i k c) = c ∧ bound (task i k c) = k := by
  simp [column,prog,bound,task,recover]

theorem output_result (h : Good live) (s x : ℕ) (a : live s = true) (hx : x ∈ cells s) :
    output s x ∈ (prog (group s)).eval x := by
  have ready := (h.2.1 s a).2 x hx
  apply Code.evaln_sound (k := s)
  change (run s x).getD 0 ∈ run s x
  cases e : run s x with
  | none => simp [e] at ready
  | some => rfl

theorem listed (h : Good live) (c : Code) : ∃ i, numbering live i = c.eval := by
  by_cases total : ∀ x, ∃ y, y ∈ c.eval x
  · let g := task 0 0 c
    have pc : prog g = c := (task_spec _ _ _).2.1
    obtain ⟨s,a,sg⟩ := h.2.2.2.2 g (by rw [pc];exact total)
    refine ⟨Nat.pair 0 s,funext fun x => ?_⟩
    simp [numbering,a,sg,pc]
  · push Not at total
    obtain ⟨m,hm⟩ := total
    have e : c.eval m = Part.none := Part.eq_none_iff.mpr hm
    refine ⟨Nat.pair (m+1) (encode c),funext fun x => ?_⟩
    by_cases hx : m = x
    · subst x; simp [numbering,e]
    · simp [numbering,hx,recover]

theorem emptyCode : ∃ z : Code, z.eval = fun _ => Part.none :=
  Code.exists_code.mp (Partrec.nat_iff.mp Partrec.none)

def chooseCode (l : ℕ → Bool) (z : Code) (i x : ℕ) :=
  if i.unpair.1 = 0 then
    if l i.unpair.2 then prog (group i.unpair.2) else z
  else if i.unpair.1 = x+1 then z else Code.ofNatCode i.unpair.2

theorem number_rec (p : Primrec live) : Partrec₂ (numbering live) := by
  obtain ⟨z,hz⟩ := emptyCode
  have run : Primrec₂ (chooseCode live z) := by
    have i : Primrec fun a : ℕ × ℕ => a.1 := fst
    have lo := fst.comp (unpair.comp i)
    have hi := snd.comp (unpair.comp i)
    exact Primrec.ite (Primrec.eq.comp lo (const 0))
      (Primrec.ite (Primrec.eq.comp (p.comp hi) (const true))
        (pr_prog.comp (pr_group.comp hi)) (const z))
      (Primrec.ite (Primrec.eq.comp lo (Primrec.succ.comp snd)) (const z)
        (pr_code.comp hi))
  apply (Code.eval_part.comp run.to_comp Computable.snd).of_eq
  intro a
  unfold chooseCode numbering
  split_ifs <;> simp [hz]

/-- Main rows tell us a point of convergence or are empty.
The other rows tell us a point of divergence. -/
theorem noTranslation (h : Good live) :
    ¬ ∃ tr : Code → ℕ, Computable tr ∧ ∀ c, numbering live (tr c) = c.eval := by
  rintro ⟨tr,ct,works⟩
  obtain ⟨z,hz⟩ := emptyCode
  let flip (i : ℕ) : Code :=
    if i.unpair.1 = 0 ∧ live i.unpair.2 = true then z else Code.zero
  have p : Primrec flip :=
    Primrec.ite ((Primrec.eq.comp (fst.comp unpair) (const 0)).and
      (Primrec.eq.comp (h.1.comp (snd.comp unpair)) (const true))) (const z) (const _)
  obtain ⟨c,ec⟩ := Code.fixed_point (p.to_comp.comp ct)
  let i := tr c
  have e : (flip i).eval = numbering live i := ec.trans (works c).symm
  by_cases tag : i.unpair.1 = 0
  · by_cases a : live i.unpair.2 = true
    · let s := i.unpair.2
      have x : pos s 0 ∈ cells s := in_cells.mpr ⟨0,Nat.zero_lt_succ _,rfl⟩
      have m := output_result h s _ a x
      have no := congrFun e (pos s 0)
      simp only [flip,tag,a,and_self,if_true,hz,numbering] at no
      exact Part.notMem_none _ (no.symm ▸ m)
    · have no := congrFun e 0
      simp [flip,tag,a,numbering,Code.eval] at no
      exact Part.notMem_none 0 (no ▸ Part.mem_some 0)
  · let x := i.unpair.1 - 1
    have q : i.unpair.1 = x+1 := by unfold x;omega
    have no := congrFun e x
    simp only [flip,tag,false_and,if_false,numbering,if_pos q,Code.eval] at no
    exact Part.notMem_none 0 (no ▸ Part.mem_some 0)

theorem incompatible (h : Good live) : Nonacceptable (numbering live) :=
  ⟨number_rec h.1,listed h,noTranslation h⟩

end OMA.S_mo_264131

namespace OMA.S_mo_264131

def extend (L : List Word) : List Word :=
  L.map (true :: ·) ++ L.map (false :: ·)

def words : ℕ → List Word := Nat.rec [[]] (fun _ => extend)

theorem words_iff {w : Word} {n} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    change w ∈ extend (words n) ↔ _
    cases w with
    | nil => simp [extend]
    | cons a w => cases a <;> simp [extend,ih]

theorem distinct (n) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    change (extend (words n)).Nodup
    refine List.nodup_append.mpr ⟨ih.map (by intro a b h;exact (List.cons.inj h).2),
      ih.map (by intro a b h;exact (List.cons.inj h).2),?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem moreWords (n) : (words n).length < (words (n+1)).length := by
  have pos : 0 < (words n).length :=
    List.length_pos_of_mem (words_iff.mpr (List.length_replicate (n := n) (a := true)))
  change _ < (extend (words n)).length
  simp only [extend,List.length_append,List.length_map]
  omega

def pick (B L : List Word) : Word :=
  L.foldr (fun w old => if w ∈ B then old else w) []

theorem picks {B L : List Word} (h : ∃ w ∈ L, w ∉ B) :
    pick B L ∈ L ∧ pick B L ∉ B := by
  induction L with
  | nil => simp at h
  | cons w L ih =>
    change (if w ∈ B then pick B L else w) ∈ w::L ∧ (if w ∈ B then pick B L else w) ∉ B
    split
    next hw =>
      obtain ⟨v,hv,hb⟩ := h
      have t := ih ⟨v,(List.mem_cons.mp hv).resolve_left (fun e => hb (e.symm ▸ hw)),hb⟩
      exact ⟨List.mem_cons_of_mem _ t.1,t.2⟩
    next hw => exact ⟨List.mem_cons_self,hw⟩

def miss (n : ℕ) (f : Word → Word) := pick ((words n).map f) (words (n+1))

theorem missing (n) (f : Word → Word) : (miss n f).length = n+1 ∧
    ∀ w : Word, w.length = n → miss n f ≠ f w := by
  let L := (words n).map f
  have e : ∃ v ∈ words (n+1), v ∉ L := by
    by_contra bad
    have sub : (words (n+1)).toFinset ⊆ L.toFinset := by
      intro w hw
      exact List.mem_toFinset.mpr (by_contra fun h => bad ⟨w,List.mem_toFinset.mp hw,h⟩)
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rw [List.toFinset_card_of_nodup (distinct _),show L.length = (words n).length
      from List.length_map f] at le
    exact (not_le_of_gt (moreWords n)) le
  have h := picks e
  refine ⟨words_iff.mp h.1,fun w hw eq => h.2 ?_⟩
  exact List.mem_map.mpr ⟨w,words_iff.mpr hw,eq.symm⟩

open Primrec (fst snd const)

theorem pr_extend : Primrec extend := by
  have p (b : Bool) : Primrec₂ fun (_ : List Word) (w : Word) => b::w :=
    Primrec.list_cons.comp (const _) snd
  exact Primrec.list_append.comp (Primrec.list_map Primrec.id (p _))
    (Primrec.list_map Primrec.id (p _))

theorem pr_words : Primrec words := by
  have step : Primrec₂ (fun (_ : ℕ) (z : ℕ × List Word) => extend z.2) :=
    pr_extend.comp (snd.comp snd)
  exact Primrec.nat_rec' Primrec.id (const [[]]) step

theorem pr_pick : Primrec₂ pick := by
  have p : Primrec₂ fun (u : List Word × List Word) (z : Word × Word) =>
      if z.1 ∈ u.1 then z.2 else z.1 :=
    Primrec.ite (pr_mem.comp (fst.comp snd) (fst.comp fst)) (snd.comp snd) (fst.comp snd)
  exact Primrec.list_foldr snd (const []) p

end OMA.S_mo_264131

namespace OMA.S_mo_264131

abbrev Tape := List (ℕ × Word)

def color (s : ℕ) := column (group s)
def start (s : ℕ) := base (group s)

def mark (s : ℕ) (w : Word) (x : ℕ) :=
  ∃ j ∈ List.range (width (group s)), pos s j = x ∧ w.getD j false = true

instance mark_dec (s w x) : Decidable (mark s w x) := by
  unfold mark
  infer_instance

def oldBit (L : Tape) (i x : ℕ) :=
  decide (∃ u ∈ L, color u.1 ≠ i ∧ mark u.1 u.2 x)

def guess (s : ℕ) (L : Tape) (w : Word) (x : ℕ) : Bool :=
  if x < start s then w.getD x false else oldBit L (color s) x

def predict (s : ℕ) (B : ℕ → Bool) : Word :=
  (cells s).map fun x => answer (bound (group s)) (output s x) B

def write (s : ℕ) (L : Tape) :=
  miss (start s) fun w => predict s (guess s L w)

def tape (live : ℕ → Bool) : ℕ → Tape :=
  Nat.rec [] (fun s L => if live s then (s,write s L)::L else L)

def pattern (live : ℕ → Bool) (s : ℕ) := write s (tape live s)

def event (live : ℕ → Bool) (v : ℕ × ℕ × ℕ) :=
  decide (live v.2.2 = true ∧ v.1 = color v.2.2 ∧ mark v.2.2 (pattern live v.2.2) v.2.1)

def family (live : ℕ → Bool) (i : ℕ) := {x | ∃ s, event live (i,x,s) = true}

variable {live : ℕ → Bool} {s t i x j : ℕ} {w : Word}

theorem event_iff : event live (i,x,s) = true ↔
    live s = true ∧ i = color s ∧ mark s (pattern live s) x := decide_eq_true_iff

theorem mark.cell (h : mark s w x) : x ∈ cells s := by
  obtain ⟨j,hj,e,_⟩ := h
  exact in_cells.mpr ⟨j,List.mem_range.mp hj,e⟩

theorem tape_iff : (t,w) ∈ tape live s ↔ t < s ∧ live t = true ∧ w = pattern live t := by
  induction s with
  | zero => simp [tape]
  | succ s ih =>
    change (t,w) ∈ (if live s then (s,pattern live s)::tape live s else tape live s) ↔ _
    by_cases e : t = s
    · subst t
      cases a : live s <;> simp [a,ih]
    · have eq : t < s+1 ↔ t < s := by omega
      cases live s <;> simp [ih,e,eq]

theorem oldBit_iff (L : Tape) :
    oldBit L i x = true ↔ ∃ u ∈ L, color u.1 ≠ i ∧ mark u.1 u.2 x :=
  decide_eq_true_iff

theorem sameEvent (h : Good live) (a : live s = true) (b : live t = true)
    (hs : x ∈ cells s) (ht : x ∈ cells t) : s = t := by
  rcases lt_trichotomy (group s) (group t) with lt|eq|lt
  · exact ((not_lt_of_ge (low_cell ht)) (high_cell (h.2.1 _ a).1 hs lt)).elim
  · exact h.2.2.1 _ _ a b eq
  · exact ((not_lt_of_ge (low_cell hs)) (high_cell (h.2.1 _ b).1 ht lt)).elim

theorem separated (h : Good live) (a : x ∈ family live i) (b : x ∈ family live j) : i = j := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  obtain ⟨as,rfl,ms⟩ := event_iff.mp hs
  obtain ⟨at',rfl,mt⟩ := event_iff.mp ht
  rw [sameEvent h as at' ms.cell mt.cell]

theorem actual (h : Good live) (a : live s = true) (hj : j < width (group s)) :
    pos s j ∈ family live (color s) ↔ (pattern live s).getD j false = true := by
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨b,_,m⟩ := event_iff.mp e
    have z : pos s j ∈ cells s := in_cells.mpr ⟨j,hj,rfl⟩
    have et := sameEvent h a b z m.cell
    subst t
    obtain ⟨i,_,eq,p⟩ := m
    exact pos_inj eq ▸ p
  · exact fun bit => ⟨s,event_iff.mpr ⟨a,rfl,j,List.mem_range.mpr hj,rfl,bit⟩⟩

theorem settled (h : Good live) (a : live s = true) (hx : x ∈ asks s) (hi : start s ≤ x) :
    oldBit (tape live s) (color s) x = true ↔
      ∃ j, j ≠ color s ∧ x ∈ family live j := by
  rw [oldBit_iff]
  constructor
  · rintro ⟨⟨t,w⟩,ht,ne,m⟩
    obtain ⟨_,b,rfl⟩ := tape_iff.mp ht
    exact ⟨color t,ne,t,event_iff.mpr ⟨b,rfl,m⟩⟩
  · rintro ⟨j,ne,t,e⟩
    obtain ⟨b,rfl,m⟩ := event_iff.mp e
    refine ⟨(t,pattern live t),tape_iff.mpr ⟨?_,b,rfl⟩,ne,m⟩
    by_contra no
    have st : s < t := lt_of_le_of_ne (le_of_not_gt no) (by rintro rfl;exact ne rfl)
    rcases lt_trichotomy (group t) (group s) with lt|eq|lt
    · exact (not_lt_of_ge hi) (high_cell (h.2.1 _ b).1 m.cell lt)
    · exact ne (congrArg column eq)
    · exact h.2.2.2.1 _ _ st a b lt x m.cell hx

end OMA.S_mo_264131

namespace OMA.S_mo_264131

open Primrec (fst snd const)

variable {X : Type} [Primcodable X]
variable {s i x : X → ℕ} {w : X → Word} {L : X → Tape}

theorem pr_color : Primrec color := pr_column.comp pr_group
theorem pr_start : Primrec start := pr_base.comp pr_group

theorem pr_mark (a : Primrec s) (b : Primrec w) (p : Primrec x) :
    PrimrecPred fun u => mark (s u) (w u) (x u) := by
  have test : PrimrecRel fun (j : ℕ) (u : X) =>
      pos (s u) j = x u ∧ (w u).getD j false = true :=
    (Primrec.eq.comp (pr_pos.comp (a.comp snd) fst) (p.comp snd)).and
      (Primrec.eq.comp ((Primrec.list_getD false).comp (b.comp snd) fst) (const true))
  exact test.exists_mem_list.comp
    (Primrec.list_range.comp (pr_width.comp (pr_group.comp a))) Primrec.id

theorem pr_old (q : Primrec L) (a : Primrec i) (p : Primrec x) :
    Primrec fun u => oldBit (L u) (i u) (x u) := by
  have t : PrimrecRel fun (z : ℕ × Word) (u : X) =>
      color z.1 ≠ i u ∧ mark z.1 z.2 (x u) :=
    ((Primrec.eq.comp (pr_color.comp (fst.comp fst)) (a.comp snd)).not).and
      (pr_mark (fst.comp fst) (snd.comp fst) (p.comp snd))
  exact (t.exists_mem_list.comp q Primrec.id).decide

theorem pr_guess (a : Primrec s) (q : Primrec L) (b : Primrec w) (p : Primrec x) :
    Primrec fun u => guess (s u) (L u) (w u) (x u) :=
  Primrec.ite (Primrec.nat_lt.comp p (pr_start.comp a))
    ((Primrec.list_getD false).comp b p) (pr_old q (pr_color.comp a) p)

theorem pr_prediction (a : Primrec s) (q : Primrec L) (b : Primrec w) :
    Primrec fun u => predict (s u) (guess (s u) (L u) (w u)) := by
  have t : Primrec₂ (fun u z => answer (bound (group (s u))) (output (s u) z)
      (guess (s u) (L u) (w u))) := by
    have z : Primrec fun d : X × ℕ => output (s d.1) d.2 :=
      pr_output.comp (a.comp fst) snd
    have table : Primrec fun d : X × ℕ =>
        ((Encodable.decode (output (s d.1) d.2).unpair.2 : Option Word).getD []) :=
      Primrec.option_getD.comp (Primrec.decode.comp (snd.comp (Primrec.unpair.comp z))) (const [])
    have replies : Primrec₂ (fun (d : X × ℕ) y => guess (s d.1) (L d.1) (w d.1) y) :=
      pr_guess (a.comp (fst.comp fst)) (q.comp (fst.comp fst)) (b.comp (fst.comp fst)) snd
    have qs := pr_queries.comp (pr_bound.comp (pr_group.comp (a.comp fst))) z
    exact (Primrec.list_getD false).comp table
      (Primrec.encode.comp (Primrec.list_map qs replies))
  exact Primrec.list_map (pr_cells.comp a) t

theorem pr_write : Primrec₂ write := by
  have f : Primrec₂ fun (d : ℕ × Tape) b =>
      predict d.1 (guess d.1 d.2 b) :=
    pr_prediction (fst.comp fst) (snd.comp fst) snd
  exact pr_pick.comp (Primrec.list_map (pr_words.comp (pr_start.comp fst)) f)
    (pr_words.comp (Primrec.succ.comp (pr_start.comp fst)))

variable {live : ℕ → Bool}

theorem pr_tape (p : Primrec live) : Primrec (tape live) := by
  have z : Primrec₂ (fun (_ : ℕ) (u : ℕ × Tape) =>
      if live u.1 then (u.1,write u.1 u.2)::u.2 else u.2) :=
    Primrec.ite (Primrec.eq.comp (p.comp (fst.comp snd)) (const true))
      (Primrec.list_cons.comp ((fst.comp snd).pair (pr_write.comp (fst.comp snd) (snd.comp snd)))
      (snd.comp snd)) (snd.comp snd)
  exact Primrec.nat_rec' Primrec.id (const []) z

theorem pr_event (p : Primrec live) : Primrec (event live) := by
  have a : Primrec fun d : ℕ × ℕ × ℕ => d.2.2 := snd.comp snd
  exact ((Primrec.eq.comp (p.comp a) (const true)).and
    ((Primrec.eq.comp fst (pr_color.comp a)).and
      (pr_mark a (pr_write.comp a ((pr_tape p).comp a)) (fst.comp snd)))).decide

end OMA.S_mo_264131

namespace OMA.S_mo_264131

open Nat.Partrec (Code)

variable {live : ℕ → Bool} {s i : ℕ}

theorem guess_predict (h : Good live) (a : live s = true) (b : ℕ → Bool)
    (hb : ∀ x, b x = true ↔ ∃ j, j ≠ color s ∧ x ∈ family live j) :
    pattern live s ≠ predict s b := by
  let w := (List.range (start s)).map b
  have len : w.length = start s := by simp [w]
  have eq : predict s (guess s (tape live s) w) = predict s b := by
    apply List.map_congr_left
    intro x hx
    unfold answer
    have agree : (queries (bound (group s)) (output s x)).map (guess s (tape live s) w)
        = (queries (bound (group s)) (output s x)).map b := by
      apply List.map_congr_left
      intro y hy
      unfold guess
      split
      next small =>
        simp [w,List.getD_eq_getElem?_getD,List.getElem?_range small]
      next big =>
        have asked : y ∈ asks s := List.mem_flatMap.mpr ⟨x,hx,hy⟩
        exact Bool.eq_iff_iff.mpr ((settled h a asked (le_of_not_gt big)).trans (hb y).symm)
    rw [agree]
  rw [← eq]
  exact (missing (start s) (fun v => predict s (guess s (tape live s) v))).2 w len

theorem noPrediction (h : Good live) (a : live s = true) (b : ℕ → Bool)
    (hb : ∀ x, b x = true ↔ ∃ j, j ≠ color s ∧ x ∈ family live j)
    (e : ∀ x ∈ cells s, x ∈ family live (color s) ↔
      answer (bound (group s)) (output s x) b = true) : False := by
  have lw : (pattern live s).length = width (group s) :=
    (missing (start s) (fun v => predict s (guess s (tape live s) v))).1
  apply guess_predict h a b hb
  apply List.ext_getElem (by simp [predict,cells,lw])
  intro j hj hk
  have jlt := hj.trans_eq lw
  have member : pos s j ∈ cells s := in_cells.mpr ⟨j,jlt,rfl⟩
  have bit := (actual h a jlt).symm.trans (e _ member)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] at bit
  simp only [predict,cells,List.getElem_map,List.getElem_range]
  exact Bool.eq_iff_iff.mpr bit

theorem independent (h : Good live) : IndependentFamily live := by
  refine ⟨family live,event live,pr_event h.1,fun _ _ => Iff.rfl,?_,?_,?_⟩
  · intro u x t e
    obtain ⟨a,eq,m⟩ := event_iff.mp e
    exact ⟨a,eq,m.cell⟩
  · exact fun _ _ _ => separated h
  rintro u ⟨k,c,b,hb,hc⟩
  let g := task u k c
  obtain ⟨col,pc,kc⟩ := task_spec u k c
  have ht : ∀ x, ∃ y, y ∈ (prog g).eval x := by
    rw [show prog g = c from pc]
    intro x
    obtain ⟨y,hy,_⟩ := hc x
    exact ⟨y,hy⟩
  obtain ⟨s,a,sg⟩ := h.2.2.2.2 g ht
  have es : color s = u := (congrArg column sg).trans col
  have ec : prog (group s) = c := (congrArg prog sg).trans pc
  have ek : bound (group s) = k := (congrArg bound sg).trans kc
  refine noPrediction h a b (by rw [es];exact hb) ?_
  intro x hx
  obtain ⟨y,hy,e⟩ := hc x
  have out := output_result h s x a hx
  rw [ec] at out
  rw [es,ek,Part.mem_unique out hy]
  exact e

end OMA.S_mo_264131

open OMA.S_mo_264131

theorem OMA.solution : type_of% @OMA.S_mo_264131.main := by
  exact ⟨⟨liveAt,schedule⟩,fun _ h => ⟨incompatible h, independent h⟩⟩
