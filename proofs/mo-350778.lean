import OMAStatements.S_mo_350778
import Mathlib.Order.Extension.Well
import Mathlib.Tactic.Choose
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# The clock selected by the model

Pick representatives for a countable family of sentences BEFORE
taking the oracle coding them. Each model specifies an index i and
its clock is the binary relation given by the ith program on i
relative to its bit predicate. The theory fixes those bits and bars
each well-founded diagonal index separately.

Every analytic sublist omits at least one valid prohibition. In the
full model the chosen clock has a descending path. Name that path,
apply downward Loewenheim-Skolem to one sentence and pass from the
countable back-and-forth system to an isomorphism.
-/

namespace OMA.S_mo_350778

open Nat.Partrec (Code)
open Primrec (fst snd unpair)

def clock (r : Tape) (i : ℕ) := edge r i i

def listFor (r : Tape) : Set Index :=
  {t | match t with
    | .inl i => ¬ ∃ d, Falls (clock r i) d
    | .inr (b,i) => r i = b}

theorem evaluator {f : ℕ →. ℕ} (h : Partrec f) :
    ∃ i, ∀ n, (Code.ofNatCode i).eval n = f n := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨Encodable.encode c,?_⟩
  rw [show Code.ofNatCode (Encodable.encode c) = c from Denumerable.ofNat_encode c,hc]
  exact fun _ => rfl

theorem universal (r : Tape) : ∃ e, ∀ i, edge r e i = clock r i := by
  have h : Partrec (fun n : ℕ => (Code.ofNatCode n.unpair.1).eval n) :=
    Code.eval_part.comp ((Computable.ofNat _).comp (fst.comp unpair).to_comp) Computable.id
  obtain ⟨e,he⟩ := evaluator h
  refine ⟨e,fun i => ?_⟩
  funext a b
  simp only [clock,edge,he,input,Nat.unpair_pair]

theorem bitSet (r : Tape) (b : Bool) : Analytic r {i | r i ≠ b} := by
  let g := fun n : ℕ => if b then 1 - n.unpair.2.unpair.1 else n.unpair.2.unpair.1
  have pg : Primrec g := by
    have h := fst.comp (unpair.comp (snd.comp unpair))
    cases b
    · exact h
    · exact Primrec.nat_sub.comp (Primrec.const 1) h
  obtain ⟨e,he⟩ := evaluator pg.to_comp.partrec
  have eq (i x y) : edge r e i x y ↔ r i ≠ b := by
    unfold edge
    simp only [he,g,input]
    cases b <;> cases r i <;> simp
  refine ⟨e,?_⟩
  intro i
  exact ⟨fun h => ⟨fun _ => 0,fun _ => (eq _ _ _).mpr h⟩,fun ⟨_,h⟩ => (eq _ _ _).mp (h 0)⟩

theorem coanalyticList (r : Tape) : Light r (listFor r)ᶜ := by
  obtain ⟨e,he⟩ := universal r
  refine ⟨⟨e,?_⟩,fun b => bitSet r b⟩
  intro i
  rw [he]
  exact not_not

/-- If an analytic sublist is controlled by program e, the prohibition
at e itself must be valid and missing from that sublist. -/
theorem omitted {r : Tape} {T : Set Index} (hs : T ⊆ listFor r) (ha : Light r T) :
    ∃ i, WellFounded (clock r i) ∧ Sum.inl i ∉ T := by
  obtain ⟨i,hi⟩ := ha.1
  have hx : Sum.inl i ∉ T := fun h => (hs h : ¬ ∃ d, Falls (clock r i) d) ((hi i).mp h)
  refine ⟨i,wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩,hx⟩
  exact fun d => hx ((hi i).mpr ⟨d.val,d.property⟩)

theorem clockNet {L : Lang} {A B : Obj L} (h : EF A B) {R : Clock} (hr : WellFounded R) :
    ∃ S : Levels A B, Net (A := A) (B := B) R S := by
  let : IsWellFounded ℕ R := ⟨hr⟩
  obtain ⟨T,ht,hw⟩ := IsWellFounded.exists_well_order_ge R
  obtain ⟨S,hs,hm⟩ := h T hw
  exact ⟨S,hs,fun i j hij => hm i j (ht _ _ hij)⟩

end OMA.S_mo_350778

namespace OMA.S_mo_350778

variable {L : Lang} {A B : Obj L}

theorem boundedStage {ι : Type} [Finite ι] {X : Type} {s : ℕ → Set X}
    (hm : Monotone s) {v : ι → X} (hv : ∀ i, v i ∈ ⋃ n, s n) :
    ∃ n, ∀ i, v i ∈ s n := by
  have h (K : Set ι) (hK : K.Finite) : ∃ n, ∀ i ∈ K, v i ∈ s n := by
    induction K,hK using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i K _ _ ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hv'⟩ := Set.mem_iUnion.mp (hv i)
      refine ⟨max n m,?_⟩
      rintro j (rfl|hj)
      · exact hm (le_max_right _ _) hv'
      · exact hm (le_max_left _ _) (hn j hj)
  obtain ⟨n,hn⟩ := h _ Set.finite_univ
  exact ⟨n,fun i => hn i (Set.mem_univ i)⟩

theorem chainPartial {s : ℕ → Graph A B} (hm : Monotone s)
    (hp : ∀ n, Partial (A := A) (B := B) (s n)) :
    Partial (A := A) (B := B) (⋃ n, s n) := by
  constructor
  · intro x y u v hxy huv
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hxy
    obtain ⟨m,hm'⟩ := Set.mem_iUnion.mp huv
    exact (hp (max n m)).1 x y u v (hm (le_max_left _ _) hn) (hm (le_max_right _ _) hm')
  · intro i v w h
    obtain ⟨n,hn⟩ := boundedStage (v := fun j => (v j,w j)) hm h
    exact (hp n).2 i v w hn

theorem totalIso {g : Graph A B} (hg : Partial (A := A) (B := B) g)
    (hl : ∀ x, ∃ y, (x,y) ∈ g) (hr : ∀ y, ∃ x, (x,y) ∈ g) : Iso A B := by
  choose f hf using hl
  have hi : Function.Injective f := fun _ _ h => (hg.1 _ _ _ _ (hf _) (hf _)).mpr h
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hr y
    exact ⟨x,(hg.1 x _ x y (hf x) hx).mp rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun s v => hg.2 s v (f ∘ v) (fun i => hf (v i))⟩

/-- Two steps down the descending path cover one more element on
each side. Taking the union gives an actual isomorphism. -/
theorem branchIso {R : Clock} {S : Levels A B} (hn : Net (A := A) (B := B) R S)
    {d : Path} (hd : Falls R d) (ha : Countable A.X) (hb : Countable B.X) : Iso A B := by
  let := A.inhabited
  let := B.inhabited
  obtain ⟨a,ea⟩ := countable_iff_exists_surjective.mp ha
  obtain ⟨b,eb⟩ := countable_iff_exists_surjective.mp hb
  let At := fun n => ↥(S (d (2*n)))
  have step : ∀ n, ∀ g : At n, ∃ h : At (n+1), g.val ⊆ h.val ∧
      (∃ y, (a n,y) ∈ h.val) ∧ ∃ x, (x,b n) ∈ h.val := by
    intro n g
    obtain ⟨u,hu,gu,y,hy⟩ := (hn.2 _ _ (hd (2*n)) _ g.property).1 (a n)
    obtain ⟨v,hv,uv,x,hx⟩ := (hn.2 _ _ (hd (2*n+1)) _ hu).2 (b n)
    have eq : 2*n+1+1 = 2*(n+1) := by omega
    rw [eq] at hv
    exact ⟨⟨v,hv⟩,gu.trans uv,⟨y,uv hy⟩,x,hx⟩
  choose advance more left right using step
  let g : ∀ n, At n := Nat.rec ⟨∅,(hn.1 _).1⟩ advance
  let s := fun n => (g n).val
  have hm : Monotone s := monotone_nat_of_le_succ (fun n => more n (g n))
  refine totalIso (chainPartial (A := A) (B := B) hm (fun n => (hn.1 _).2 _ (g n).property)) ?_ ?_
  · intro x
    obtain ⟨n,rfl⟩ := ea x
    obtain ⟨y,hy⟩ := left n (g n)
    exact ⟨y,Set.mem_iUnion.mpr ⟨n+1,hy⟩⟩
  · intro y
    obtain ⟨n,rfl⟩ := eb y
    obtain ⟨x,hx⟩ := right n (g n)
    exact ⟨x,Set.mem_iUnion.mpr ⟨n+1,hx⟩⟩

end OMA.S_mo_350778

namespace OMA.S_mo_350778

variable {L : Lang} {C : Book L} {P Q : Page L → Prop}

theorem earlier {t r : Tape} {k : ℕ} (h : bits t k = bits r k) {i : ℕ} (hi : i < k) :
    t i = r i := by
  simpa only [bits,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.some.injEq]
    using congrArg (fun v => v[i]?) h

theorem fewer {t r : Tape} {k : ℕ} (h : bits t k = bits r k) {m : ℕ} (hm : m ≤ k) :
    bits t m = bits r m :=
  List.map_inj_left.mpr (fun _ hx => earlier h ((List.mem_range.mp hx).trans_le hm))

theorem linkLocal (a b) : Local (fun r i _ => clock r i a b) := by
  rintro r i _ ⟨n,h⟩
  refine ⟨max (i+1) n,fun t _ ht _ => ⟨n,?_⟩⟩
  have hi : i < max (i+1) n := Nat.lt_of_succ_le (le_max_left _ _)
  unfold input
  rw [earlier ht hi,fewer ht (le_max_right _ _)]
  exact h

theorem downLocal (n : ℕ) : Local (fun r i d => clock r i (d (n+1)) (d n)) := by
  intro r i d h
  obtain ⟨k,hk⟩ := linkLocal _ _ r i d h
  refine ⟨max k (n+2),?_⟩
  intro t f ht hf
  have hn : n+1 < max k (n+2) := Nat.lt_of_succ_le (le_max_right _ _)
  rw [hf (n+1) hn,hf n (Nat.lt_trans (Nat.lt_succ_self _) hn)]
  exact hk t d (fewer ht (le_max_left _ _)) (fun _ _ => rfl)

theorem Basic.imp (hp : Basic L P) (hq : Basic L Q) : Basic L (fun w => P w → Q w) := by
  have e : (fun w => P w → Q w) = (fun w => ¬(P w ∧ ¬ Q w)) := by
    funext w
    simp
  rw [e]
  exact (hp.conj hq.neg).neg

def Network (w : Page L) : Prop :=
  Net (A := w.left) (B := w.right) (clock w.real w.mark) w.maps

def Descends (w : Page L) : Prop := Falls (clock w.real w.mark) w.path

theorem networkBasic (L : Lang) : Basic L Network := by
  unfold Network Net
  refine Basic.safe.conj (Basic.all ?_)
  intro i
  apply Basic.all
  intro j
  exact (Basic.data _ (linkLocal j i)).imp (.move i j)

theorem downBasic (L : Lang) : Basic L Descends :=
  Basic.all fun n => Basic.data _ (downLocal n)

def MatchIndex (u : Index) (w : Page L) : Prop :=
  match u with
  | .inl i => w.mark ≠ i
  | .inr (b,i) => w.real i = b

theorem matchBasic (L : Lang) (u : Index) : Basic L (MatchIndex u) := by
  rcases u with i|⟨b,i⟩
  · exact Basic.data (fun _ m _ => m ≠ i)
      (fun _ _ _ h => ⟨0,fun _ _ _ _ => h⟩)
  · exact Basic.data (fun r _ _ => r i = b)
      (fun _ _ _ h => ⟨i+1,fun _ _ e _ => (earlier e (Nat.lt_succ_self _)).trans h⟩)

def Has (C : Book L) (P : Page L → Prop) := ∃ s, ∀ w, C.sat s w ↔ P w

theorem Has.neg (h : Has C P) : Has C (fun w => ¬ P w) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨s,hs⟩ := C.neg p
  exact ⟨s,fun w => (hs w).trans (not_congr (hp w))⟩

theorem Has.conj (h : Has C P) (g : Has C Q) : Has C (fun w => P w ∧ Q w) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  obtain ⟨s,hs⟩ := C.conj p q
  exact ⟨s,fun w => (hs w).trans (and_congr (hp w) (hq w))⟩

theorem Has.imp (h : Has C P) (g : Has C Q) : Has C (fun w => P w → Q w) := by
  have e : (fun w => P w → Q w) = (fun w => ¬(P w ∧ ¬ Q w)) := by
    funext w
    simp
  rw [e]
  exact (h.conj g.neg).neg

def Split (T : Obj L → Prop) (w : Page L) : Prop :=
  ¬(T w.left ↔ T w.right)

theorem splitHas {T : Obj L → Prop} (h : OnSorts C T) : Has C (Split T) := by
  have a : Has C (fun w => T w.left) := h.1
  have b : Has C (fun w => T w.right) := h.2
  have e : Split T = fun w => ¬((T w.left → T w.right) ∧ (T w.right → T w.left)) := by
    funext w
    exact propext (not_congr iff_iff_implies_and_implies)
  rw [e]
  exact ((a.imp b).conj (b.imp a)).neg

end OMA.S_mo_350778

namespace OMA.S_mo_350778

variable {L : Lang} {C : Book L} {T : Obj L → Prop}

def Requirement (T : Obj L → Prop) (i : Index) (w : Page L) :=
  (Split T w ∧ Network w) ∧ MatchIndex i w

theorem sentences (h : OnSorts C T) :
    ∃ f : Index → C.Sent, ∀ i w, C.sat (f i) w ↔ Requirement T i w := by
  have net : Has C Network := C.basic _ (networkBasic L)
  have each (i : Index) : Has C (Requirement T i) :=
    ((splitHas h).conj net).conj (C.basic _ (matchBasic _ i))
  unfold Has at each
  exact Classical.skolem.mp each

theorem testPart {A B : Obj L} (he : EF A B) (hd : ¬ (T A ↔ T B))
    {r : Tape} {H : Set Index} (sub : H ⊆ listFor r) (ha : Light r H) :
    ∃ w, ∀ i ∈ H, Requirement T i w := by
  obtain ⟨i,hi,notIn⟩ := omitted sub ha
  obtain ⟨S,hs⟩ := clockNet he hi
  refine ⟨⟨A,B,S,r,i,fun _ => 0⟩,fun u hu => ⟨⟨hd,hs⟩,?_⟩⟩
  rcases u with j|⟨b,j⟩
  · exact fun e => notIn ((show i = j from e).symm ▸ hu)
  · exact sub hu

theorem fromWhole {r : Tape} {w : Page L} (h : ∀ i ∈ listFor r, Requirement T i w) :
    ∃ z, (Split T z ∧ Network z) ∧ Descends z := by
  have bits' (i) : (Sum.inr (r i,i) : Index) ∈ listFor r := rfl
  have hw : w.real = r := funext fun i => (h _ (bits' i)).2
  have existsPath : ∃ d, Falls (clock r w.mark) d := by
    by_contra bad
    exact (h (Sum.inl w.mark) bad).2 rfl
  obtain ⟨d,hd⟩ := existsPath
  rw [← hw] at hd
  exact ⟨{w with path := d},(h _ (bits' 0)).1,hd⟩

theorem separate {A B : Obj L} (he : EF A B) (hd : ¬ (T A ↔ T B))
    (hc : Compact C) (ht : OnSorts C T) :
    ∃ z, (Split T z ∧ Network z) ∧ Descends z := by
  obtain ⟨f,hf⟩ := sentences ht
  obtain ⟨r,hr⟩ := hc f
  have all : HasModel C f (listFor r) := by
    apply hr _ (coanalyticList _)
    intro H sub ha _
    obtain ⟨w,hw⟩ := testPart he hd sub ha
    exact ⟨w,fun i hi => (hf i w).mpr (hw i hi)⟩
  obtain ⟨w,hw⟩ := all
  exact fromWhole (r := r) (w := w) (fun i hi => (hf i w).mp (hw i hi))

theorem exclude (hl : SmallModels C) (hinv : Invariant T) (ht : OnSorts C T) :
    ¬ ∃ z, (Split T z ∧ Network z) ∧ Descends z := by
  have net : Has C Network := C.basic _ (networkBasic L)
  have down : Has C Descends := C.basic _ (downBasic L)
  obtain ⟨s,hs⟩ := ((splitHas ht).conj net).conj down
  rintro ⟨z,hz⟩
  obtain ⟨w,hw,hx,hy⟩ := hl s ⟨z,(hs z).mpr hz⟩
  obtain ⟨⟨bad,hn⟩,hd⟩ := (hs w).mp hw
  exact bad (hinv w.left w.right (branchIso hn hd hx hy))

end OMA.S_mo_350778

open OMA.S_mo_350778

theorem OMA.solution : type_of% @OMA.S_mo_350778.main := by
  intro L C hl hc P hi ht A B he
  by_contra hd
  exact exclude hl hi ht (separate he hd hc ht)
