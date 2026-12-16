import OMAStatements.S_mo_348927
import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.Choose
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Max

/-!
The first part of the proof develops finite oracle use, a uniform
enumeration with finite evidence, and effective search and decoding.
This lets us preserve the absence of computable bounds while coding
an arbitrary real relative to an upper bound for a countable seed.
Recursion over all pairs of reals then gives a bad family.

In the other direction, make a sequence of finite tables on binary
paths. At every fixed resolution we diagonalize simultaneously for
all tuples of paths distinguishable at that resolution. Distinct
paths can then label all countably infinite subsets of a small family.

Finally we verify the dense-set hypothesis under CH and the covering
hypothesis for either of the first two uncountable cardinalities.
-/

namespace OMA.S_mo_348927

variable {A B : Set Tape} {f : Tape}

def InRows (L : List Tape) (A : Set Tape) : Prop := ∀ x ∈ L, x ∈ A

def rows (L : List Tape) : Set Tape := {x | x ∈ L}

theorem Reads.subst (h : Reads A f) (k : ∀ x ∈ A, Reads B x) : Reads B f := by
  apply Nat.RecursiveIn.subst h
  rintro _ ⟨x,hx,rfl⟩
  exact k x hx

theorem readMem (h : f ∈ A) : Reads A f := .oracle _ ⟨_,h,rfl⟩

theorem Reads.mono (h : Reads A f) (hs : A ⊆ B) : Reads B f :=
  h.subst fun _ hx => readMem (hs hx)

theorem first (x : Tape) (L : List Tape) : x ∈ rows (x::L) := List.mem_cons_self

theorem rowsTail (x : Tape) (L : List Tape) : rows L ⊆ rows (x::L) :=
  fun _ h => List.mem_cons_of_mem _ h

theorem Reads.single {g : Tape} (hg : Reads {f} g) (hf : Reads A f) : Reads A g := by
  apply hg.subst
  intro x hx
  rwa [Set.mem_singleton_iff.mp hx]

def Uses (A : Set Tape) (g : ℕ →. ℕ) : Prop := Nat.RecursiveIn (liftTape '' A) g

theorem Uses.mono {g} (h : Uses A g) (hs : A ⊆ B) : Uses B g :=
  Nat.RecursiveIn.subst h fun x hx => .oracle x (Set.image_mono hs hx)

theorem usesMerge {g h : ℕ →. ℕ} {L K : List Tape} (hg : Uses (rows L) g)
    (hh : Uses (rows K) h) : Uses (rows (L++K)) g ∧ Uses (rows (L++K)) h :=
  ⟨hg.mono (fun _ hx => List.mem_append.mpr (Or.inl hx)),
   hh.mono (fun _ hx => List.mem_append.mpr (Or.inr hx))⟩

theorem appendIn {L K : List Tape} (hl : InRows L A) (hk : InRows K A) : InRows (L++K) A :=
  fun x hx => (List.mem_append.mp hx).elim (hl x) (hk x)

/-- Even a computation with a set of oracles has finite support. -/
theorem finiteUse {g : ℕ →. ℕ} (h : Uses A g) :
    ∃ L, InRows L A ∧ Uses (rows L) g := by
  unfold Uses at h
  induction h with
  | zero => exact ⟨[],by simp [InRows],Nat.RecursiveIn.zero⟩
  | succ => exact ⟨[],by simp [InRows],Nat.RecursiveIn.succ⟩
  | left => exact ⟨[],by simp [InRows],Nat.RecursiveIn.left⟩
  | right => exact ⟨[],by simp [InRows],Nat.RecursiveIn.right⟩
  | oracle g hg =>
    obtain ⟨x,hx,rfl⟩ := hg
    exact ⟨[x],by simpa [InRows],Nat.RecursiveIn.oracle _ ⟨x,first _ _,rfl⟩⟩
  | pair _ _ ih jh =>
    obtain ⟨L,hl,fl⟩ := ih
    obtain ⟨K,hk,fk⟩ := jh
    obtain ⟨u,v⟩ := usesMerge fl fk
    exact ⟨L++K,appendIn hl hk,Nat.RecursiveIn.pair u v⟩
  | comp _ _ ih jh =>
    obtain ⟨L,hl,fl⟩ := ih
    obtain ⟨K,hk,fk⟩ := jh
    obtain ⟨u,v⟩ := usesMerge fl fk
    exact ⟨L++K,appendIn hl hk,Nat.RecursiveIn.comp u v⟩
  | prec _ _ ih jh =>
    obtain ⟨L,hl,fl⟩ := ih
    obtain ⟨K,hk,fk⟩ := jh
    obtain ⟨u,v⟩ := usesMerge fl fk
    exact ⟨L++K,appendIn hl hk,Nat.RecursiveIn.prec u v⟩
  | rfind _ ih =>
    obtain ⟨L,hl,fl⟩ := ih
    exact ⟨L,hl,Nat.RecursiveIn.rfind fl⟩

variable {α : Type}

@[simp] theorem segLength (s : ℕ → α) (n) : (seg s n).length = n :=
  List.length_ofFn

@[simp] theorem segGet (s : ℕ → α) (n i) (hi : i < (seg s n).length) :
    (seg s n)[i] = s i := List.getElem_ofFn hi

theorem segSucc (s : ℕ → α) (n) : seg s (n+1) = seg s n ++ [s n] := by
  unfold seg
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem segEq {s t : ℕ → α} {n} (h : ∀ i, i < n → s i = t i) : seg s n = seg t n :=
  List.ext_getElem (by simp) (fun i hi _ => by simpa using h i (by simpa using hi))

def Ext (p : List α) (s : ℕ → α) : Prop := ∀ i, ∀ hi : i < p.length, s i = p[i]

theorem extSeg (s : ℕ → α) (n) : Ext (seg s n) s := fun _ _ => (segGet _ _ _ _).symm

theorem Ext.ofPrefix {p q : List α} {s} (h : Ext q s) (hp : p <+: q) : Ext p s :=
  fun i hi => (h i (hi.trans_le hp.length_le)).trans (hp.getElem hi).symm

theorem Ext.take {p : List α} {s} (h : Ext p s) {n} (hn : n ≤ p.length) :
    seg s n = p.take n := by
  apply List.ext_getElem (by simp [Nat.min_eq_left hn])
  intro i hi hi'
  rw [segGet,List.getElem_take]
  exact h i (lt_of_lt_of_le (by simpa using hi) hn)

end OMA.S_mo_348927

namespace OMA.S_mo_348927

/-- A simulation from an oracle prefix is always sound and, on halting,
returns the true answer on all sufficiently long prefixes. -/
def Approx {α : Type} (x : Part α) (s : ℕ → Part α) : Prop :=
  (∀ t a, a ∈ s t → a ∈ x) ∧ (∀ a ∈ x, ∃ N, ∀ t ≥ N, a ∈ s t)

variable {α β : Type}

theorem Approx.const (x : Part α) : Approx x (fun _ => x) :=
  ⟨fun _ _ h => h,fun _ h => ⟨0,fun _ _ => h⟩⟩

theorem Approx.bind {a : Part α} {s : ℕ → Part α} {f : α → Part β}
    {g : ℕ → α → Part β} (ha : Approx a s) (hf : ∀ x, Approx (f x) (fun n => g n x)) :
    Approx (a.bind f) (fun n => (s n).bind (g n)) := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,h⟩ := Part.mem_bind_iff.mp hy
    exact Part.mem_bind (ha.1 n _ hx) ((hf x).1 n _ h)
  · intro y hy
    obtain ⟨x,hx,h⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨k,hk⟩ := ha.2 x hx
    obtain ⟨l,hl⟩ := (hf x).2 y h
    exact ⟨max k l,fun n hn => Part.mem_bind (hk n (le_of_max_le_left hn))
      (hl n (le_of_max_le_right hn))⟩

theorem Approx.map {a : Part α} {s : ℕ → Part α} (h : Approx a s) (f : α → β) :
    Approx (a.map f) (fun n => (s n).map f) := by
  constructor
  · intro n y hy
    obtain ⟨x,hx,rfl⟩ := (Part.mem_map_iff _).mp hy
    exact Part.mem_map _ (h.1 n x hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (Part.mem_map_iff _).mp hy
    obtain ⟨k,hk⟩ := h.2 _ hx
    exact ⟨k,fun n hn => Part.mem_map _ (hk n hn)⟩

theorem Approx.pair {a b : Part ℕ} {s t : ℕ → Part ℕ} (h : Approx a s) (k : Approx b t) :
    Approx (Nat.pair <$> a <*> b) (fun n => Nat.pair <$> s n <*> t n) := by
  have eq (x y : Part ℕ) : (Nat.pair <$> x <*> y) = x.bind (fun v => y.map (Nat.pair v)) := by
    simp [Seq.seq]
  simp only [eq]
  exact h.bind (fun v => k.map (Nat.pair v))

theorem Approx.find {p : ℕ → Part Bool} {q : ℕ → ℕ → Part Bool}
    (h : ∀ x, Approx (p x) (fun n => q n x)) :
    Approx (Nat.rfind p) (fun n => Nat.rfind (q n)) := by
  constructor
  · intro n a ha
    obtain ⟨ha,hb⟩ := Nat.mem_rfind.mp ha
    exact Nat.mem_rfind.mpr ⟨(h a).1 n _ ha,fun {m} hm => (h m).1 n _ (hb hm)⟩
  · intro a ha
    obtain ⟨ha,hb⟩ := Nat.mem_rfind.mp ha
    obtain ⟨k,hk⟩ := (h a).2 _ ha
    have below (b) (le : b ≤ a) : ∃ l, ∀ n ≥ l, ∀ m < b, false ∈ q n m := by
      induction b with
      | zero => exact ⟨0,by simp⟩
      | succ b ih =>
        obtain ⟨l,hl⟩ := ih (Nat.le_of_succ_le le)
        obtain ⟨r,hr⟩ := (h b).2 _ (hb le)
        refine ⟨max l r,?_⟩
        intro n hn m hm
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | lt
        · exact hr _ (le_of_max_le_right hn)
        · exact hl _ (le_of_max_le_left hn) m lt
    obtain ⟨l,hl⟩ := below a le_rfl
    exact ⟨max k l,fun n hn => Nat.mem_rfind.mpr
      ⟨hk _ (le_of_max_le_left hn),fun {m} hm => hl _ (le_of_max_le_right hn) m hm⟩⟩

abbrev Prefixes := List (List ℕ)

def cut (L : List Tape) (l : ℕ) : Prefixes := L.map fun x => seg x l

def Simulation (L : List Tape) (f : ℕ →. ℕ) : Prop :=
  ∃ g : Prefixes → ℕ →. ℕ, Partrec₂ g ∧ ∀ n, Approx (f n) (fun s => g (cut L s) n)

end OMA.S_mo_348927

namespace OMA.S_mo_348927
open Encodable Nat.Partrec

variable {L : List Tape} {f h : ℕ →. ℕ}

theorem Simulation.constant (hf : Partrec f) : Simulation L f :=
  ⟨fun _ n => f n, hf.comp Computable.snd,fun _ => Approx.const _⟩

theorem Simulation.oracle {x : Tape} (hx : x ∈ L) : Simulation L (liftTape x) := by
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
  let g : Prefixes → ℕ →. ℕ := fun p n => ↑((p.getD j [])[n]?)
  have hg : Partrec₂ g := Computable.ofOption
    ((Primrec.list_getElem?.comp ((Primrec.list_getD []).comp Primrec.fst (Primrec.const j))
      Primrec.snd).to_comp)
  refine ⟨g,hg,?_⟩
  intro n
  have eq (t) : g (cut L t) n = ↑((seg x t)[n]?) := by
    simp [g,cut,List.getD,hj]
  constructor
  · intro t m hm
    change m ∈ g (cut L t) n at hm
    rw [eq,Part.mem_coe] at hm
    obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp hm
    exact Part.mem_some_iff.mpr (e.symm.trans (segGet _ _ _ h))
  · intro m hm
    have e : m = x n := Part.mem_some_iff.mp hm
    refine ⟨n+1,?_⟩
    intro t ht
    change m ∈ g (cut L t) n
    rw [eq,Part.mem_coe]
    exact List.getElem?_eq_some_iff.mpr ⟨by simpa using ht,by simp [e]⟩

theorem Simulation.pair (hf : Simulation L f) (hh : Simulation L h) :
    Simulation L (fun n => Nat.pair <$> f n <*> h n) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hh⟩ := hh
  refine ⟨fun p n => Nat.pair <$> a p n <*> b p n,?_,fun n => (hf n).pair (hh n)⟩
  have eq (p n) : (Nat.pair <$> a p n <*> b p n) =
      (a p n).bind (fun x => (b p n).map (Nat.pair x)) := by simp [Seq.seq]
  simp only [eq]
  apply Partrec.bind (ha.comp Computable.fst Computable.snd)
  apply Partrec.map (hb.comp (Computable.fst.comp Computable.fst)
    (Computable.snd.comp Computable.fst))
  exact Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd

theorem Simulation.comp (hf : Simulation L f) (hh : Simulation L h) :
    Simulation L (fun n => (h n).bind f) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hh⟩ := hh
  exact ⟨fun p n => (b p n).bind (a p),
    (hb.comp Computable.fst Computable.snd).bind
      (ha.comp (Computable.fst.comp Computable.fst) Computable.snd),
    fun n => (hh n).bind hf⟩

def iterate (a b : ℕ →. ℕ) (p n : ℕ) : Part ℕ :=
  Nat.rec (a p) (fun j y => y.bind fun i => b (Nat.pair p (Nat.pair j i))) n

theorem Simulation.prec (hf : Simulation L f) (hh : Simulation L h) :
    Simulation L (fun p => iterate f h p.unpair.1 p.unpair.2) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hh⟩ := hh
  refine ⟨fun q p => iterate (a q) (b q) p.unpair.1 p.unpair.2,?_,?_⟩
  · let fst : Prefixes × ℕ → ℕ := fun u => u.2.unpair.1
    have c : Computable fst := Computable.fst.comp (Computable.unpair.comp Computable.snd)
    apply Partrec.nat_rec (h := fun u : Prefixes × ℕ => fun v : ℕ × ℕ =>
      b u.1 (Nat.pair (fst u) (Nat.pair v.1 v.2)))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
      (ha.comp Computable.fst c)
    exact hb.comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp (c.comp Computable.fst)
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.snd)))
  · intro p
    change Approx (iterate f h p.unpair.1 p.unpair.2)
      (fun s => iterate (a (cut L s)) (b (cut L s)) p.unpair.1 p.unpair.2)
    induction p.unpair.2 with
    | zero => exact hf _
    | succ j ih => exact ih.bind (fun v => hh (Nat.pair p.unpair.1 (Nat.pair j v)))

theorem Simulation.find (hf : Simulation L f) : Simulation L (fun n =>
    Nat.rfind fun i => (fun m => decide (m = 0)) <$> f (Nat.pair n i)) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨fun q n => Nat.rfind fun i =>
    (fun m => decide (m = 0)) <$> a q (Nat.pair n i),?_,?_⟩
  · apply Partrec.rfind
    apply Partrec.map (ha.comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))
    exact (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide.to_comp
  · intro n
    exact Approx.find (fun x => (hf (Nat.pair n x)).map _)

theorem simulate (h : Uses (rows L) f) : Simulation L f := by
  unfold Uses at h
  induction h with
  | zero => exact .constant (Partrec.nat_iff.mpr .zero)
  | succ => exact .constant (Partrec.nat_iff.mpr .succ)
  | left => exact .constant (Partrec.nat_iff.mpr .left)
  | right => exact .constant (Partrec.nat_iff.mpr .right)
  | oracle g hg =>
    obtain ⟨x,hx,rfl⟩ := hg
    exact .oracle hx
  | pair _ _ ih jh => exact ih.pair jh
  | comp _ _ ih jh => exact ih.comp jh
  | prec _ _ ih jh => exact ih.prec jh
  | rfind _ ih => exact ih.find

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Encodable Denumerable Nat.Partrec

def trial (e n t : ℕ) (P : Prefixes) : Option ℕ :=
  Code.evaln t (ofNat Code e) (encode (P,n))

def Outputs (e : ℕ) (L : List Tape) (n m : ℕ) : Prop :=
  ∃ l t, trial e n t (cut L l) = some m

def Represents (e : ℕ) (L : List Tape) (x : Tape) : Prop :=
  ∀ n m, Outputs e L n m ↔ m = x n

theorem Outputs.transfer {e L n m} (h : Outputs e L n m) :
    ∃ l, ∀ K, cut L l = cut K l → Outputs e K n m := by
  obtain ⟨l,t,ht⟩ := h
  exact ⟨l,fun _ he => ⟨l,t,he ▸ ht⟩⟩

theorem program {L : List Tape} {x : Tape} (hx : Reads (rows L) x) :
    ∃ e, Represents e L x := by
  obtain ⟨g,hg,h⟩ := simulate (L := L) (f := liftTape x) hx
  unfold Partrec₂ Partrec at hg
  obtain ⟨c,hc⟩ := Code.exists_code.mp hg
  have eq (P n m) : (∃ t, trial (encode c) n t P = some m) ↔ m ∈ g P n := by
    unfold trial
    rw [ofNat_encode]
    change (∃ t, m ∈ Code.evaln t c (encode (P,n))) ↔ _
    rw [← Code.evaln_complete,hc]
    simp
  refine ⟨encode c,?_⟩
  intro n m
  constructor
  · rintro ⟨l,ht⟩
    exact Part.mem_some_iff.mp ((h n).1 l m ((eq _ _ _).mp ht))
  · rintro rfl
    obtain ⟨s,hs⟩ := (h n).2 _ (Part.mem_some _)
    exact ⟨s,(eq _ _ _).mpr (hs s le_rfl)⟩

theorem singleProgram {x z : Tape} (h : Reads {z} x) : ∃ e, Represents e [z] x :=
  program (L := [z]) (h.mono fun a ha => by
    rw [Set.mem_singleton_iff.mp ha]
    exact first _ _)

theorem Represents.unique {e L x y} (hx : Represents e L x) (hy : Represents e L y) : x = y :=
  funext fun n => (hy n _).mp ((hx n _).mpr rfl)

theorem lowerCone (z : Tape) : {x | Reads {z} x}.Countable := by
  let A := {x | Reads {z} x}
  have ex (x : A) : ∃ e, Represents e [z] x.val := singleProgram x.property
  choose f hf using ex
  exact Set.countable_iff_exists_injective.mpr ⟨f,fun x y h =>
    Subtype.ext ((hf x).unique (h.symm ▸ hf y))⟩

end OMA.S_mo_348927

namespace OMA.S_mo_348927
open Encodable

variable {A : Set Tape} {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

def Calc (A : Set Tape) (f : ℕ → α) : Prop := Reads A fun n => encode (f n)

theorem Calc.congr {f g : ℕ → α} (hf : Calc A f) (e : ∀ n, f n = g n) : Calc A g :=
  funext e ▸ hf

theorem Calc.mono {f : ℕ → α} {B : Set Tape} (hf : Calc A f) (hs : A ⊆ B) : Calc B f :=
  Reads.mono hf hs

theorem Calc.prim {f : ℕ → α} (hf : Primrec f) : Calc A f :=
  (Partrec.nat_iff.mp ((Primrec.encode_iff.mpr hf).to_comp.partrec)).recursiveIn

theorem Calc.const (c : α) : Calc A (fun _ => c) := Calc.prim (Primrec.const _)

theorem Calc.ident : Calc A (fun n => n) := Calc.prim Primrec.id

theorem Calc.map {f : ℕ → α} (hf : Calc A f) {g : α → β} (hg : Primrec g) :
    Calc A (fun n => g (f n)) := by
  have hc := hg.to_comp.partrec
  unfold Partrec at hc
  have e := Nat.RecursiveIn.comp (O := liftTape '' A) hc.recursiveIn hf
  apply Nat.RecursiveIn.of_eq_tot e
  intro n
  simp [liftTape,encodek]

theorem Calc.pair {f : ℕ → α} {g : ℕ → β} (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => (f n,g n)) := by
  apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.pair hf hg)
  intro n
  simp [liftTape,Seq.seq]

theorem Calc.map₂ {f : ℕ → α} {g : ℕ → β} (hf : Calc A f) (hg : Calc A g)
    {k : α → β → γ} (hk : Primrec₂ k) : Calc A (fun n => k (f n) (g n)) :=
  (hf.pair hg).map hk

theorem Calc.left {f : ℕ → α × β} (hf : Calc A f) : Calc A (fun n => (f n).1) :=
  hf.map Primrec.fst

theorem Calc.right {f : ℕ → α × β} (hf : Calc A f) : Calc A (fun n => (f n).2) :=
  hf.map Primrec.snd

theorem Calc.comp {f : ℕ → α} {g : ℕ → ℕ} (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => f (g n)) := by
  apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.comp hf hg)
  intro n
  exact Part.mem_bind (Part.mem_some _) (Part.mem_some _)

theorem Calc.query {x : Tape} (hx : x ∈ A) {f : ℕ → ℕ} (hf : Calc A f) :
    Calc A (fun n => x (f n)) := (show Calc A x from readMem hx).comp hf

theorem Calc.add {f g : ℕ → ℕ} (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => f n + g n) := hf.map₂ hg Primrec.nat_add

theorem Calc.append {f g : ℕ → List α} (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => f n ++ g n) := hf.map₂ hg Primrec.list_append

theorem Calc.cons {f : ℕ → α} {g : ℕ → List α} (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => f n :: g n) := hf.map₂ hg Primrec.list_cons

theorem Calc.pairN {f g : ℕ → ℕ} (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => Nat.pair (f n) (g n)) := hf.map₂ hg Primrec₂.natPair

theorem Calc.fst : Calc A (fun n => n.unpair.1) := (Calc.prim Primrec.unpair).left
theorem Calc.snd : Calc A (fun n => n.unpair.2) := (Calc.prim Primrec.unpair).right

/-- Ordinary iteration with a possibly partial step. -/
theorem recStep {f : Tape} {g : ℕ →. ℕ} (hg : Uses A g)
    (hs : ∀ n, f (n+1) ∈ g (Nat.pair n (f n))) : Reads A f := by
  have h₀ : Reads A (fun _ => f 0) := Calc.const (f 0)
  have hh := Nat.RecursiveIn.prec h₀ (Nat.RecursiveIn.comp hg .right)
  have hin : Reads A (fun n => Nat.pair 0 n) := (Calc.const _).pairN Calc.ident
  apply Nat.RecursiveIn.of_eq_tot (hh.comp hin)
  intro n
  simp only [liftTape, Part.bind_eq_bind,Part.bind_some,Nat.unpair_pair]
  induction n with
  | zero => exact Part.mem_some _
  | succ n ih => exact Part.mem_bind ih (Part.mem_bind (Part.mem_coe.mpr rfl) (hs n))

theorem Calc.recoded {f : ℕ → α} {g : ℕ → ℕ} (hg : Calc A g)
    (hs : ∀ n, encode (f (n+1)) = g (Nat.pair n (encode (f n)))) : Calc A f :=
  recStep (f := fun n => encode (f n)) (g := liftTape g) hg
    (fun n => Part.mem_some_iff.mpr (hs n))

theorem Calc.initialPart {x : Tape} (hx : x ∈ A) : Calc A (fun n => seg x n) := by
  let f (i : ℕ) := (decode (α := List ℕ) i.unpair.2).getD []
  have hf : Calc A f :=
    (Calc.snd.map Primrec.decode).map₂ (Calc.const []) Primrec.option_getD
  have hc := (hf.append ((Calc.query hx Calc.fst).cons (Calc.const []))).map Primrec.encode
  apply Calc.recoded hc
  intro n
  simp [f,segSucc]

theorem Calc.cut {L : List Tape} (hL : InRows L A) {f} (hf : Calc A f) :
    Calc A (fun n => OMA.S_mo_348927.cut L (f n)) := by
  induction L with
  | nil => exact Calc.const []
  | cons x L ih =>
    exact ((Calc.initialPart (hL x (by simp))).comp hf).cons
      (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))

end OMA.S_mo_348927

namespace OMA.S_mo_348927
open Encodable Denumerable Nat.Partrec

variable {A : Set Tape}

def seek (p : ℕ → Bool) (a : ℕ) : Part ℕ :=
  Nat.rfind fun i => Part.some (p (Nat.pair a i))

theorem seekWorks {p : ℕ → Bool} {a} (h : ∃ i, p (Nat.pair a i) = true) :
    ∃ t ∈ seek p a, p (Nat.pair a t) = true := by
  obtain ⟨i,hi⟩ := h
  have dom : (seek p a).Dom :=
    Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr hi.symm,fun _ => trivial⟩
  exact ⟨_,Part.get_mem dom,(Part.mem_some_iff.mp (Nat.rfind_spec
    (p := fun i => Part.some (p (Nat.pair a i))) (Part.get_mem dom))).symm⟩

theorem runSeek {p : ℕ → Bool} (hp : Calc A p) : Uses A (seek p) := by
  have r : Calc A (fun n => if p n then 0 else (1 : ℕ)) :=
    hp.map (g := fun b => if b then 0 else 1) (Primrec.ite
      (Primrec.eq.comp Primrec.id (Primrec.const true)) (Primrec.const 0) (Primrec.const 1))
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.rfind r)
  intro a
  unfold seek
  apply congrArg Nat.rfind
  funext i
  change (Part.some (if p (Nat.pair a i) then 0 else (1 : ℕ))).map
    (fun m => decide (m = 0)) = _
  cases p (Nat.pair a i) <;> rfl

theorem findTotal {p : ℕ → Bool} (hp : Calc A p)
    (h : ∀ a, ∃ i, p (Nat.pair a i) = true) :
    ∃ t : Tape, Reads A t ∧ ∀ a, p (Nat.pair a (t a)) = true := by
  choose t ht ht' using fun a => seekWorks (h a)
  exact ⟨t,(runSeek hp).of_eq_tot ht,ht'⟩

theorem Calc.trial {e n t P} (he : Calc A e) (hn : Calc A n)
    (ht : Calc A t) (hP : Calc A P) :
    Calc A (fun i => OMA.S_mo_348927.trial (e i) (n i) (t i) (P i)) :=
  ((ht.pair (he.map (Primrec.ofNat Code))).pair ((hP.pair hn).map Primrec.encode)).map
    Code.primrec_evaln

theorem Calc.unpair {f} (hf : Calc A f) : Calc A (fun n => Nat.unpair (f n)) :=
  hf.map Primrec.unpair

theorem Calc.get {f : ℕ → Option ℕ} (hf : Calc A f) :
    Calc A (fun n => (f n).getD 0) := hf.map₂ (Calc.const 0) Primrec.option_getD

/-- Search for a successful finite simulation of the given oracle program.
This operator can be partial, since the index itself is read from the code. -/
theorem universal {z : Tape} (hz : z ∈ A) :
    ∃ u : ℕ →. ℕ, Uses A u ∧ ∀ e b, Represents e [z] b →
      ∀ n, b n ∈ u (Nat.pair e n) := by
  let test : ℕ → Option ℕ := fun a =>
    trial a.unpair.1.unpair.1 a.unpair.1.unpair.2 a.unpair.2.unpair.2
      (cut [z] a.unpair.2.unpair.1)
  have ct : Calc A test := Calc.trial Calc.fst.unpair.left Calc.fst.unpair.right
    Calc.snd.unpair.right (Calc.cut (L := [z]) (by simpa [InRows]) Calc.snd.unpair.left)
  let p : ℕ → Bool := fun a => (test a).isSome
  have hs := runSeek (p := p) (ct.map Primrec.option_isSome)
  let key : ℕ →. ℕ := fun a => Nat.pair <$> Part.some a <*> seek p a
  have hk : Uses A key := Nat.RecursiveIn.pair (show Calc A (fun n => n) from Calc.ident) hs
  let out := liftTape (fun a => (test a).getD 0)
  refine ⟨fun a => (key a).bind out,Nat.RecursiveIn.comp ct.get hk,?_⟩
  intro e b he n
  obtain ⟨l,t,ht⟩ := (he n _).mpr rfl
  have ok : p (Nat.pair (Nat.pair e n) (Nat.pair l t)) = true := by simp [p,test,ht]
  obtain ⟨i,hi,hp⟩ := seekWorks (p := p) (a := Nat.pair e n) ⟨_,ok⟩
  have hval : test (Nat.pair (Nat.pair e n) i) = some (b n) := by
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp hp
    rw [hm]
    congr 1
    exact (he n m).mp ⟨i.unpair.1,i.unpair.2,by simpa [test] using hm⟩
  have hk' : Nat.pair (Nat.pair e n) i ∈ key (Nat.pair e n) := by
    unfold key
    rw [Part.eq_some_iff.mpr hi]
    simp [Seq.seq]
  exact Part.mem_bind hk' (by simp [out,liftTape,hval])

end OMA.S_mo_348927

namespace OMA.S_mo_348927

variable {A : Set Tape}

theorem partialPair {f g} (hf : Uses A f) (hg : Uses A g) :
    Uses A (fun n => (f n).bind (fun x => (g n).map (Nat.pair x))) := by
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.pair hf hg)
  intro n
  simp [Seq.seq]

def Layout (z r y p : Tape) : Prop := ∀ n,
  (∃ b, Represents (r (p n+1)) [z] b ∧ p (n+1) = p n + b (r (p n+2)) + 4) ∧
    y n = r (p (n+1)-1)

/-- Read the program number and argument at each block, and run the
program on z to find the start of the following block. -/
theorem decode {z r y p} (h : Layout z r y p) (hr : r ∈ A) (hz : z ∈ A) :
    Reads A y := by
  obtain ⟨u,hu,correct⟩ := universal hz
  let key : Tape := fun n => Nat.pair (r (n.unpair.2+1)) (r (n.unpair.2+2))
  have ck : Calc A key :=
    (Calc.query hr (Calc.snd.add (Calc.const 1))).pairN
      (Calc.query hr (Calc.snd.add (Calc.const 2)))
  let post : Tape := fun n => n.unpair.1+n.unpair.2+4
  have hp : Calc A post := (Calc.fst.add Calc.snd).add (Calc.const 4)
  let q : ℕ →. ℕ := fun n => u (key n)
  have hq : Uses A q := by
    apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hu ck)
    intro n
    exact Part.bind_some _ _
  have cc := partialPair (f := liftTape fun n => n.unpair.2) Calc.snd hq
  have program := Nat.RecursiveIn.comp (f := liftTape post) hp cc
  have cp : Calc A p := by
    apply recStep (f := p) program
    intro n
    obtain ⟨b,hb,he⟩ := (h n).1
    have val : q (Nat.pair n (p n)) = Part.some (b (r (p n+2))) := by
      unfold q key
      rw [Nat.unpair_pair]
      exact Part.eq_some_iff.mpr (correct _ _ hb _)
    simp [liftTape,val,he]
    apply Part.mem_bind (Part.mem_some _)
    simp [liftTape,post]
  have cm := Calc.query hr ((cp.comp (Calc.ident.add (Calc.const 1))).map₂
    (Calc.const 1) Primrec.nat_sub)
  exact Calc.congr cm fun n => (h n).2.symm

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Encodable

def Free (x : Tape) (A : Set Tape) : Prop :=
  ∀ g, Reads A g → ∃ n, g n < x n

def HI (X : Set Tape) : Prop := ∀ x ∈ X, Free x (X \ {x})

theorem Free.mono {x A B} (h : Free x B) (hs : A ⊆ B) : Free x A :=
  fun _ hg => h _ (hg.mono hs)

theorem Free.avoid {x A} (h : Free x A) : ¬ Reads A x := by
  intro he
  obtain ⟨n,hn⟩ := h x he
  exact lt_irrefl _ hn

theorem HI.independent {X} (h : HI X) : Independent X := fun _ hx => (h _ hx).avoid

/-- A trial on the special oracle extended by a guessed finite tail.
The search parameter specifies a prefix length, a time bound, and the tail. -/
def tail (k : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) k.unpair.2).getD []

def query (e : ℕ) (L : List Tape) (p : List ℕ) (n k : ℕ) : Option ℕ :=
  let l := k.unpair.1.unpair.1
  let q := p ++ tail k
  if l ≤ q.length then trial e n k.unpair.1.unpair.2 (q.take l :: cut L l) else none

theorem querySound {e L p n k m} (h : query e L p n k = some m) {r : Tape}
    (hr : Ext (p ++ tail k) r) : Outputs e (r::L) n m := by
  simp only [query] at h
  split at h
  next hl =>
    refine ⟨k.unpair.1.unpair.1,k.unpair.1.unpair.2,?_⟩
    exact (show trial e n k.unpair.1.unpair.2 (cut (r::L) k.unpair.1.unpair.1) =
      some m by rw [show cut (r::L) k.unpair.1.unpair.1 =
        seg r k.unpair.1.unpair.1 :: cut L k.unpair.1.unpair.1 from rfl,hr.take hl]; exact h)
  next => contradiction

theorem queryComplete {p : List ℕ} {r : Tape} (hr : Ext p r) {e L n m}
    (h : Outputs e (r::L) n m) : ∃ k, query e L p n k = some m := by
  obtain ⟨l,t,ht⟩ := h
  let a := max l p.length
  have hp : p <+: seg r a := by
    rw [List.prefix_iff_eq_take]
    exact List.ext_getElem (by simp [a]) (fun i hi _ => by
      rw [List.getElem_take,segGet,hr i hi])
  obtain ⟨v,hv⟩ := hp
  have htake : (seg r a).take l = seg r l := ((extSeg r a).take
    (show l ≤ (seg r a).length by simp [a])).symm
  refine ⟨Nat.pair (Nat.pair l t) (encode v),?_⟩
  simp only [query, Nat.unpair_pair,tail,encodek,Option.getD_some,hv,segLength]
  rw [if_pos (le_max_left l p.length),htake]
  exact ht

variable {A : Set Tape}

theorem Calc.tail {f : Tape} (h : Calc A f) :
    Calc A (fun n => OMA.S_mo_348927.tail (f n)) :=
  (h.unpair.right.map Primrec.decode).map₂ (Calc.const []) Primrec.option_getD

theorem Calc.ifTrue {α : Type} [Primcodable α] {c : ℕ → Bool} {f g : ℕ → α}
    (hc : Calc A c) (hf : Calc A f) (hg : Calc A g) :
    Calc A (fun n => cond (c n) (f n) (g n)) :=
  (hc.pair (hf.pair hg)).map
    (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem evalQuery {L} (hl : InRows L A) (e : ℕ) {p n k} (hp : Calc A p)
    (hn : Calc A n) (hk : Calc A k) :
    Calc A (fun i => query e L (p i) (n i) (k i)) := by
  have l := hk.unpair.left.unpair.left
  have q := hp.append hk.tail
  have test := l.map₂ (q.map Primrec.list_length) Primrec.nat_le.decide
  have data := (l.map₂ q Primrec.list_take).cons (Calc.cut hl l)
  have out := Calc.trial (Calc.const e) hn hk.unpair.left.unpair.right data
  apply (test.ifTrue out (Calc.const none)).congr
  intro i
  simp [query,Bool.cond_decide]

end OMA.S_mo_348927

namespace OMA.S_mo_348927

/-- No total output represented by this machine above p can dominate x. -/
def Escape (e : ℕ) (L : List Tape) (x : Tape) (p : List ℕ) : Prop :=
  ∀ r, Ext p r → ∀ g, Represents e (r::L) g → ∃ n, g n < x n

def Possible (e : ℕ) (L : List Tape) (p : List ℕ) : Prop :=
  ∀ n, ∃ k, (query e L p n k).isSome = true

variable {e : ℕ} {L : List Tape} {p : List ℕ} {x : Tape}

theorem escapePartial (h : ¬ Possible e L p) : Escape e L x p := by
  intro r hr g hg
  exfalso
  apply h
  intro n
  obtain ⟨k,hk⟩ := queryComplete hr ((hg n _).mpr rfl)
  exact ⟨k,by simp [hk]⟩

theorem escapeHit {n k} (h : (query e L p n k).isSome = true)
    (lt : (query e L p n k).getD 0 < x n) : Escape e L x (p ++ tail k) := by
  intro r hr g hg
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  have eq := (hg n m).mp (querySound hm hr)
  exact ⟨n,by simpa [hm,eq] using lt⟩

/-- Find a winning finite extension by ordinary relative search.
The search for an output at a given input uses only the old rows. -/
theorem hitPossible (hx : Free x (rows L)) (h : Possible e L p) :
    ∃ n k, (query e L p n k).isSome = true ∧ (query e L p n k).getD 0 < x n := by
  let check (a : ℕ) := (query e L p a.unpair.1 a.unpair.2).isSome
  have hc : Calc (rows L) check :=
    (evalQuery (L := L) (fun _ hx => hx) e (Calc.const p) Calc.fst Calc.snd).map
      Primrec.option_isSome
  obtain ⟨k,hk,good⟩ := findTotal hc (by simpa [check,Possible] using h)
  have ck : Calc (rows L) k := hk
  have val := (evalQuery (L := L) (fun _ hx => hx) e (Calc.const p) Calc.ident ck).get
  obtain ⟨n,hn⟩ := hx _ val
  exact ⟨n,k n,by simpa [check] using good n,hn⟩

theorem escapePlain (hx : Free x (rows L)) (e : ℕ) (p : List ℕ) :
    ∃ v, Escape e L x (p ++ v) := by
  by_cases h : Possible e L p
  · obtain ⟨n,k,hk,lt⟩ := hitPossible hx h
    exact ⟨tail k,escapeHit hk lt⟩
  · exact ⟨[],by simpa using (escapePartial (x := x) h)⟩

/-- A header names a function b and an argument t. We must now fit
the diagonalization inside b(t) free slots. If no header permits
forcing divergence, the needed length is computable from x and L. -/
theorem shortEscape (hx : Free x (rows L)) {b : Tape} (hb : Free b (insert x (rows L)))
    {P : ℕ → List ℕ} (hc : Calc (insert x (rows L)) P) (e : ℕ) :
    ∃ t v, v.length ≤ b t ∧ Escape e L x (P t ++ v) := by
  by_cases h : ∀ t, Possible e L (P t)
  · let check (a : ℕ) :=
      let t := a.unpair.1
      let n := a.unpair.2.unpair.1
      let k := a.unpair.2.unpair.2
      let r := query e L (P t) n k
      r.isSome && decide (r.getD 0 < x n)
    have hq := evalQuery (L := L) (A := insert x (rows L))
      (fun _ hm => Set.mem_insert_of_mem _ hm) e
      (hc.comp Calc.fst) Calc.snd.unpair.left Calc.snd.unpair.right
    have ht := hq.get.map₂ (Calc.query (Set.mem_insert x _) Calc.snd.unpair.left)
      Primrec.nat_lt.decide
    have test : Calc (insert x (rows L)) check :=
      (hq.map Primrec.option_isSome).map₂ ht Primrec.and
    have ex (t) : ∃ a, check (Nat.pair t a) = true := by
      obtain ⟨n,k,hk,lt⟩ := hitPossible hx (h t)
      exact ⟨Nat.pair n k,by simp [check,hk,lt]⟩
    obtain ⟨a,ha,good⟩ := findTotal test ex
    have ca : Calc (insert x (rows L)) a := ha
    obtain ⟨t,lt⟩ := hb _ (ca.unpair.right.tail.map Primrec.list_length)
    have ok := good t
    simp [check] at ok
    exact ⟨t,_,lt.le,escapeHit ok.1 ok.2⟩
  · obtain ⟨t,ht⟩ := not_forall.mp h
    exact ⟨t,[],Nat.zero_le _,by simpa using (escapePartial (x := x) ht)⟩

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Cardinal

theorem tapeCard : #Tape = 𝔠 := by
  rw [show Tape = (ℕ → ℕ) from rfl,mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]

theorem large : ℵ₀ < #Tape := by rw [tapeCard]; exact aleph0_lt_continuum

def Small (A : Type) := #A < #Tape

theorem smallCountable (A : Type) [Countable A] : Small A :=
  lt_of_le_of_lt mk_le_aleph0 large

variable {A B : Type}

theorem Small.prod (ha : Small A) (hb : Small B) : Small (A × B) := by
  unfold Small
  rw [mk_prod,lift_id,lift_id]
  exact mul_lt_of_lt large.le ha hb

theorem Small.sum (ha : Small A) (hb : Small B) : Small (A ⊕ B) := by
  unfold Small
  rw [mk_sum,lift_id,lift_id]
  exact add_lt_of_lt large.le ha hb

theorem Small.opt (ha : Small A) : Small (Option A) := by
  unfold Small
  rw [mk_option]
  exact add_lt_of_lt large.le ha (one_le_aleph0.trans_lt large)

theorem Small.list (ha : Small A) : Small (List A) := by
  by_cases h : Nonempty A
  · unfold Small
    rw [mk_list_eq_max_mk_aleph0]
    exact max_lt ha large
  · have : IsEmpty A := ⟨fun x => h ⟨x⟩⟩
    exact smallCountable _

theorem Small.sub (ha : Small A) (p : A → Prop) : Small (Subtype p) :=
  lt_of_le_of_lt (mk_subtype_le p) ha

end OMA.S_mo_348927

namespace OMA.S_mo_348927

variable {A : Type}

def fill (F : ℕ → A → List ℕ) : ℕ → List A → List ℕ
  | _, [] => []
  | n, a::v => F n a ++ fill F (n+1) v

theorem fillLast (F : ℕ → A → List ℕ) (n) (v : List A) (a : A) :
    fill F n (v ++ [a]) = fill F n v ++ F (n+v.length) a := by
  induction v generalizing n with
  | nil => simp [fill]
  | cons x xs ih =>
    rw [List.cons_append,fill,ih,fill,List.append_assoc,List.length_cons]
    rw [show n+1+xs.length = n+(xs.length+1) by omega]

def Joined (F : ℕ → A → List ℕ) (s : ℕ → A) (r : Tape) : Prop :=
  ∀ n, Ext (fill F 0 (seg s n)) r

theorem joinBlocks (F : ℕ → A → List ℕ) (pos : ∀ n a, 0 < (F n a).length)
    (s : ℕ → A) : ∃ r, Joined F s r := by
  let u (n) := fill F 0 (seg s n)
  have step (n) : u (n+1) = u n ++ F n (s n) := by simp [u,segSucc,fillLast]
  have inc (n m) (h : n ≤ m) : u n <+: u m := by
    induction h with
    | refl => exact List.prefix_refl _
    | step _ ih =>
      rw [step]
      exact ih.trans (List.prefix_append _ _)
  have lg (n) : n ≤ (u n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [step,List.length_append]
      exact Nat.add_le_add ih (pos n (s n))
  refine ⟨fun i => (u (i+1))[i]'(lg _),?_⟩
  intro n i hi
  change i < (u n).length at hi
  rcases le_total (i+1) n with hn | hn
  · exact (inc _ _ hn).getElem (lg (i+1))
  · exact ((inc _ _ hn).getElem hi).symm

structure Scheme (X : Set Tape) (A : Type) where
  put : ℕ → A → List ℕ
  pos : ∀ n a, 0 < (put n a).length
  pad : ∀ n m, ∃ a v, put n a = m::v
  avoid : ∀ x ∈ X, ∀ L, InRows L (X \ {x}) → ∀ e n p, ∃ a,
    Escape e L x (p ++ put n a)

theorem firstAfter {p v : List ℕ} {m} {r : Tape} (h : Ext (p ++ m::v) r) :
    r p.length = m := by
  rw [h p.length (by simp),List.getElem_append_right le_rfl]
  simp

/-- Put the new oracle first, and use a finite list of the old ones. -/
theorem front {X : Set Tape} {r g : Tape} (hg : Reads (insert r X) g) :
    ∃ L, InRows L X ∧ ∃ e, Represents e (r::L) g := by
  classical
  obtain ⟨K,hk,h⟩ := finiteUse (g := liftTape g) hg
  let L := K.filter fun x => decide (x ∈ X)
  have inc : rows K ⊆ rows (r::L) := by
    intro x hx
    rcases hk x hx with rfl | h
    · exact first _ _
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
  exact ⟨L,fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2,program (h.mono inc)⟩

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Cardinal
variable {X : Set Tape} {A : Type}

def Tasks (X : Set Tape) := ℕ × List X × Option X

theorem toRows {L : List Tape} (h : InRows L X) :
    ∃ K : List X, K.map Subtype.val = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨v,hv⟩ := ih fun a ha => h _ (List.mem_cons_of_mem _ ha)
    exact ⟨⟨x,h _ (by simp)⟩::v,by rw [List.map_cons,hv]⟩

def task (X : Set Tape) (e : ℕ) (L : List Tape) (o : Option X) (p : List ℕ) : Prop :=
  match o with
  | none => ∀ g, Represents e L g → ∀ r : Tape, Ext p r → ∃ n, g n < r n
  | some x => InRows L (X \ {x.val}) → Escape e L x.val p

theorem taskDense (Q : Scheme X A) (e : ℕ) (L : List Tape) (o : Option X)
    (v : List A) : ∃ w, v <+: w ∧ task X e L o (fill Q.put 0 w) := by
  let p := fill Q.put 0 v
  have step (a) : fill Q.put 0 (v++[a]) = p ++ Q.put v.length a := by
    simp [fillLast,p]
  cases o with
  | none =>
    by_cases h : ∃ g, Represents e L g
    · obtain ⟨g,hg⟩ := h
      obtain ⟨a,t,ht⟩ := Q.pad v.length (g p.length + 1)
      refine ⟨v++[a],List.prefix_append _ _,?_⟩
      rw [step,ht]
      intro f hf r hr
      rw [hf.unique hg]
      exact ⟨p.length,by rw [firstAfter hr]; exact Nat.lt_succ_self _⟩
    · exact ⟨v,List.prefix_refl _,fun g hg => (h ⟨g,hg⟩).elim⟩
  | some x =>
    by_cases h : InRows L (X \ {x.val})
    · obtain ⟨a,ha⟩ := Q.avoid x x.property L h e v.length p
      exact ⟨v++[a],List.prefix_append _ _,fun _ => by rwa [step]⟩
    · exact ⟨v,List.prefix_refl _,fun hh => (h hh).elim⟩

theorem realize [Countable A] [Nonempty A] (gen : Genericity)
    (small : Small X) (Q : Scheme X A) :
    ∃ s r, Joined Q.put s r ∧ r ∉ X ∧ HI (insert r X) := by
  let D (i : Tasks X) (v : List A) :=
    task X i.1 (i.2.1.map Subtype.val) i.2.2 (fill Q.put 0 v)
  have sz : Small (Tasks X) := (smallCountable ℕ).prod (small.list.prod small.opt)
  obtain ⟨s,hs⟩ := gen _ _ sz D (fun _ => taskDense Q _ _ _)
  obtain ⟨r,hr⟩ := joinBlocks Q.put Q.pos s
  have meet (e L) (h : InRows L X) (o : Option X) :
      ∃ n, task X e L o (fill Q.put 0 (seg s n)) := by
    obtain ⟨K,rfl⟩ := toRows h
    exact hs (e,K,o)
  have fresh : Free r X := by
    intro g hg
    obtain ⟨L,hl,h⟩ := finiteUse (g := liftTape g) hg
    obtain ⟨e,he⟩ := program (L := L) (x := g) h
    obtain ⟨n,hn⟩ := meet e L hl none
    exact hn g he r (hr n)
  have nr : r ∉ X := fun hx => fresh.avoid (readMem hx)
  refine ⟨s,r,hr,nr,?_⟩
  rintro x (rfl | hx)
  · exact fresh.mono (by intro y hy; exact hy.1.resolve_left hy.2)
  intro g hg
  obtain ⟨L,hl,e,he⟩ := front (X := X \ {x}) (r := r) (hg.mono (by
    intro z hz
    rcases hz.1 with he | hm
    · exact Or.inl he
    · exact Or.inr ⟨hm,hz.2⟩))
  obtain ⟨n,hn⟩ := meet e L (fun a ha => (hl a ha).1) (some ⟨x,hx⟩)
  exact hn hl r (hr n) g he

end OMA.S_mo_348927

namespace OMA.S_mo_348927
variable {X B : Set Tape}

theorem plainExtension (gen : Genericity) (sm : Small X) (hi : HI X) :
    ∃ r, r ∉ X ∧ HI (insert r X) := by
  have avoid (x) (hx : x ∈ X) (L) (hl : InRows L (X \ {x})) (e n : ℕ) (p : List ℕ) :
      ∃ a : ℕ × List ℕ, Escape e L x (p ++ a.1::a.2) := by
    obtain ⟨v,hv⟩ := escapePlain ((hi x hx).mono (show rows L ⊆ X \ {x} from fun _ h =>
      hl _ h)) e (p++[n])
    exact ⟨(n,v),by simpa using hv⟩
  let Q : Scheme X (ℕ × List ℕ) :=
    ⟨fun _ a => a.1::a.2,by simp,fun _ m => ⟨(m,[]),[],rfl⟩,avoid⟩
  obtain ⟨_,r,_,hr⟩ := realize gen sm Q
  exact ⟨r,hr⟩

abbrev Block (B : Set Tape) := ℕ × (Σ b : B, Σ t : ℕ, {v : List ℕ // v.length = b.val t})

def record (e : B → ℕ) (y : Tape) (n : ℕ) (a : Block B) : List ℕ :=
  a.1 :: e a.2.1 :: a.2.2.1 :: (a.2.2.2.val ++ [y n])

theorem slot {r : Tape} {p : List ℕ} {i e t : ℕ} {v : List ℕ} {m : ℕ}
    (h : Ext (p ++ i :: e :: t :: (v ++ [m])) r) :
    r (p.length+1) = e ∧ r (p.length+2) = t ∧ r (p.length+v.length+3) = m := by
  have get (a) (ha : a < (i :: e :: t :: (v ++ [m])).length) :
      r (p.length+a) = (i :: e :: t :: (v ++ [m]))[a] := by
    rw [h _ (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  refine ⟨get 1 (by simp),get 2 (by simp),?_⟩
  rw [Nat.add_assoc, get _ (by simp)]
  simp

theorem recorded {z r y : Tape} {e : B → ℕ} (he : ∀ b, Represents (e b) [z] b.val)
    {s : ℕ → Block B} (hr : Joined (record e y) s r) :
    ∃ p, Layout z r y p := by
  let v (n) := fill (record e y) 0 (seg s n)
  refine ⟨fun n => (v n).length,?_⟩
  intro n
  let a := s n
  have step : v (n+1) = v n ++ record e y n a := by simp [v,segSucc,fillLast,a]
  have hx : Ext (v n ++ record e y n a) r := step ▸ (show Ext (v (n+1)) r from hr _)
  obtain ⟨hi,ht,hm⟩ := slot hx
  have len : (v (n+1)).length = (v n).length + a.2.2.2.val.length + 4 := by
    rw [step]
    simp [record]
    omega
  refine ⟨⟨a.2.1,?_,?_⟩,?_⟩
  · rw [hi]; exact he _
  · simp only [ht,len,a.2.2.2.property]
  · simp only [len]
    exact hm.symm

theorem legalHeader (hi : HI X) (sub : B ⊆ X) (big : B.Infinite)
    (e : B → ℕ) (y : Tape) (x) (hx : x ∈ X) (L) (hl : InRows L (X \ {x}))
    (j n : ℕ) (p : List ℕ) :
    ∃ a, Escape j L x (p ++ record e y n a) := by
  have finite : (insert x (rows L)).Finite := (List.finite_toSet L).insert x
  have ex : ∃ b ∈ B, b ∉ insert x (rows L) := by
    by_contra! bad
    exact big (finite.subset (fun _ h => bad _ h))
  obtain ⟨b,hb,nb⟩ := ex
  let u : B := ⟨b,hb⟩
  have free : Free b (insert x (rows L)) := by
    apply (hi b (sub hb)).mono
    intro v hv
    have neq : v ≠ b := fun eq => nb (eq ▸ hv)
    refine ⟨?_,neq⟩
    rcases hv with rfl | hv
    · exact hx
    · exact (hl v hv).1
  let head (t : ℕ) := p ++ [0,e u,t]
  have eligible : Calc (insert x (rows L)) head :=
    (Calc.const p).append ((Calc.const 0).cons
      ((Calc.const (e u)).cons (Calc.ident.cons (Calc.const []))))
  obtain ⟨t,v,lt,hv⟩ := shortEscape ((hi x hx).mono
    (show rows L ⊆ X \ {x} from fun _ h => hl _ h)) free eligible j
  let w := List.replicate (b t - v.length) 0
  have hw : (v++w).length = b t := by simp [w]; omega
  let a : Block B := (0,⟨u,t,v++w,hw⟩)
  refine ⟨a,fun r hr g hg => hv r (hr.ofPrefix ?_) g hg⟩
  exact ⟨w++[y n],by simp [a,head,record]⟩

/-- Cup with any upper bound z of the fixed core, without losing
hyperimmunity over any finite part of the previous construction. -/
theorem cup (gen : Genericity) (sm : Small X) (hi : HI X) (sub : B ⊆ X)
    (hc : B.Countable) (big : B.Infinite) (y z : Tape)
    (hz : ∀ b ∈ B, Reads {z} b) :
    ∃ r, r ∉ X ∧ HI (insert r X) ∧ ∀ A : Set Tape, z ∈ A → r ∈ A → Reads A y := by
  have progs (b : B) : ∃ i, Represents i [z] b.val := singleProgram (hz _ b.property)
  choose e he using progs
  obtain ⟨b,hb⟩ := big.nonempty
  let a (m : ℕ) : Block B := (m,⟨⟨b,hb⟩,0,List.replicate (b 0) 0,by simp⟩)
  let := hc.to_subtype
  have : Nonempty (Block B) := ⟨a 0⟩
  let Q : Scheme X (Block B) := ⟨record e y,by simp [record],
    fun _ m => ⟨a m,_,rfl⟩,legalHeader hi sub big e y⟩
  obtain ⟨s,r,h,nr,hnew⟩ := realize gen sm Q
  obtain ⟨p,hp⟩ := recorded he h
  exact ⟨r,nr,hnew,fun _ hz hr => decode hp hr hz⟩

end OMA.S_mo_348927

namespace OMA.S_mo_348927
open Cardinal

variable {J : Type} [LinearOrder J] {B : Set Tape} {f : J → Tape}

def span (B : Set Tape) (f : J → Tape) (S : Set J) := B ∪ f '' S

def pre (B : Set Tape) (f : J → Tape) (i : J) := span B f (Set.Iio i)

def thru (B : Set Tape) (f : J → Tape) (i : J) := span B f (Set.Iic i)

theorem thruStep (B : Set Tape) (f : J → Tape) (i) :
    thru B f i = insert (f i) (pre B f i) := by
  ext x
  constructor
  · rintro (h | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl h)
    rcases (show j ≤ i from hj).eq_or_lt with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j,h,rfl⟩)
  · rintro (rfl | h | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨i,le_rfl,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,(show j < i from hj).le,rfl⟩

theorem thruMono {i j : J} (h : i ≤ j) : thru B f i ⊆ thru B f j :=
  Set.union_subset_union_right _ (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem rowStage {S : Set J} (L : List Tape) (hl : InRows L (span B f S)) :
    InRows L B ∨ ∃ i ∈ S, InRows L (thru B f i) := by
  induction L with
  | nil => exact Or.inl (by simp [InRows])
  | cons x l ih =>
    have h := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rcases hl x List.mem_cons_self with hx | ⟨j,hj,rfl⟩
    · rcases h with h | ⟨i,hi,h⟩
      · exact Or.inl (by simpa [InRows] using And.intro hx h)
      · exact Or.inr ⟨i,hi,by simpa [InRows] using And.intro (show x ∈ thru B f i from Or.inl hx) h⟩
    rcases h with h | ⟨i,hi,h⟩
    · right
      refine ⟨j,hj,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr ⟨j,le_rfl,rfl⟩
      · exact Or.inl (h _ hy)
    right
    refine ⟨max i j,by rcases max_choice i j with he | he <;> rw [he] <;> assumption,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inr ⟨j,le_max_right _ _,rfl⟩
    · exact thruMono (le_max_left _ _) (h _ hy)

/-- Limit stages require no new genericity. Every computation refers
to only finitely many earlier functions, so some stage already tests it. -/
theorem merged {S : Set J} (hi : HI B) (h : ∀ i ∈ S, HI (thru B f i)) :
    HI (span B f S) := by
  intro x hx g hg
  obtain ⟨L,hl,hr⟩ := finiteUse (g := liftTape g) hg
  have on (T : Set Tape) (ht : HI T) (hs : InRows (x::L) T) : ∃ n, g n < x n := by
    apply ht x (hs _ List.mem_cons_self) g
    exact hr.mono (fun y hy => ⟨hs y (List.mem_cons_of_mem _ hy),(hl y hy).2⟩)
  have all : InRows (x::L) (span B f S) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact (hl _ hy).1
  rcases rowStage _ all with hb | ⟨i,hh,ht⟩
  · exact on B hi hb
  · exact on _ (h i hh) ht

omit [LinearOrder J] in
theorem smallSpan {S : Set J} (hb : Small B) (hs : Small S) :
    Small (span B f S) := by
  have sub : #(span B f S) ≤ #B + #(f '' S) := mk_union_le _ _
  exact lt_of_le_of_lt sub (add_lt_of_lt large.le hb (mk_image_le.trans_lt hs))

variable [WellFoundedLT J]

theorem runChain (hi : HI B) (sm : Small B) (sz : ∀ i : J, Small (Set.Iio i))
    (P : J → Tape → Prop)
    (step : ∀ (i : J) (X : Set Tape), B ⊆ X → Small X → HI X →
      ∃ r, r ∉ X ∧ HI (insert r X) ∧ P i r) :
    ∃ g : J → Tape, Function.Injective g ∧ HI (B ∪ Set.range g) ∧ ∀ i, P i (g i) := by
  classical
  have ex (i : J) (X : Set Tape) :
      ∃ r, B ⊆ X → Small X → HI X → r ∉ X ∧ HI (insert r X) ∧ P i r := by
    by_cases h : B ⊆ X ∧ Small X ∧ HI X
    · obtain ⟨r,hr⟩ := step i X h.1 h.2.1 h.2.2
      exact ⟨r,fun _ _ _ => hr⟩
    · exact ⟨fun _ => 0,fun h1 h2 h3 => (h ⟨h1,h2,h3⟩).elim⟩
  choose pick hp using ex
  let F (i : J) (g : ∀ j, j < i → Tape) :=
    pick i (B ∪ Set.range (fun j : Set.Iio i => g j.val j.property))
  let g := (wellFounded_lt (α := J)).fix F
  have eqn (i : J) : g i = pick i (pre B g i) := by
    rw [show g i = F i (fun j _ => g j) from WellFounded.fix_eq _ F i]
    unfold F pre span
    rw [Set.image_eq_range]
  have facts (i : J) : g i ∉ pre B g i ∧ HI (thru B g i) ∧ P i (g i) := by
    induction i using (wellFounded_lt (α := J)).induction with
    | h i ih =>
      have hh : HI (pre B g i) := merged hi (fun j hj => (ih j hj).2.1)
      have h := hp i (pre B g i) (fun _ hx => Or.inl hx) (smallSpan sm (sz i)) hh
      rw [thruStep,eqn i]
      exact h
  have neq {i j} (lt : i < j) : g i ≠ g j :=
    fun e => (facts j).1 (Or.inr ⟨i,lt,e⟩)
  refine ⟨g,?_,?_,fun i => (facts i).2.2⟩
  · intro i j e
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact (neq lt e).elim
    · rfl
    · exact (neq lt e.symm).elim
  · have h : HI (span B g Set.univ) := merged hi (fun i _ => (facts i).2.1)
    simpa [span] using h

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Cardinal

theorem seed (gen : Genericity) : ∃ B : Set Tape, B.Countable ∧ B.Infinite ∧ HI B := by
  have hi : HI ∅ := by simp [HI]
  have sz (i : ℕ) : Small (Set.Iio i) := smallCountable _
  obtain ⟨g,hg,h,_⟩ := runChain hi (smallCountable _) sz (fun _ _ => True)
    (by
      intro i X _ hs hx
      obtain ⟨r,hr,hnew⟩ := plainExtension gen hs hx
      exact ⟨r,hr,hnew,trivial⟩)
  exact ⟨Set.range g,Set.countable_range _,Set.infinite_range_of_injective hg,by simpa using h⟩

def Traps (B X : Set Tape) : Prop :=
  ∀ y z : Tape, (∀ b ∈ B, Reads {z} b) →
    ∃ r ∈ X, ∀ A : Set Tape, z ∈ A → r ∈ A → Reads A y

theorem trapped (gen : Genericity) {B : Set Tape}
    (hc : B.Countable) (hb : B.Infinite) (hi : HI B) :
    ∃ X : Set Tape, B ⊆ X ∧ #X = #Tape ∧ HI X ∧ Traps B X := by
  let J := (#Tape).ord.ToType
  have size : #J = #Tape := mk_ord_toType _
  have pair : #J = #(Tape × Tape) := by rw [size,mk_prod,lift_id,mul_eq_self large.le]
  obtain ⟨p⟩ := Cardinal.eq.mp pair
  have sz (i : J) : Small (Set.Iio i) := by
    have h := Cardinal.lt_ord.mp (Ordinal.typein_lt_self i)
    rw [Ordinal.card_typein] at h
    exact h
  let Q (i : J) (r : Tape) :=
    (∀ b ∈ B, Reads {(p i).2} b) → ∀ A : Set Tape, (p i).2 ∈ A → r ∈ A → Reads A (p i).1
  have step (i : J) (X : Set Tape) (sub : B ⊆ X) (hs : Small X) (h : HI X) :
      ∃ r, r ∉ X ∧ HI (insert r X) ∧ Q i r := by
    by_cases hq : ∀ b ∈ B, Reads {(p i).2} b
    · obtain ⟨r,hr,hx,goal⟩ := cup gen hs h sub hc hb (p i).1 (p i).2 hq
      exact ⟨r,hr,hx,fun _ => goal⟩
    obtain ⟨r,hr,hx⟩ := plainExtension gen hs h
    exact ⟨r,hr,hx,fun h => (hq h).elim⟩
  let := hc.to_subtype
  obtain ⟨g,hg,hnew,hq⟩ := runChain hi (smallCountable _) sz Q step
  let X := B ∪ Set.range g
  have card : #X = #Tape := by
    have h : #J ≤ #X := mk_le_of_injective
      (f := fun j => (⟨g j,Or.inr (Set.mem_range_self j)⟩ : X))
      (fun _ _ eq => hg (congrArg Subtype.val eq))
    exact le_antisymm (mk_set_le _) (size ▸ h)
  refine ⟨X,fun _ h => Or.inl h,card,hnew,?_⟩
  intro y z hz
  obtain ⟨i,he⟩ := p.surjective (y,z)
  have a := hq i
  unfold Q at a
  rw [he] at a
  exact ⟨g i,Or.inr (Set.mem_range_self _),a hz⟩

/-- Two other upper bounds suffice to compute the one assigned to B.
A common extra element x makes both different from that bound. -/
theorem obstruction {B X : Set Tape} (hc : B.Countable) (hb : B.Infinite)
    (sub : B ⊆ X) (card : #X = #Tape) (h : Traps B X) : ¬ Good X := by
  rintro ⟨_,y,upper,indep⟩
  let b : subsets X := ⟨B,sub,hc,hb⟩
  have ex : ∃ x ∈ X, ¬ Reads {y b} x := by
    by_contra! all
    have count := (lowerCone (y b)).mono (show X ⊆ _ from fun x he => all x he)
    let := count.to_subtype
    have le : #X ≤ ℵ₀ := mk_le_aleph0
    exact large.not_ge (card ▸ le)
  obtain ⟨x,hx,hn⟩ := ex
  let a : subsets X := ⟨insert x B,Set.insert_subset hx sub,hc.insert x,hb.mono
    (Set.subset_insert _ _)⟩
  obtain ⟨r,hr,trap⟩ := h (y b) (y a) (fun t ht => upper a t (Set.mem_insert_of_mem x ht))
  let c : subsets X := ⟨insert r a.val,Set.insert_subset hr a.property.1,
    a.property.2.1.insert r,a.property.2.2.mono (Set.subset_insert _ _)⟩
  let Z := Set.range y \ {y b}
  have mem (s : subsets X) (hs : x ∈ s.val) : y s ∈ Z := by
    refine ⟨Set.mem_range_self _,?_⟩
    intro eq
    have hxs := upper s x hs
    rw [Set.mem_singleton_iff.mp eq] at hxs
    exact hn hxs
  have ha := mem a (Set.mem_insert _ _)
  have hcx := mem c (Set.mem_insert_of_mem r (Set.mem_insert x B))
  have hcr := upper c r (Set.mem_insert _ _)
  apply indep (y b) (Set.mem_range_self _)
  apply (trap (insert r Z) (Set.mem_insert_of_mem _ ha) (Set.mem_insert _ _)).subst
  rintro t (rfl | ht)
  · exact hcr.single (readMem hcx)
  · exact readMem ht

theorem badFamily (gen : Genericity) :
    ∃ X : Set Tape, #X = #Tape ∧ Independent X ∧ ¬ Good X := by
  obtain ⟨B,hc,hb,hi⟩ := seed gen
  obtain ⟨X,sub,card,hx,h⟩ := trapped gen hc hb hi
  exact ⟨X,card,hx.independent,obstruction hc hb sub card h⟩

end OMA.S_mo_348927

namespace OMA.S_mo_348927

abbrev Path := ℕ → Bool
abbrev Cell (k : ℕ) := Fin k → Bool
abbrev Table := Σ k, Cell k → ℕ

def look (k : ℕ) (b : Path) : Cell k := fun i => b i.val

def liftCell {k} (c : Cell k) : Path := fun i => if h : i < k then c ⟨i,h⟩ else false

theorem seeLift {k} (c : Cell k) : look k (liftCell c) = c := by
  funext i
  simp [look,liftCell]

def pick (f : Table) (b : Path) : ℕ := f.2 (look f.1 b)

def Wide (k : ℕ) (p : List Table) : Prop := ∀ f ∈ p, f.1 ≤ k

theorem width (p : List Table) (h : ℕ) : ∃ k ≥ h, Wide k p := by
  induction p with
  | nil => exact ⟨h,le_rfl,by simp [Wide]⟩
  | cons f p ih =>
    obtain ⟨k,hle,hk⟩ := ih
    refine ⟨max f.1 k,hle.trans (le_max_right _ _),?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact le_max_left _ _
    · exact (hk _ hg).trans (le_max_right _ _)

theorem lookLess {k h : ℕ} {s t : Path} (hle : h ≤ k) (eq : look k s = look k t) :
    look h s = look h t :=
  funext fun i => congrFun eq (⟨i.val,i.isLt.trans_le hle⟩ : Fin k)

theorem pickAt {k} {f : Table} (hf : f.1 ≤ k) (s : Path) :
    pick f s = pick f (liftCell (look k s)) :=
  congrArg f.2 (lookLess hf (seeLift (look k s)).symm)

theorem separate {n} {s : Fin n → Path} (hs : Function.Injective s) :
    ∃ h, Function.Injective (fun i => look h (s i)) := by
  have ex (p : Fin n × Fin n) : ∃ k, s p.1 k = s p.2 k → p.1 = p.2 := by
    by_contra! h
    exact (h 0).2 (hs (funext fun k => (h k).1))
  choose k hk using ex
  let h := (Finset.univ.sup k) + 1
  refine ⟨h,?_⟩
  intro i j eq
  have l : k (i,j) < h := Nat.lt_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ _))
  exact hk (i,j) (congrFun eq (⟨_,l⟩ : Fin h))

def stream (g : ℕ → Table) (s : Path) : Tape := fun n => pick (g n) s

def conforms {n k} (p : List Table) (w : Fin n → Cell k) (d : Fin n → Tape) : Prop :=
  ∀ j i, ∀ hi : i < p.length, d j i = pick p[i] (liftCell (w j))

theorem conforms.shorter {n k} {p q : List Table} {w : Fin n → Cell k} {d}
    (h : conforms q w d) (hp : p <+: q) : conforms p w d := by
  intro j i hi
  rw [h j i (hi.trans_le hp.length_le),hp.getElem hi]

theorem streamConforms {k} {p : List Table} {g} (hp : Wide k p) (hg : Ext p g)
    {n} (s : Fin n → Path) :
    conforms p (fun j => look k (s j)) (fun j => stream g (s j)) := by
  intro j i hi
  simp only [stream,hg i hi]
  exact pickAt (hp _ (List.getElem_mem hi)) _

/-- A finite table can impose any desired next value separately
on each of finitely many distinct cells. -/
theorem prescribe {n k} (p : List Table) (hp : Wide k p) {w : Fin n → Cell k}
    (hw : Function.Injective w) (f : Fin n → Tape) (l : ℕ) :
    ∃ q, p <+: q ∧ Wide k q ∧ ∀ d, conforms q w d →
      ∀ j a, a < l → d j (p.length+a) = f j a := by
  classical
  let make (a) := (⟨k,Function.extend w (fun j => f j a) (fun _ => 0)⟩ : Table)
  refine ⟨p ++ seg make l,List.prefix_append _ _,?_,?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with h | h
    · exact hp _ h
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem h
    rw [segGet]
  · intro d hd j a ha
    rw [hd j _ (by simp [ha]),List.getElem_append_right (Nat.le_add_right _ _),segGet]
    simp only [make,pick,Nat.add_sub_cancel_left,seeLift,hw.extend_apply]

end OMA.S_mo_348927

namespace OMA.S_mo_348927

variable {I : Type} {n k : ℕ}

structure Columns (I : Type) where
  row : I → ℕ → Tape
  vary : ∀ i m, ∃ l, row i l 0 ≠ m

def pack (C : Columns I) (i : I) (u : Tape) : Tape :=
  fun a => C.row i (u a.unpair.1) a.unpair.2

def rest (C : Columns I) (a : Fin (n+1) → I) (u : Fin (n+1) → Tape) : List Tape :=
  List.ofFn (fun j : Fin n => pack C (a j.succ) (u j.succ))

theorem cutRest (C : Columns I) (a : Fin (n+1) → I) {u v : Fin (n+1) → Tape}
    {l} (eq : ∀ j : Fin n, ∀ i < l, u j.succ i = v j.succ i) :
    cut (rest C a u) l = cut (rest C a v) l := by
  unfold cut rest
  rw [List.map_ofFn,List.map_ofFn,List.ofFn_inj]
  funext j
  apply segEq
  intro x hx
  change C.row _ (u j.succ _) _ = C.row _ (v j.succ _) _
  rw [eq j _ ((Nat.unpair_left_le _).trans_lt hx)]

def Beat (C : Columns I) (e : ℕ) (a : Fin (n+1) → I) (u : Fin (n+1) → Tape) :=
  ¬ Represents e (rest C a u) (pack C (a 0) (u 0))

def Blocked (C : Columns I) (e : ℕ) (a : Fin (n+1) → I)
    (p : List Table) (w : Fin (n+1) → Cell k) : Prop :=
  Function.Injective w → ∀ u, conforms p w u → Beat C e a u

theorem Blocked.later {C : Columns I} {e : ℕ} {a : Fin (n+1) → I}
    {p q : List Table} {w : Fin (n+1) → Cell k}
    (h : Blocked C e a p w) (hp : p <+: q) : Blocked C e a q w :=
  fun hw u hu => h hw u (hu.shorter hp)

/-- If there is a successful extension, freeze one finite computation
on the other columns and change the target column in its own cell. -/
theorem blockOne (C : Columns I) (e : ℕ) (a : Fin (n+1) → I)
    (w : Fin (n+1) → Cell k) (p : List Table) (hp : Wide k p) :
    ∃ q, p <+: q ∧ Wide k q ∧ Blocked C e a q w := by
  by_cases h : Blocked C e a p w
  · exact ⟨p,List.prefix_refl _,hp,h⟩
  unfold Blocked Beat at h
  push Not at h
  obtain ⟨hw,u,hu,rep⟩ := h
  let i := Nat.pair p.length 0
  let m := pack C (a 0) (u 0) i
  have yes : Outputs e (rest C a u) i m := (rep i m).mpr rfl
  obtain ⟨l,hl⟩ := yes.transfer
  obtain ⟨t,ht⟩ := C.vary (a 0) m
  let f (j : Fin (n+1)) (b : ℕ) := if j = 0 then t else u j (p.length+b)
  obtain ⟨q,hq,hwide,fixes⟩ := prescribe p hp hw f (l+1)
  refine ⟨q,hq,hwide,?_⟩
  intro _ v hv good
  have same (j : Fin n) (b : ℕ) (hbl : b < l) : u j.succ b = v j.succ b := by
    by_cases hb : b < p.length
    · exact (hu _ _ hb).trans ((hv.shorter hq) _ _ hb).symm
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hb)
    have hr : r < l+1 := by omega
    simpa [f] using (fixes v hv j.succ r hr).symm
  have out := hl _ (cutRest C a same)
  have eq := (good i m).mp out
  have forced : v 0 p.length = t := by
    simpa [f] using fixes v hv 0 0 (Nat.succ_pos _)
  apply ht
  exact (show m = C.row (a 0) t 0 by
    calc
      m = pack C (a 0) (v 0) i := eq
      _ = _ := by simp [pack,i,forced]).symm

/-- At a fixed resolution there are only finitely many patterns
of cells. We never increase that resolution when handling them. -/
theorem blockAll (C : Columns I) (e : ℕ) (a : Fin (n+1) → I)
    (p : List Table) (hp : Wide k p) :
    ∃ q, p <+: q ∧ Wide k q ∧ ∀ w : Fin (n+1) → Cell k, Blocked C e a q w := by
  have step (S : Set (Fin (n+1) → Cell k)) (hS : S.Finite) :
      ∃ q, p <+: q ∧ Wide k q ∧ ∀ w ∈ S, Blocked C e a q w := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨p,List.prefix_refl _,hp,by simp⟩
    | @insert w S _ _ ih =>
      obtain ⟨q,hq,hwide,marks⟩ := ih
      obtain ⟨r,hr,hwr,h⟩ := blockOne C e a w q hwide
      refine ⟨r,hq.trans hr,hwr,?_⟩
      rintro v (rfl | hv)
      · exact h
      · exact (marks _ hv).later hr
  simpa using step Set.univ Set.finite_univ

def Wins (C : Columns I) (e h : ℕ) (a : Fin (n+1) → I) (p : List Table) : Prop :=
  ∀ g, Ext p g → ∀ s : Fin (n+1) → Path, Function.Injective (fun i => look h (s i)) →
    Beat C e a (fun j => stream g (s j))

theorem winsDense (C : Columns I) (e h : ℕ) (a : Fin (n+1) → I) (p : List Table) :
    ∃ q, p <+: q ∧ Wins C e h a q := by
  obtain ⟨k,hk,hp⟩ := width p h
  obtain ⟨q,hq,hwide,all⟩ := blockAll C e a p hp
  refine ⟨q,hq,?_⟩
  intro g hg s hs
  exact all (fun j => look k (s j)) (fun _ _ he => hs (lookLess hk he)) _
    (streamConforms hwide hg s)

end OMA.S_mo_348927

namespace OMA.S_mo_348927
open Cardinal

variable {I K : Type}

abbrev Tuple (I : Type) := Σ n, Fin (n+1) → I

theorem tupleSmall (h : Small I) : Small (Tuple I) := by
  have inj : Function.Injective (fun v : Tuple I => List.ofFn v.2) := by
    rintro ⟨n,f⟩ ⟨m,g⟩ he
    change List.ofFn f = List.ofFn g at he
    have eq : n = m := by simpa using congrArg List.length he
    subst m
    rw [List.ofFn_inj] at he
    rw [he]
  exact lt_of_le_of_lt (mk_le_of_injective inj) h.list

def constTable (a : ℕ) : Table := ⟨0,fun _ => a⟩

def Complete (C : Columns I) (g : ℕ → Table) : Prop :=
  (∀ j, ∃ n, g n = constTable j) ∧
    ∀ (n e : ℕ) (a : Fin (n+1) → I) (s : Fin (n+1) → Path), Function.Injective s →
      Beat C e a (fun i => stream g (s i))

theorem fillTables (gen : Genericity) (sm : Small I) (C : Columns I) :
    ∃ g, Complete C g := by
  let D : ℕ ⊕ (ℕ × ℕ × Tuple I) → List Table → Prop
    | .inl j, p => constTable j ∈ p
    | .inr (e,h,⟨_,a⟩), p => Wins C e h a p
  have dense (i p) : ∃ q, p <+: q ∧ D i q := by
    rcases i with j | ⟨e,h,n,a⟩
    · exact ⟨p++[constTable j],List.prefix_append _ _,by simp [D]⟩
    · exact winsDense C e h a p
  have nat := smallCountable ℕ
  have : Nonempty Table := ⟨constTable 0⟩
  obtain ⟨g,hg⟩ := gen _ _ (nat.sum (nat.prod (nat.prod (tupleSmall sm)))) D dense
  refine ⟨g,?_,?_⟩
  · intro j
    obtain ⟨l,hl⟩ := hg (.inl j)
    obtain ⟨n,hn,he⟩ := List.getElem_of_mem (show constTable j ∈ seg g l from hl)
    exact ⟨n,by simpa using he⟩
  · intro n e a s hs
    obtain ⟨h,hh⟩ := separate hs
    obtain ⟨l,hl⟩ := hg (.inr (e,h,⟨n,a⟩))
    exact hl g (extSeg g l) s hh

def assign (C : Columns I) (g : ℕ → Table) (i : K → I) (s : K → Path) (a : K) : Tape :=
  pack C (i a) (stream g (s a))

theorem independentOfList {C : Columns I} {g} (hg : Complete C g) (i : K → I)
    {s : K → Path} (hs : Function.Injective s) (a : K) (L : List K) (hl : (a::L).Nodup) :
    ¬ Reads (rows (L.map (assign C g i s))) (assign C g i s a) := by
  intro read
  obtain ⟨e,he⟩ := program read
  let key : Fin (L.length+1) → K := (a::L).get
  have hk : Function.Injective key := List.nodup_iff_injective_get.mp hl
  have h := hg.2 L.length e (i ∘ key) (s ∘ key) (hs.comp hk)
  apply h
  have eq : rest C (i ∘ key) (fun j => stream g ((s ∘ key) j)) =
      L.map (assign C g i s) := by
    have hh : (List.ofFn L.get).map (assign C g i s) = L.map (assign C g i s) := by
      rw [List.ofFn_get]
    rw [List.map_ofFn] at hh
    exact hh
  rw [eq]
  exact he

theorem dedupLifts {f : K → Tape} {a : K} {L : List Tape}
    (h : InRows L (Set.range f \ {f a})) :
    ∃ M : List K, (a::M).Nodup ∧ rows L ⊆ rows (M.map f) := by
  classical
  have sub : ∃ N : List K, a ∉ N ∧ N.map f = L := by
    induction L with
    | nil => exact ⟨[],by simp,rfl⟩
    | cons x v ih =>
      obtain ⟨⟨b,rfl⟩,ne⟩ := h x List.mem_cons_self
      obtain ⟨N,hn,hN⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
      have ab : a ≠ b := fun e => ne (by rw [e]; exact Set.mem_singleton _)
      exact ⟨b::N,by simp [ab,hn],by rw [List.map_cons,hN]⟩
  obtain ⟨N,hn,rfl⟩ := sub
  refine ⟨N.dedup,by simp [hn,List.nodup_dedup],?_⟩
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨b,List.mem_dedup.mpr hb,rfl⟩

theorem assigns {C : Columns I} {g} (hg : Complete C g) (i : K → I)
    {s : K → Path} (hs : Function.Injective s) :
    Function.Injective (assign C g i s) ∧ Independent (Set.range (assign C g i s)) := by
  constructor
  · intro a b he
    by_contra neq
    apply independentOfList hg i hs a [b] (by simp [neq])
    apply readMem
    rw [he]
    exact first _ _
  · rintro _ ⟨a,rfl⟩ read
    obtain ⟨L,hl,hL⟩ := finiteUse (g := liftTape _) read
    obtain ⟨M,hm,sub⟩ := dedupLifts hl
    exact independentOfList hg i hs a M hm (hL.mono sub)

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Cardinal
variable {I : Type} {X : Set Tape}

theorem pathNames (X : Set Tape) : ∃ s : subsets X → Path, Function.Injective s := by
  have ex (A : subsets X) : ∃ F : ℕ → Tape, A.val = Set.range F :=
    A.property.2.1.exists_eq_range A.property.2.2.nonempty
  choose f hf using ex
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((hf a).trans (by rw [h,← hf b]))
  have size : #(ℕ → Tape) = #Path := by
    change #(ℕ → Tape) = #(ℕ → Bool)
    have lhs : #(ℕ → Tape) = 𝔠 := by
      rw [mk_arrow,lift_id,lift_id,tapeCard,mk_nat,continuum_power_aleph0]
    rw [lhs,mk_arrow,lift_id,lift_id,mk_nat,mk_bool]
    rfl
  obtain ⟨g⟩ := Cardinal.eq.mp size
  exact ⟨g ∘ f,g.injective.comp inj⟩

theorem makeColumns (F : I → Set Tape) (hc : ∀ i, (F i).Countable) :
    ∃ C : Columns I, ∀ i, ∀ x ∈ F i, ∃ j, C.row i j = x := by
  let k (a _n : ℕ) := a
  have ex (i) : ∃ f : ℕ → Tape, F i ∪ Set.range k = Set.range f :=
    ((hc i).union (Set.countable_range k)).exists_eq_range ⟨k 0,Or.inr ⟨0,rfl⟩⟩
  choose f hf using ex
  have vary (i m) : ∃ j, f i j 0 ≠ m := by
    have mem : k (m+1) ∈ Set.range (f i) := by
      rw [← hf]
      exact Or.inr (Set.mem_range_self _)
    obtain ⟨j,hj⟩ := mem
    exact ⟨j,by rw [hj]; exact Nat.succ_ne_self _⟩
  refine ⟨⟨f,vary⟩,?_⟩
  intro i x hx
  exact (show x ∈ Set.range (f i) from (hf i) ▸ (show x ∈ F i ∪ Set.range k from Or.inl hx))

theorem column (C : Columns I) (i : I) (u : Tape) (n : ℕ) :
    Reads {pack C i u} (C.row i (u n)) := by
  have h := Calc.query (Set.mem_singleton (pack C i u)) ((Calc.const n).pairN Calc.ident)
  exact Calc.congr h (by intro k; simp [pack])

theorem goodBelow (gen : Genericity) (cover : Covers) (X : Set Tape)
    (hx : #X < #Tape) : ∃ y, Function.Injective y ∧ Upper X y := by
  obtain ⟨I,small,F,hc,hf⟩ := cover X hx
  obtain ⟨C,hC⟩ := makeColumns F hc
  obtain ⟨g,hg⟩ := fillTables gen small C
  choose i hi using hf
  obtain ⟨s,hs⟩ := pathNames X
  obtain ⟨inj,ind⟩ := assigns hg i hs
  refine ⟨assign C g i s,inj,?_,ind⟩
  intro A x ha
  obtain ⟨j,rfl⟩ := hC _ _ (hi A ha)
  obtain ⟨n,hn⟩ := hg.1 j
  have atn : stream g (s A) n = j := by unfold stream; rw [hn]; rfl
  exact atn ▸ column C (i A) (stream g (s A)) n

end OMA.S_mo_348927

namespace OMA.S_mo_348927

open Cardinal

theorem chGeneric (ch : #Tape = ℵ_ 1) : Genericity := by
  intro A I _ _ h D dense
  have : Countable I := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (ch ▸ h))
  by_cases hi : Nonempty I
  · obtain ⟨f,hf⟩ := exists_surjective_nat I
    choose next hn using dense
    let p : ℕ → List A := Nat.rec [] fun n t => next (f n) t
    have eqn (n) : p (n+1) = next (f n) (p n) := rfl
    have mono {i j : ℕ} (le : i ≤ j) : p i <+: p j := by
      induction j, le using Nat.le_induction with
      | base => exact ⟨[],by simp⟩
      | succ j _ ih => exact ih.trans (hn (f j) (p j)).1
    have ex (i : ℕ) : ∃ a : A, ∀ n, ∀ h : i < (p n).length, a = (p n)[i] := by
      by_cases good : ∃ n, i < (p n).length
      · obtain ⟨n,hn⟩ := good
        refine ⟨(p n)[i],?_⟩
        intro m hm
        exact ((mono (le_max_left n m)).getElem hn).trans
          ((mono (le_max_right n m)).getElem hm).symm
      exact ⟨Classical.arbitrary A,fun n h => (good ⟨n,h⟩).elim⟩
    choose s hs using ex
    refine ⟨s,?_⟩
    intro i
    obtain ⟨n,rfl⟩ := hf i
    have he : Ext (p (n+1)) s := fun j h => hs j (n+1) h
    refine ⟨(p (n+1)).length,?_⟩
    rw [he.take le_rfl,List.take_length,eqn]
    exact (hn _ _).2
  exact ⟨fun _ => Classical.arbitrary A,fun i => (hi ⟨i⟩).elim⟩

theorem chCovers (ch : #Tape = ℵ_ 1) : Covers := by
  intro X h
  have hc : Countable X := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (ch ▸ h))
  exact ⟨Unit,smallCountable _,fun _ => X,fun _ => Set.countable_coe_iff.mp hc,
    fun a => ⟨(),a.property.1⟩⟩

theorem twoCovers (c : #Tape = ℵ_ 2) : Covers := by
  intro X h
  have bound : #X ≤ ℵ_ 1 := by
    rw [c,show (2 : Ordinal.{0}) = 1+1 from one_add_one_eq_two.symm,← succ_aleph,
      Order.lt_succ_iff] at h
    exact h
  let J := (ℵ_ 1 : Cardinal.{0}).ord.ToType
  have size : #J = ℵ_ 1 := mk_ord_toType _
  have sm : #J < #Tape := by rw [size,c,aleph_lt_aleph]; exact one_lt_two
  have count (i : J) : (Set.Iio i).Countable := by
    have lt := Cardinal.lt_ord.mp (Ordinal.typein_lt_self i)
    rw [Ordinal.card_typein] at lt
    exact Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp lt))
  obtain ⟨f⟩ := (show #X ≤ #J by rw [size]; exact bound)
  let F (i : J) := (fun x : X => x.val) '' (f ⁻¹' Set.Iio i)
  refine ⟨J,sm,F,fun i => ((count i).preimage f.injective).image _,?_⟩
  intro a
  let g (x : a.val) := f ⟨x.val,a.property.1 x.property⟩
  let T := ⋃ x : a.val, insert (g x) (Set.Iio (g x))
  have ht : T.Countable := by
    let := a.property.2.1.to_subtype
    exact Set.countable_iUnion fun x => (count (g x)).insert _
  have ne : T ≠ Set.univ := by
    intro e
    rw [e] at ht
    have un := mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp ht)
    exact aleph0_lt_aleph_one.not_ge (size ▸ un)
  obtain ⟨i,hi⟩ := (Set.ne_univ_iff_exists_notMem _).mp ne
  refine ⟨i,?_⟩
  intro x hx
  refine ⟨⟨x,a.property.1 hx⟩,?_,rfl⟩
  change g ⟨x,hx⟩ < i
  by_contra! le
  apply hi
  apply Set.mem_iUnion.mpr
  exact ⟨⟨x,hx⟩,le.eq_or_lt⟩

end OMA.S_mo_348927

namespace OMA.S_mo_348927
open Cardinal

def bits (x : Tape) : Tape := fun n => if x n.unpair.1 = n.unpair.2 then 1 else 0

theorem binaryImage (X : Set Tape) : Binary (bits '' X) := by
  rintro _ ⟨x,_,rfl⟩ n
  unfold bits
  split <;> simp

theorem getBit {x : Tape} {i j : ℕ} : bits x (Nat.pair i j) = 1 ↔ x i = j := by
  simp [bits]

theorem bitsInjective : Function.Injective bits := by
  intro x y h
  funext i
  exact getBit.mp (show bits x (Nat.pair i (y i)) = 1 by rw [h]; exact getBit.mpr rfl)

theorem readBits (x : Tape) : Reads {x} (bits x) := by
  have h := (Calc.query (Set.mem_singleton x) Calc.fst).pair Calc.snd
  exact h.map (g := fun p => if p.1 = p.2 then 1 else 0)
    (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const 1) (Primrec.const 0))

theorem readFunction (x : Tape) : Reads {bits x} x := by
  let p := fun n => decide (bits x n = 1)
  have cp : Calc {bits x} p := (show Calc {bits x} (bits x) from readMem (Set.mem_singleton _)).map₂
    (Calc.const 1) Primrec.eq.decide
  obtain ⟨f,hf,he⟩ := findTotal cp (fun i => ⟨x i,decide_eq_true (getBit.mpr rfl)⟩)
  have eq : x = f := funext fun i => getBit.mp (of_decide_eq_true (he i))
  exact eq.symm ▸ hf

theorem imageIndependent {X : Set Tape} (h : Independent X) : Independent (bits '' X) := by
  rintro _ ⟨x,hx,rfl⟩ hc
  apply h x hx
  apply (readFunction x).single
  apply hc.subst
  rintro _ ⟨⟨a,ha,rfl⟩,hn⟩
  apply (readBits a).single
  exact readMem ⟨ha,fun eq => hn (congrArg bits (Set.mem_singleton_iff.mp eq))⟩

theorem binaryUpper {X : Set Tape} {y : subsets X → Tape} (hy : Upper X y) :
    Upper X (bits ∘ y) ∧ Binary (Set.range (bits ∘ y)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a x hx
    exact (hy.1 a x hx).single (readFunction _)
  · rw [Set.range_comp]
    exact imageIndependent hy.2
  · rw [Set.range_comp]
    exact binaryImage _

theorem pullback {X : Set Tape} (hi : Independent X) (h : Good (bits '' X)) : Good X := by
  obtain ⟨_,y,hy,ind⟩ := h
  let a (s : subsets X) : subsets (bits '' X) :=
    ⟨bits '' s.val,Set.image_mono s.property.1,s.property.2.1.image _,
      s.property.2.2.image bitsInjective.injOn⟩
  refine ⟨hi,y ∘ a,?_,?_⟩
  · intro s x hx
    exact (readFunction x).single (hy (a s) (bits x) ⟨x,hx,rfl⟩)
  · intro z hz hr
    apply ind z (Set.range_comp_subset_range a y hz)
    exact hr.mono (Set.sdiff_subset_sdiff_left (Set.range_comp_subset_range a y))

end OMA.S_mo_348927

open OMA.S_mo_348927
open Cardinal

theorem threshold (gen : Genericity) (cover : Covers) : Outcome (#Tape) := by
  obtain ⟨X,hx,hi,hn⟩ := badFamily gen
  have big : ∃ Z : Set Tape, #Z = #Tape ∧ Binary Z ∧ Independent Z ∧ ¬ Good Z :=
    ⟨bits '' X,(mk_image_eq bitsInjective).trans hx,binaryImage _,imageIndependent hi,
      fun h => hn (pullback hi h)⟩
  have small (Z : Set Tape) (h : #Z < #Tape) :
      ∃ y, Function.Injective y ∧ Upper Z y ∧ Binary (Set.range y) := by
    obtain ⟨y,inj,hy⟩ := goodBelow gen cover Z h
    exact ⟨_,bitsInjective.comp inj,binaryUpper hy⟩
  refine ⟨small,big,?_,?_⟩
  · obtain ⟨Z,hz,hb,ind,bad⟩ := big
    exact ⟨Z,hz,hb,ind,fun ⟨_,y,hy,_⟩ => bad ⟨ind,y,hy⟩⟩
  · rintro κ ⟨Z,rfl,_,ind,hbad⟩
    by_contra! h
    obtain ⟨y,_,hy⟩ := small Z h
    exact hbad ⟨ind,y,hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_348927.main := by
  refine ⟨threshold,fun ch => ?_,fun c gen => ?_⟩
  · exact ch ▸ threshold (chGeneric ch) (chCovers ch)
  · exact c ▸ threshold gen (twoCovers c)
