import OMAStatements.S_mo_350746
import Mathlib.Algebra.Group.Finsupp

/-!
# A family of commuting translations

The critical use of multiple shifts comes in Tower.fixed. Every term
fixed by the whole group denotes a literal from below Tower.cap.
The diagram refinement behind this is extendRich. The bounded rank
alternative there comes from selectRows and the disjoint intervals
in gap. The other alternative provides a new shift moving the term.
Tower.covered shows that members of literals are still literals.
Each named set is therefore closed under taking subsets in the sense
proved by Tower.full.

The thinning argument is supplied here, beginning with the elementary
tree proof of the finite exponent partition relation. The last part
chooses witnesses for a finite list of formulas, passes to a small
quotient and applies the ultraproduct truth lemma to get simultaneous
transfer. There is no truth predicate for the ground universe in the
set-theoretic application of the finite construction.

Credit: @Cameron-Lyons
-/

namespace OMA.S_mo_350746

open Cardinal Set Order
variable {C : Type 1} {n : ℕ}

theorem larger (C : Type 1) [Small.{0} C] : ∃ b : O, #C < #(Iio b) := by
  refine ⟨(succ #(Shrink.{0} C)).ord,?_⟩
  rw [mk_Iio_ordinal,card_ord]
  have h : lift.{1} #(Shrink.{0} C) = #C := by
    simp
  exact h ▸ (lift_lt.mpr (lt_succ #(Shrink.{0} C)) :
    lift.{1} #(Shrink.{0} C) < lift.{1} (succ #(Shrink.{0} C)))

def fits (f : (Fin n → O) → O → C) (t i : O) (v : Iio i → O) (x : O) :=
  (∀ j, v j < x) ∧ ∀ u : Fin n → Iio i, f (v ∘ u) x = f (v ∘ u) t

noncomputable def branch (f : (Fin n → O) → O → C) (t : O) : O → O :=
  wellFounded_lt.fix (C := fun _ : O => O)
    (fun i h => sInf {x | fits f t i (fun j => h j.val j.property) x})

theorem branch_eq (f : (Fin n → O) → O → C) (t i : O) :
    branch f t i = sInf {x | fits f t i (fun j => branch f t j.val) x} := by
  unfold branch
  rw [WellFounded.fix_eq]

noncomputable def trace (f : (Fin n → O) → O → C) (a t : O) (u : Fin n → Iio a) : C :=
  f (fun i => branch f t (u i).val) t

theorem trace_eq {f : (Fin n → O) → O → C} {a t s : O}
    (h : trace f a t = trace f a s) {i : O} (hi : i < a) :
    branch f t i = branch f s i := by
  induction i using (wellFounded_lt (α := O)).induction with
  | h i ih =>
    rw [branch_eq f t i,branch_eq f s i]
    have v : (fun j : Iio i => branch f t j.val) = fun j : Iio i => branch f s j.val :=
      funext fun j => ih j.val (mem_Iio.mp j.property) (lt_trans (mem_Iio.mp j.property) hi)
    rw [v]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,fits]
    refine and_congr Iff.rfl (forall_congr' fun u => ?_)
    have e := congrFun h (fun k => ⟨(u k).val,lt_trans (mem_Iio.mp (u k).property) hi⟩)
    change f ((fun j : Iio i => branch f t j.val) ∘ u) t =
      f ((fun j : Iio i => branch f s j.val) ∘ u) s at e
    rw [v] at e
    rw [e]

theorem long_branch (C : Type 1) [Small.{0} C] (n : ℕ) (a : O) :
    ∃ b : O, ∀ f : (Fin n → O) → O → C, ∃ t < b, ∀ i < a, branch f t i ≠ t := by
  obtain ⟨b,hb⟩ := larger (Iio a × ((Fin n → Iio a) → C))
  refine ⟨b,fun f => ?_⟩
  by_contra! h
  choose g hg he using (fun t : Iio b => h t.val t.property)
  let code := fun t : Iio b => ((⟨g t,hg t⟩ : Iio a), trace f a t.val)
  apply (not_le.mpr hb)
  apply mk_le_of_injective (f := code)
  intro t s e
  have eg : g t = g s := congrArg (fun p => p.1.val) e
  have ht : trace f a t.val = trace f a s.val := congrArg Prod.snd e
  apply Subtype.ext
  calc
    t.val = branch f t.val (g t) := (he _).symm
    _ = branch f s.val (g t) := trace_eq ht (hg t)
    _ = s.val := by rw [eg,he]

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Cardinal Set Order
variable {C : Type 1} {n : ℕ}

def Embed (l r : O) (e : O → O) :=
  (∀ i < l, e i < r) ∧ ∀ i j, i < j → j < l → e i < e j

theorem Embed.comp {l r s : O} {e g : O → O} (h : Embed r s e) (k : Embed l r g) :
    Embed l s (e ∘ g) :=
  ⟨fun _i hi => h.1 _ (k.1 _ hi), fun i j ij hj => h.2 _ _ (k.2 i j ij hj) (k.1 j hj)⟩

theorem Embed.inj {l r : O} {e : O → O} (h : Embed l r e)
    {i j : O} (hi : i < l) (hj : j < l) (eq : e i = e j) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact ((h.2 _ _ a hj).ne eq).elim
  · exact a
  · exact ((h.2 _ _ a hi).ne eq.symm).elim

theorem branch_properties {f : (Fin n → O) → O → C} {t a : O}
    (hn : ∀ i < a, branch f t i ≠ t) {i : O} (hi : i < a) :
    branch f t i < t ∧ fits f t i (fun j => branch f t j.val) (branch f t i) := by
  induction i using (wellFounded_lt (α := O)).induction with
  | h i ih =>
    have ht : fits f t i (fun j => branch f t j.val) t :=
      ⟨fun j => (ih _ (mem_Iio.mp j.property) (lt_trans (mem_Iio.mp j.property) hi)).1,
        fun _ => rfl⟩
    refine ⟨lt_of_le_of_ne ?_ (hn i hi),?_⟩
    · rw [branch_eq f t i]
      exact csInf_le' ht
    · rw [branch_eq f t i]
      exact csInf_mem (s := {x | fits f t i (fun j => branch f t j.val) x}) ⟨t,ht⟩

-- Qualitative finite-exponent Erdős–Rado theorem. No cardinal bound
-- is needed later, just a uniform input length for each output length.
theorem arrow (C : Type 1) [Small.{0} C] (n : ℕ) (l : O) :
    ∃ b : O, ∀ f : (Fin n → O) → C, ∃ e, Embed l b e ∧
      ∃ c, ∀ v : Fin n → O, StrictAnti v → (∀ i, v i < l) → f (e ∘ v) = c := by
  induction n with
  | zero =>
    refine ⟨l,fun f => ⟨id,⟨fun _ hi => hi,fun _ _ ij _ => ij⟩,f Fin.elim0,?_⟩⟩
    intro v _ _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := long_branch C n a
    refine ⟨b,fun f => ?_⟩
    let F := fun (v : Fin n → O) x => f (Fin.cons x v)
    obtain ⟨t,ht,hn⟩ := hb F
    let g := branch F t
    have ge : Embed a b g := by
      refine ⟨fun _ hi => (branch_properties hn hi).1.trans ht,?_⟩
      intro i j ij hj
      exact (branch_properties hn hj).2.1 ⟨i,ij⟩
    obtain ⟨e,he,c,hc⟩ := ha (fun u => F (g ∘ u) t)
    refine ⟨g ∘ e,ge.comp he,c,?_⟩
    intro v hv hvl
    let w := fun i : Fin n => v i.succ
    have hw : StrictAnti w := fun _ _ h => hv (Fin.succ_lt_succ_iff.mpr h)
    let u : Fin n → Iio (e (v 0)) := fun i =>
      ⟨e (w i),he.2 _ _ (hv (Fin.succ_pos i)) (hvl 0)⟩
    have heq : (g ∘ e) ∘ v = Fin.cons (g (e (v 0))) (g ∘ e ∘ w) := by
      funext i
      cases i using Fin.cases <;> simp [w]
    rw [heq]
    exact ((branch_properties hn (he.1 _ (hvl 0))).2.2 u).trans
      (hc w hw fun i => hvl i.succ)

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order
variable {d k m n : ℕ} {l r : O}

abbrev Grid (d : ℕ) := Fin d → O
abbrev Slots (d k : ℕ) := Fin d → Fin k
abbrev Frame (d k : ℕ) := Fin d → Fin k → O
abbrev Stretch (d : ℕ) := Fin d → O → O

def InBox (l : O) (x : Grid d) := ∀ i, x i < l
def Embeds (l r : O) (e : Stretch d) := ∀ i, Embed l r (e i)
def Valid (l : O) (v : Frame d k) := ∀ i, StrictAnti (v i) ∧ ∀ j, v i j < l
def act (e : Stretch d) (v : Frame d k) : Frame d k := fun i => e i ∘ v i
def item (v : Frame d k) (b : Slots d k) : Grid d := fun i => v i (b i)
def scale (e : Stretch d) (x : Grid d) : Grid d := fun i => e i (x i)

theorem Embeds.valid {e : Stretch d} (he : Embeds l r e) {v : Frame d k} (h : Valid l v) :
    Valid r (act e v) := by
  intro i
  exact ⟨fun _ _ hab => (he i).2 _ _ ((h i).1 hab) ((h i).2 _),
    fun j => (he i).1 _ ((h i).2 j)⟩

theorem Embeds.box {e : Stretch d} (he : Embeds l r e) {x : Grid d} (h : InBox l x) :
    InBox r (scale e x) :=
  fun i => (he i).1 _ (h i)

theorem Valid.box {v : Frame d k} (h : Valid l v) (b : Slots d k) : InBox l (item v b) :=
  fun i => (h i).2 (b i)

theorem Embeds.inj {e : Stretch d} (he : Embeds l r e) {x y : Grid d}
    (hx : InBox l x) (hy : InBox l y) (h : scale e x = scale e y) : x = y :=
  funext fun i => (he i).inj (hx i) (hy i) (congrFun h i)

theorem rectangle (C : Type 1) [Small.{0} C] (d k : ℕ) (l : O) :
    ∃ b : O, ∀ f : Frame d k → C, ∃ e, Embeds l b e ∧
      ∃ c, ∀ v : Frame d k, Valid l v → f (act e v) = c := by
  classical
  induction d with
  | zero =>
    refine ⟨l,fun f => ⟨Fin.elim0,fun i => Fin.elim0 i,f Fin.elim0,?_⟩⟩
    intro v _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := arrow ((Fin d → Fin k → Iio a) → C) k l
    refine ⟨max a b,fun f => ?_⟩
    let col := fun s (v : Fin d → Fin k → Iio a) =>
      f (Fin.cons s (fun i j => (v i j).val))
    obtain ⟨g,hg,y,hy⟩ := hb col
    let test := fun v : Frame d k =>
      if h : Valid a v then y (fun i j => ⟨v i j,(h i).2 j⟩) else f (fun _ _ => 0)
    obtain ⟨e,he,c,hc⟩ := ha test
    refine ⟨Fin.cons g e,?_,c,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨fun _ hj => (hg.1 _ hj).trans_le (le_max_right _ _),hg.2⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨fun _ hj => ((he i).1 _ hj).trans_le (le_max_left _ _),(he i).2⟩
    · intro v hv
      let w : Frame d k := fun i => v i.succ
      have hw : Valid l w := fun i => hv i.succ
      have H := hc w hw
      have ok := Embeds.valid he hw
      rw [show test (act e w) = y (fun i j => ⟨act e w i j,(ok i).2 j⟩) by
        simp [test,ok]] at H
      have eq : act (Fin.cons g e) v = Fin.cons (g ∘ v 0) (act e w) := by
        funext i
        cases i using Fin.cases <;> simp [act,w]
      rw [eq]
      exact (congrFun (hy (v 0) (hv 0).1 (hv 0).2)
        (fun i j => ⟨act e w i j,(ok i).2 j⟩)).trans H

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Cardinal
variable {A I : Type 1}

theorem cofinal_color {C : Type 1} [Small.{0} C] (c : O → C) :
    ∃ v, ∀ b : O, ∃ i ≥ b, c i = v := by
  by_contra! bad
  choose f hf using bad
  let s := ⨆ v, f v
  exact hf (c s) s (Ordinal.le_iSup f (c s)) rfl

-- Build as many disjoint intervals as we need.
noncomputable def spaced (f : O → O) : O → O :=
  wellFounded_lt.fix (C := fun _ : O => O)
    (fun i h => ⨆ j : Iio i, f (h j.val j.property))

theorem space_le (f : O → O) {i j : O} (h : i < j) : f (spaced f i) ≤ spaced f j := by
  have step : spaced f j = ⨆ x : Iio j, f (spaced f x.val) := by
    unfold spaced
    rw [WellFounded.fix_eq]
  rw [step]
  exact Ordinal.le_iSup (fun x : Iio j => f (spaced f x.val)) ⟨i,h⟩

theorem gap [Small.{0} I] (h : O → I → O) :
    ∃ a : O, ∀ b : O, ∃ s ≥ b, ∀ t, h s t < a ∨ b ≤ h s t := by
  by_contra! no
  choose f hf using no
  obtain ⟨l,hl⟩ := larger I
  let s := ⨆ i : Iio l, f (spaced f i.val)
  have hit (i : Iio l) : ∃ t, spaced f i.val ≤ h s t ∧ h s t < f (spaced f i.val) :=
    hf _ s (Ordinal.le_iSup (fun x : Iio l => f (spaced f x.val)) i)
  choose t ht hk using hit
  have ne {i j : Iio l} (lt : i < j) : t i ≠ t j := by
    intro eq
    have bad := (hk i).trans_le (space_le f (show i.val < j.val from lt))
    rw [eq] at bad
    exact (ht j).not_gt bad
  apply (not_le.mpr hl)
  apply mk_le_of_injective (f := t)
  intro x y e
  exact le_antisymm (le_of_not_gt fun h => ne h e.symm) (le_of_not_gt fun h => ne h e)

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Cardinal
variable {A I : Type 1}

def Rows (W : Ground A) (h : O → I → A) (a : O) (r : O → O) :=
  ∀ t, (∀ i, W.rk (h (r i) t) < a) ∨ Function.Injective (fun i => h (r i) t)

theorem selectRows [Small.{0} I] (W : Ground A) (h : O → I → A) :
    ∃ a : O, ∀ L : O, ∃ r : O → O, (∀ i, L ≤ r i) ∧ Rows W h a r := by
  classical
  obtain ⟨a,ha⟩ := gap (fun s t => W.rk (h s t))
  choose k hk heights using ha
  let col := fun b t => W.rk (h (k b) t) < a
  obtain ⟨c,hc⟩ := cofinal_color col
  choose z hz ce using hc
  refine ⟨a,fun L => ?_⟩
  let f := fun i => max L (⨆ t, succ (W.rk (h (k (z i)) t)))
  let b := fun i => max L (spaced (fun j => f (max L j)) i)
  let r := fun i => k (z (b i))
  refine ⟨r,fun i => le_trans (le_max_left _ _) (le_trans (hz (b i)) (hk _)),?_⟩
  intro t
  have low (i) : W.rk (h (r i) t) < a ↔ c t :=
    Iff.of_eq (congrFun (ce (b i)) t)
  by_cases ht : c t
  · exact Or.inl fun i => (low i).mpr ht
  right
  have inc : StrictMono (fun i => W.rk (h (r i) t)) := by
    intro i j ij
    have high : z (b j) ≤ W.rk (h (r j) t) :=
      (heights (z (b j)) t).resolve_left (fun e => ht ((low j).mp e))
    have space : f (b i) ≤ b j :=
      (space_le (fun x => f (max L x)) ij).trans (le_max_right _ _)
    have up : succ (W.rk (h (r i) t)) ≤ f (b i) :=
      (Ordinal.le_iSup (fun x => succ (W.rk (h (r i) x))) t).trans (le_max_right _ _)
    exact (succ_le_iff.mp up).trans_le (space.trans ((hz (b j)).trans high))
  exact fun i j e => inc.injective (congrArg W.rk e)

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Filter

variable {n m : ℕ}

abbrev Index := ℕ →₀ ℤ

def half (n : ℕ) := 2*n+1
def width (n : ℕ) := 2*half n

def Core (n : ℕ) (g : Index) :=
  (∀ i ≥ n, g i = 0) ∧ ∀ i, -(n : ℤ) ≤ g i ∧ g i ≤ n

def Fits (n : ℕ) (g : Index) :=
  (∀ i ≥ n, g i = 0) ∧ ∀ i, -(3*(n : ℤ)+1) ≤ g i ∧ g i ≤ n

def slot (n : ℕ) (g : Index) (i : Fin n) : Fin (width n) :=
  ⟨min ((n : ℤ) - g i).toNat (width n - 1),by unfold width half; omega⟩

def offset (n : ℕ) : Index :=
  Finsupp.mk (Finset.range n) (fun i => if i < n then -(half n : ℤ) else 0)
    (by intro i; simp only [Finset.mem_range]; unfold half; split <;> omega)

noncomputable def newShift (n : ℕ) : Index := Finsupp.single n (-1)

variable {g : Index}

theorem Core.fits (h : Core n g) : Fits n g :=
  ⟨h.1,fun i => by have := h.2 i;omega⟩

theorem Fits.inc (h : Fits n g) (e : n ≤ m) : Fits m g :=
  ⟨fun i hi => h.1 i (e.trans hi),fun i => by have := h.2 i;omega⟩

theorem core_eventually (g : Index) : ∀ᶠ n in atTop, Core n g := by
  have all : ∀ᶠ n in atTop, ∀ i ∈ g.support, i < n ∧ -(n : ℤ) ≤ g i ∧ g i ≤ n := by
    apply (Finset.eventually_all _).mpr
    intro i _
    exact (eventually_gt_atTop (max i (g i).natAbs)).mono fun n hn => by omega
  refine all.mono fun n h => ⟨?_,?_⟩
  · intro i hi
    by_contra ne
    exact (h i (Finsupp.mem_support_iff.mpr ne)).1.not_ge hi
  · intro i
    by_cases e : g i = 0
    · omega
    · exact (h i (Finsupp.mem_support_iff.mpr e)).2

theorem off_apply (n i : ℕ) : offset n i = if i < n then -(half n : ℤ) else 0 := rfl

theorem Core.off (h : Core n g) : Fits n (g + offset n) := by
  constructor
  · intro i hi
    simp [off_apply,hi.not_gt,h.1 i hi]
  · intro i
    have := h.2 i
    rw [Finsupp.add_apply,off_apply]
    unfold half
    split <;> omega

theorem Core.next (h : Core n g) : Fits (n+1) (g + newShift n) := by
  constructor
  · intro i hi
    simp [newShift,h.1 i (by omega),show n ≠ i by omega]
  · intro i
    have := h.2 i
    rw [Finsupp.add_apply,newShift,Finsupp.single_apply]
    split <;> omega

theorem Fits.value (h : Fits n g) (i : Fin n) :
    ((slot n g i).val : ℤ) = (n : ℤ) - g i := by
  have := h.2 i
  unfold slot width half
  simp only
  omega

theorem Core.front (h : Core n g) (i : Fin n) : (slot n g i).val < half n := by
  have := h.fits.value i
  have := h.2 i
  unfold half
  omega

theorem Core.back (h : Core n g) (i : Fin n) : half n ≤ (slot n (g + offset n) i).val := by
  have eq := h.off.value i
  rw [Finsupp.add_apply,off_apply,if_pos i.isLt] at eq
  have := h.2 i
  unfold half at *
  omega

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Filter

variable {n m : ℕ}

def raiseSlot (j : Fin (width n)) : Fin (width (n+1)) :=
  ⟨j.val+1, by have := j.isLt; unfold width half at *; omega⟩

def firstRow (n : ℕ) : Fin (width (n+1)) := ⟨n+1,by unfold width half;omega⟩

def secondRow (n : ℕ) : Fin (width (n+1)) := ⟨n+2,by unfold width half;omega⟩

variable {g : Index}

theorem Fits.old (h : Fits n g) (i : Fin n) :
    slot (n+1) g i.castSucc = raiseSlot (slot n g i) := by
  have left := (h.inc (show n ≤ n+1 by omega)).value i.castSucc
  have right := h.value i
  rw [Fin.val_castSucc] at left
  apply Fin.ext
  change _ = (slot _ _ _).val+1
  omega

theorem Fits.last (h : Fits n g) : slot (n+1) g (Fin.last n) = firstRow n := by
  have eq := (h.inc (show n ≤ n+1 by omega)).value (Fin.last n)
  rw [Fin.val_last,h.1 n le_rfl] at eq
  apply Fin.ext
  change _ = n+1
  omega

theorem Core.side (h : Core n g) (i : Fin n) :
    slot (n+1) (g + newShift n) i.castSucc = raiseSlot (slot n g i) := by
  have left := h.next.value i.castSucc
  have right := h.fits.value i
  rw [Fin.val_castSucc,Finsupp.add_apply,newShift,Finsupp.single_eq_of_ne i.isLt.ne] at left
  unfold newShift
  apply Fin.ext
  change _ = (slot _ _ _).val+1
  omega

theorem Core.other (h : Core n g) :
    slot (n+1) (g + newShift n) (Fin.last n) = secondRow n := by
  have eq := h.next.value (Fin.last n)
  rw [Fin.val_last,Finsupp.add_apply,newShift,Finsupp.single_eq_same,h.1 n le_rfl] at eq
  unfold newShift
  apply Fin.ext
  change _ = n+2
  omega

def standard (n : ℕ) : Frame n (width n) :=
  fun _ j => ((width n - 1 - j.val : ℕ) : O)

theorem standard_lt (i : Fin n) (j : Fin (width n)) : standard n i j < (width n : O) := by
  apply Nat.cast_lt.mpr
  have := j.isLt
  omega

theorem standard_valid : Valid (width n : O) (standard n) := by
  refine fun i => ⟨?_,standard_lt i⟩
  intro j k h
  apply Nat.cast_lt.mpr
  omega

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}

inductive Tm (X : Type*) where
  | c (x : X)
  | gen (g : Index)
  | app {k : ℕ} (φ : Fm (k+1)) (u : Fin k → Tm X)

abbrev Sk (A : Type 1) := ∀ {k : ℕ}, Fm (k+1) → (Fin k → A) → A

def evalT (S : Sk A) (v : Index → A) : Tm A → A
  | .c x => x
  | .gen g => v g
  | .app φ u => S φ (fun i => evalT S v (u i))

noncomputable def shift (t : Index) : Tm A → Tm A
  | .c x => .c x
  | .gen g => .gen (g+t)
  | .app φ u => .app φ (fun i => shift t (u i))

def Uses (R : Index → Prop) : Tm A → Prop
  | .c _ => True
  | .gen g => R g
  | .app _ u => ∀ i, Uses R (u i)

def Bdd (W : Ground A) (α : O) : Tm A → Prop
  | .c x => W.rk x < α
  | .gen _ => True
  | .app _ u => ∀ i, Bdd W α (u i)

theorem shift_zero (x : Tm A) : shift 0 x = x := by
  induction x with
  | c _ => rfl
  | gen _ => simp [shift]
  | app _ _ ih => simp only [shift,ih]

theorem shift_shift (s t : Index) (x : Tm A) : shift s (shift t x) = shift (t+s) x := by
  induction x with
  | c _ => rfl
  | gen _ => simp [shift,add_assoc]
  | app _ _ ih => simp only [shift,ih]

theorem eval_shift (S : Sk A) (v : Index → A) (t : Index) (x : Tm A) :
    evalT S v (shift t x) = evalT S (fun g => v (g+t)) x := by
  induction x with
  | c _ => rfl
  | gen _ => rfl
  | app _ _ ih => simp only [shift,evalT,ih]

variable {R R' : Index → Prop} {x : Tm A}

theorem Bdd.mono (h : Bdd W α x) (e : α ≤ β) : Bdd W β x := by
  induction x with
  | c _ => exact lt_of_lt_of_le h e
  | gen _ => trivial
  | app _ _ ih => exact fun i => ih i (h i)

theorem Bdd.shifted (h : Bdd W α x) (t : Index) : Bdd W α (shift t x) := by
  induction x with
  | c _ => exact h
  | gen _ => trivial
  | app _ _ ih => exact fun i => ih i (h i)

theorem Uses.mono (h : Uses R x) (e : ∀ g, R g → R' g) : Uses R' x := by
  induction x with
  | c _ => trivial
  | gen g => exact e g h
  | app _ _ ih => exact fun i => ih i (h i)

theorem Uses.shifted (h : Uses R x) (t : Index) (e : ∀ g, R g → R' (g+t)) :
    Uses R' (shift t x) := by
  induction x with
  | c _ => trivial
  | gen g => exact e g h
  | app _ _ ih => exact fun i => ih i (h i)

theorem Uses.change (h : Uses R x) {u v : Index → A} (S : Sk A)
    (e : ∀ g, R g → u g = v g) : evalT S u x = evalT S v x := by
  induction x with
  | c _ => rfl
  | gen g => exact e g h
  | app φ w ih =>
    rw [evalT,evalT]
    exact congrArg (S φ) (funext fun i => ih i (h i))

theorem uses_core (x : Tm A) : ∀ᶠ n in atTop, Uses (Core n) x := by
  induction x with
  | c _ => exact Eventually.of_forall fun _ => trivial
  | gen g => exact core_eventually g
  | app _ u ih =>
    simp only [Uses]
    exact eventually_all.mpr ih

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}

abbrev Low (W : Ground A) (α : O) := {t : Tm A // Bdd W α t}

def liftTm {X : Type} (W : Ground A) (α : O) (e : X → {x // W.rk x < α}) :
    Tm X → Low W α
  | .c x => ⟨.c (e x).val,(e x).property⟩
  | .gen g => ⟨.gen g,trivial⟩
  | .app φ u => ⟨.app φ (fun i => (liftTm W α e (u i)).val),
      fun i => (liftTm W α e (u i)).property⟩

theorem liftTm_onto {X : Type} (e : X ≃ {x // W.rk x < α}) :
    Function.Surjective (liftTm W α e) := by
  rintro ⟨t,h⟩
  induction t with
  | c x =>
    let a : {x // W.rk x < α} := ⟨x,h⟩
    refine ⟨.c (e.symm a),Subtype.ext ?_⟩
    change Tm.c (e (e.symm a)).val = Tm.c x
    rw [e.apply_symm_apply]
  | gen g => exact ⟨.gen g,rfl⟩
  | app φ u ih =>
    choose v hv using fun i => ih i (h i)
    refine ⟨.app φ v,Subtype.ext ?_⟩
    change Tm.app φ (fun i => (liftTm W α e (v i)).val) = Tm.app φ u
    simp only [hv]

instance lowSmall (W : Ground A) (α : O) : Small.{0} (Low W α) := by
  let _ := W.small α
  exact small_of_surjective (liftTm_onto (W := W) (α := α)
    (equivShrink.{0} {x // W.rk x < α}).symm)

abbrev Palette (W : Ground A) (α : O) := Low W α → Low W α → Prop × Prop

def color (W : Ground A) (S : Sk A) (α : O) (v : Index → A) : Palette W α :=
  fun t u => (evalT S v t.val = evalT S v u.val, W.E (evalT S v t.val) (evalT S v u.val))

variable {S : Sk A} {t u : Tm A} {v w : Index → A}

theorem agree_eq (h : color W S α v = color W S α w) (ht : Bdd W α t) (hu : Bdd W α u) :
    evalT S v t = evalT S v u ↔ evalT S w t = evalT S w u :=
  Iff.of_eq (congrArg Prod.fst (congrFun (congrFun h ⟨t,ht⟩) ⟨u,hu⟩))

theorem agree_mem (h : color W S α v = color W S α w) (ht : Bdd W α t) (hu : Bdd W α u) :
    W.E (evalT S v t) (evalT S v u) ↔ W.E (evalT S w t) (evalT S w u) :=
  Iff.of_eq (congrArg Prod.snd (congrFun (congrFun h ⟨t,ht⟩) ⟨u,hu⟩))

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

abbrev ArrayAt (A : Type 1) (n : ℕ) := Grid n → A
abbrev Display (n : ℕ) := Frame n (width n)

def assign (H : ArrayAt A n) (F : Display n) (g : Index) := H (item F (slot n g))

def Rich (W : Ground A) (S : Sk A) (n : ℕ) (α : O) (v : Index → A) :=
  ∀ l : O, ∃ H : ArrayAt A n, ∀ F : Display n, Valid l F →
    color W S α (assign H F) = color W S α v

-- One actual placement represents the same atomic diagram on grids
-- of arbitrarily large sides. Q carries extra requirements which only
-- need to hold at the chosen placement.
theorem obtainRich (W : Ground A) (S : Sk A) (n : ℕ) (α : O) (Q : (Index → A) → Prop)
    (raw : ∀ l : O, ∃ H : ArrayAt A n, ∀ F : Display n, Valid l F → Q (assign H F)) :
    ∃ v, Rich W S n α v ∧ Q v := by
  have normal (l : O) : ∃ v, Q v ∧ ∃ H : ArrayAt A n, ∀ F : Display n, Valid l F →
      color W S α (assign H F) = color W S α v := by
    let a : O := max (width n : O) l
    obtain ⟨b,hb⟩ := rectangle (Palette W α) n (width n) a
    obtain ⟨H,hH⟩ := raw b
    obtain ⟨e,he,c,hc⟩ := hb (fun F => color W S α (assign H F))
    have ok : Valid a (standard n) := fun i => ⟨(standard_valid i).1,
      fun j => (standard_lt i j).trans_le (le_max_left _ _)⟩
    refine ⟨assign H (act e (standard n)),hH _ (he.valid ok),H ∘ scale e,?_⟩
    intro F hf
    have fa : Valid a F := fun i => ⟨(hf i).1,fun j => ((hf i).2 j).trans_le (le_max_right _ _)⟩
    exact (hc F fa).trans (hc _ ok).symm
  choose v hv H hH using normal
  obtain ⟨c,hc⟩ := cofinal_color (fun i => color W S α (v i))
  obtain ⟨i,_,hi⟩ := hc 0
  refine ⟨v i,fun l => ?_,hv i⟩
  obtain ⟨j,hj,e⟩ := hc l
  refine ⟨H j,fun F hf => ?_⟩
  exact (hH j F (fun t => ⟨(hf t).1,fun s => ((hf t).2 s).trans_le hj⟩)).trans
    (e.trans hi.symm)

noncomputable def unitStep : Index := Finsupp.single 0 1

theorem firstRich (W : Ground A) (S : Sk A) :
    ∃ v, Rich W S 1 1 v ∧ v 0 ≠ v unitStep := by
  apply obtainRich
  intro l
  refine ⟨fun x => W.idx (x 0),?_⟩
  intro F h e
  have eq := congrArg W.rk e
  change W.rk (W.idx (F 0 (slot 1 0 0))) = W.rk (W.idx (F 0 (slot 1 unitStep 0))) at eq
  rw [W.height,W.height] at eq
  have lt : slot 1 unitStep 0 < slot 1 0 0 := by
    change (slot 1 unitStep 0).val < (slot 1 0 0).val
    simp [slot,unitStep,width,half]
  exact ((h 0).1 lt).ne eq

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order
variable {d k m n : ℕ} {l r : O}

def pad (n : ℕ) (i : O) := (width n : O) + i

def oldFrame (F : Display (n+1)) : Display n :=
  fun i j => pad n (F i.castSucc (raiseSlot j))

-- A mixed frame puts the used coordinates above a fixed reference
-- configuration. This makes its back half independent of F.
def mixed (F : Display (n+1)) : Display n :=
  fun i j => if j.val < half n then oldFrame F i j else standard n i j

theorem pad_lt {x : O} (n : ℕ) (lt : x < l) : pad n x < pad n l :=
  (Ordinal.isNormal_add_right (width n)).strictMono lt

theorem old_valid {F : Display (n+1)} (h : Valid l F) {s : O} (hs : pad n l ≤ s) :
    Valid s (oldFrame F) := by
  intro i
  constructor
  · intro j k jk
    have up : raiseSlot j < raiseSlot k := Nat.succ_lt_succ jk
    exact pad_lt n ((h i.castSucc).1 up)
  · exact fun j => (pad_lt n ((h i.castSucc).2 (raiseSlot j))).trans_le hs

theorem mixed_valid {F : Display (n+1)} (h : Valid l F) {s : O} (hs : pad n l ≤ s) :
    Valid s (mixed F) := by
  have ho := old_valid h hs
  have low (i : Fin n) (j : Fin (width n)) : standard n i j < s :=
    (standard_lt i j).trans_le (le_trans le_self_add hs)
  intro i
  constructor
  · intro j k jk
    unfold mixed
    split_ifs with c d d
    · exact (ho i).1 jk
    · omega
    · exact (standard_lt i k).trans_le le_self_add
    · exact (standard_valid i).1 jk
  · intro j
    unfold mixed
    split
    · exact (ho i).2 _
    · exact low i _

theorem first_ne_second {F : Display (n+1)} (h : Valid l F) :
    F (Fin.last n) (firstRow n) ≠ F (Fin.last n) (secondRow n) :=
  ((h _).1 (show firstRow n < secondRow n from Nat.lt_succ_self _)).ne'

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

def assemble (H : O → ArrayAt A n) (r : O → O) : ArrayAt A (n+1) :=
  fun x => H (r (x (Fin.last n))) (fun i => pad n (x i.castSucc))

def row₀ (r : O → O) (F : Display (n+1)) := r (F (Fin.last n) (firstRow n))
def row₁ (r : O → O) (F : Display (n+1)) := r (F (Fin.last n) (secondRow n))

variable (H : O → ArrayAt A n) (r : O → O) (F : Display (n+1)) {x : Tm A}

theorem read_old (h : Uses (Fits n) x) :
    evalT S (assign (assemble H r) F) x =
      evalT S (assign (H (row₀ r F)) (oldFrame F)) x := by
  apply h.change
  intro g hg
  change H (r (F (Fin.last n) (slot (n+1) g (Fin.last n))))
      (fun i => pad n (F i.castSucc (slot (n+1) g i.castSucc))) = _
  simp only [hg.last,hg.old]
  rfl

theorem read_next (h : Uses (Core n) x) :
    evalT S (assign (assemble H r) F) (shift (newShift n) x) =
      evalT S (assign (H (row₁ r F)) (oldFrame F)) x := by
  rw [eval_shift]
  apply h.change
  intro g hg
  change H (r (F (Fin.last n) (slot (n+1) (g + newShift n) (Fin.last n))))
      (fun i => pad n (F i.castSucc (slot (n+1) (g + newShift n) i.castSucc))) = _
  simp only [hg.other,hg.side]
  rfl

theorem read_front (h : Uses (Core n) x) (i : O) :
    evalT S (assign (H i) (oldFrame F)) x = evalT S (assign (H i) (mixed F)) x := by
  apply h.change
  intro g hg
  unfold assign
  congr 1
  funext j
  exact (if_pos (hg.front j)).symm

theorem read_back (h : Uses (Core n) x) (i : O) :
    evalT S (assign (H i) (mixed F)) (shift (offset n) x) =
      evalT S (assign (H i) (standard n)) (shift (offset n) x) := by
  rw [eval_shift,eval_shift]
  apply h.change
  intro g hg
  unfold assign
  congr 1
  funext j
  exact if_neg (hg.back j).not_gt

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

def StableStep (W : Ground A) (S : Sk A) (n : ℕ) (α : O) (v w : Index → A) :=
  ∀ t u, Bdd W α t → Bdd W α u → Uses (Fits n) t → Uses (Fits n) u →
    (evalT S v t = evalT S v u ↔ evalT S w t = evalT S w u) ∧
    (W.E (evalT S v t) (evalT S v u) ↔ W.E (evalT S w t) (evalT S w u))

def Separate (W : Ground A) (S : Sk A) (n : ℕ) (α β : O) (v w : Index → A) :=
  ∀ t, Bdd W α t → Uses (Core n) t →
    evalT S v t = evalT S v (shift (offset n) t) →
    W.rk (evalT S w t) < β ∨ evalT S w t ≠ evalT S w (shift (newShift n) t)

noncomputable def refValue (S : Sk A) (H : O → ArrayAt A n) (i : O) (t : Low W α) :=
  evalT S (assign (H i) (standard n)) (shift (offset n) t.val)

theorem extendRich (hv : Rich W S n α v) :
    ∃ β > α, ∃ w, Rich W S (n+1) β w ∧
      StableStep W S n α v w ∧ Separate W S n α β v w := by
  choose H hH using hv
  let h := refValue (W := W) (α := α) S H
  obtain ⟨γ,hγ⟩ := selectRows W h
  let β := max γ (succ α)
  refine ⟨β,lt_of_lt_of_le (lt_succ α) (le_max_right _ _),?_⟩
  apply obtainRich W S (n+1) β (fun w => StableStep W S n α v w ∧ Separate W S n α β v w)
  intro l
  obtain ⟨r,hr,rh⟩ := hγ (pad n l)
  refine ⟨assemble H r,fun F hf => ⟨?_,?_⟩⟩
  · intro t u ht hu ft fu
    have eq := hH (row₀ r F) (oldFrame F) (old_valid hf (hr _))
    rw [read_old H r F ft,read_old H r F fu]
    exact ⟨(agree_eq eq ht hu).symm,(agree_mem eq ht hu).symm⟩
  · intro t ht ft eq
    have determine (i : O) :
        evalT S (assign (H (r i)) (oldFrame F)) t = h (r i) ⟨t,ht⟩ := by
      have c := hH (r i) (mixed F) (mixed_valid hf (hr _))
      rw [read_front H F ft]
      exact ((agree_eq c ht (ht.shifted _)).mpr eq).trans (read_back H F ft _)
    rw [read_old H r F (ft.mono fun _ hg => hg.fits),read_next H r F ft]
    unfold row₀ row₁
    rw [determine,determine]
    rcases rh ⟨t,ht⟩ with low|inj
    · exact Or.inl ((low _).trans_le (le_max_left _ _))
    · exact Or.inr fun e => first_ne_second hf (inj e)

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

def margin (n : ℕ) (a : Index) : Display n := fun i j =>
  ((((width n : ℤ) + n - j.val - a i).toNat) : O)

theorem margin_valid {a : Index} (h : Core n a) :
    Valid ((width n + 2*n + 1 : ℕ) : O) (margin n a) := by
  intro i
  have hi := h.2 i
  constructor
  · intro j k jk
    apply Nat.cast_lt.mpr
    omega
  · intro j
    apply Nat.cast_lt.mpr
    omega

theorem zeroCore (n : ℕ) : Core n 0 := by
  constructor
  · intro i _
    rfl
  · intro i
    change -(n : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ n
    omega

theorem margin_value {a g : Index} (hg : Core n g) (hs : Core n (g+a)) (i : Fin n) :
    margin n 0 i (slot n g i) = margin n a i (slot n (g+a) i) := by
  have eq := hg.fits.value i
  have eq' := hs.fits.value i
  rw [Finsupp.add_apply] at eq'
  unfold margin
  have z : (0 : Index) i = 0 := rfl
  congr 2
  omega

def Joint (n : ℕ) (a g : Index) := Core n g ∧ Core n (g+a)

theorem joint_eventually (a : Index) (x : Tm A) :
    ∀ᶠ n in atTop, Uses (Joint n a) x := by
  induction x with
  | c _ => exact Eventually.of_forall fun _ => trivial
  | gen g => exact (core_eventually g).and (core_eventually (g+a))
  | app _ _ ih =>
    simp only [Uses]
    exact eventually_all.mpr ih

theorem shift_agree {a : Index} {x : Tm A}
    (hx : Uses (Joint n a) x) (H : ArrayAt A n) :
    evalT S (assign H (margin n 0)) x = evalT S (assign H (margin n a)) (shift a x) := by
  rw [eval_shift]
  apply hx.change
  intro g hg
  exact congrArg H (funext fun i => margin_value hg.1 hg.2 i)

theorem shift_comparison (hv : Rich W S n α v) {a : Index} (ha : Core n a)
    {x y : Tm A} (bx : Bdd W α x) (by' : Bdd W α y)
    (hx : Uses (Joint n a) x) (hy : Uses (Joint n a) y) :
    (evalT S v (shift a x) = evalT S v (shift a y) ↔ evalT S v x = evalT S v y) ∧
    (W.E (evalT S v (shift a x)) (evalT S v (shift a y)) ↔ W.E (evalT S v x) (evalT S v y)) := by
  obtain ⟨H,hH⟩ := hv ((width n + 2*n + 1 : ℕ) : O)
  have l := hH _ (margin_valid ha)
  have r := hH _ (margin_valid (zeroCore n))
  rw [←agree_eq l (bx.shifted a) (by'.shifted a),←agree_mem l (bx.shifted a) (by'.shifted a),
    ←agree_eq r bx by',←agree_mem r bx by',shift_agree hx,shift_agree hy]
  exact ⟨Iff.rfl,Iff.rfl⟩

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

structure Layer (W : Ground A) (S : Sk A) (n : ℕ) where
  height : O
  pts : Index → A
  rich : Rich W S n height pts

def Extends (x : Layer W S n) (y : Layer W S (n+1)) :=
  x.height < y.height ∧ StableStep W S n x.height x.pts y.pts ∧
    Separate W S n x.height y.height x.pts y.pts

theorem further (x : Layer W S n) : ∃ y, Extends x y := by
  obtain ⟨β,lt,w,h,r⟩ := extendRich x.rich
  exact ⟨⟨β,w,h⟩,lt,r⟩

noncomputable def chain (x : Layer W S 1) : ∀ k : ℕ, Layer W S (k+1)
  | 0 => x
  | k+1 => (further (chain x k)).choose

structure Tower (W : Ground A) (S : Sk A) where
  stage : ∀ k : ℕ, Layer W S (k+1)
  starts : (stage 0).pts 0 ≠ (stage 0).pts unitStep
  next : ∀ k, Extends (stage k) (stage (k+1))

theorem tower_exists (W : Ground A) (S : Sk A) : Nonempty (Tower W S) := by
  obtain ⟨v,r,h⟩ := firstRich W S
  let x : Layer W S 1 := ⟨1,v,r⟩
  refine ⟨chain x,h,fun k => ?_⟩
  exact (further (chain x k)).choose_spec

namespace Tower

variable (D : Tower W S)

noncomputable def cap := ⨆ i, (D.stage i).height

def read (i : ℕ) := evalT S (D.stage i).pts

def InUse (i : ℕ) (t : Tm A) :=
  Bdd W (D.stage i).height t ∧ Uses (Fits (i+1)) t

theorem height_lt (i : ℕ) : (D.stage i).height < D.cap :=
  (D.next i).1.trans_le (Ordinal.le_iSup (fun j => (D.stage j).height) (i+1))

theorem asc : StrictMono (fun i => (D.stage i).height) :=
  strictMono_nat_of_lt_succ fun i => (D.next i).1

theorem increase {t : Tm A} (h : D.InUse n t) (e : n ≤ m) : D.InUse m t :=
  ⟨h.1.mono (D.asc.monotone e),h.2.mono fun _ hg => hg.inc (Nat.succ_le_succ e)⟩

theorem eventually_bdd (t : Tm A) (h : Bdd W D.cap t) :
    ∀ᶠ i in atTop, Bdd W (D.stage i).height t := by
  induction t with
  | c x =>
    obtain ⟨j,hj⟩ := (Ordinal.lt_iSup_iff (f := fun i => (D.stage i).height)).mp h
    exact (eventually_ge_atTop j).mono fun _ e => hj.trans_le (D.asc.monotone e)
  | gen g => exact Eventually.of_forall fun _ => trivial
  | app φ u ih =>
    simp only [Bdd]
    exact eventually_all.mpr fun i => ih i (h i)

theorem after_succ {R : ℕ → Prop} (h : ∀ᶠ i in atTop, R i) :
    ∀ᶠ i in atTop, R (i+1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop k).mono fun i hi => hk (i+1) (by omega)

theorem eventually_inUse (t : Low W D.cap) : ∀ᶠ i in atTop, D.InUse i t.val :=
  (D.eventually_bdd _ t.property).and ((after_succ (uses_core t.val)).mono fun _ h =>
    h.mono fun _ hg => hg.fits)

end Tower

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

namespace Tower

variable (D : Tower W S)

def Same (x y : Low W D.cap) := ∀ᶠ i in atTop, D.read i x.val = D.read i y.val

def Rel (x y : Low W D.cap) := ∀ᶠ i in atTop, W.E (D.read i x.val) (D.read i y.val)

theorem comparison {x y : Tm A} (h : D.InUse n x) (k : D.InUse n y) (l : n ≤ m) :
    (D.read n x = D.read n y ↔ D.read m x = D.read m y) ∧
    (W.E (D.read n x) (D.read n y) ↔ W.E (D.read m x) (D.read m y)) := by
  induction m, l using Nat.le_induction with
  | base => exact ⟨Iff.rfl,Iff.rfl⟩
  | succ i hi ih =>
    have u := D.increase h hi
    have v' := D.increase k hi
    have res := (D.next i).2.1 _ _ u.1 v'.1 u.2 v'.2
    exact ⟨ih.1.trans res.1, ih.2.trans res.2⟩

theorem same_at {x y : Low W D.cap} (h : D.InUse n x.val) (k : D.InUse n y.val) :
    D.Same x y ↔ D.read n x.val = D.read n y.val := by
  constructor
  · intro e
    obtain ⟨m,hm,hh⟩ := ((eventually_ge_atTop n).and e).exists
    exact (D.comparison h k hm).1.mpr hh
  · intro e
    exact (eventually_ge_atTop n).mono fun _ hm => (D.comparison h k hm).1.mp e

theorem rel_at {x y : Low W D.cap} (h : D.InUse n x.val) (k : D.InUse n y.val) :
    D.Rel x y ↔ W.E (D.read n x.val) (D.read n y.val) := by
  constructor
  · intro e
    obtain ⟨m,hm,hh⟩ := ((eventually_ge_atTop n).and e).exists
    exact (D.comparison h k hm).2.mpr hh
  · intro e
    exact (eventually_ge_atTop n).mono fun _ hm => (D.comparison h k hm).2.mp e

def eqv : Setoid (Low W D.cap) where
  r := D.Same
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun {_ _} h => Eventually.mono h fun _ e => e.symm,
    fun {_ _ _} h k => (Eventually.and h k).mono fun _ e => e.1.trans e.2⟩

abbrev Model := Quotient D.eqv

def obj : Low W D.cap → D.Model := Quotient.mk D.eqv

theorem mk_onto : Function.Surjective D.obj := Quotient.mk_surjective

instance modelSmall : Small.{0} D.Model := small_of_surjective D.mk_onto

theorem eq_mk (x y : Low W D.cap) : D.obj x = D.obj y ↔ D.Same x y := Quotient.eq

def mem : D.Model → D.Model → Prop := Quotient.lift₂ D.Rel (by
  intro x y x' y' h k
  change D.Same x x' at h
  change D.Same y y' at k
  apply propext
  unfold Rel
  exact eventually_congr ((Eventually.and h k).mono fun i e => by rw [e.1,e.2]))

theorem mem_mk (x y : Low W D.cap) : D.mem (D.obj x) (D.obj y) ↔ D.Rel x y := Iff.rfl

end Tower

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

namespace Tower

variable (D : Tower W S)

noncomputable def move (a : Index) (x : Low W D.cap) : Low W D.cap :=
  ⟨shift a x.val,x.property.shifted _⟩

theorem invariant (a : Index) (x y : Low W D.cap) :
    (D.Same (D.move a x) (D.move a y) ↔ D.Same x y) ∧
    (D.Rel (D.move a x) (D.move a y) ↔ D.Rel x y) := by
  have event := ((D.eventually_bdd _ x.property).and (D.eventually_bdd _ y.property)).and
    ((after_succ (core_eventually a)).and ((after_succ (joint_eventually a x.val)).and
      (after_succ (joint_eventually a y.val))))
  constructor
  · exact eventually_congr (event.mono fun i h => (shift_comparison (D.stage i).rich
      h.2.1 h.1.1 h.1.2 h.2.2.1 h.2.2.2).1)
  · exact eventually_congr (event.mono fun i h => (shift_comparison (D.stage i).rich
      h.2.1 h.1.1 h.1.2 h.2.2.1 h.2.2.2).2)

noncomputable def action (a : Index) : D.Model → D.Model :=
  Quotient.map (D.move a) (fun _ _ => (D.invariant a _ _).1.mpr)

theorem action_obj (a : Index) (t : Low W D.cap) :
    D.action a (D.obj t) = D.obj (D.move a t) := rfl

theorem act_add (a b : Index) (x : D.Model) :
    D.action a (D.action b x) = D.action (b+a) x := by
  obtain ⟨t,rfl⟩ := D.mk_onto x
  exact congrArg D.obj (Subtype.ext (shift_shift a b t.val))

theorem act_zero (x : D.Model) : D.action 0 x = x := by
  obtain ⟨t,rfl⟩ := D.mk_onto x
  exact congrArg D.obj (Subtype.ext (shift_zero t.val))

theorem act_inv (a : Index) (x : D.Model) : D.action (-a) (D.action a x) = x := by
  rw [act_add,add_neg_cancel,act_zero]

theorem act_bijective (a : Index) : Function.Bijective (D.action a) := by
  refine ⟨Function.LeftInverse.injective (D.act_inv a),fun x => ⟨D.action (-a) x,?_⟩⟩
  rw [act_add,neg_add_cancel,act_zero]

theorem pres_mem (a : Index) (x y : D.Model) :
    D.mem (D.action a x) (D.action a y) ↔ D.mem x y := by
  obtain ⟨s,rfl⟩ := D.mk_onto x
  obtain ⟨t,rfl⟩ := D.mk_onto y
  exact (D.invariant a s t).2

theorem is_auto : Auto D.mem (D.action unitStep) := by
  let t : Low W D.cap := ⟨.gen 0,trivial⟩
  let u : Low W D.cap := ⟨.gen unitStep,trivial⟩
  refine ⟨D.act_bijective _,⟨D.obj t,fun e => D.starts ?_⟩,D.pres_mem _⟩
  have core : Core 1 unitStep := by
    unfold unitStep
    constructor
    · intro i hi
      simp [show i ≠ 0 by omega]
    · intro i
      simp only [Finsupp.single_apply]
      split <;> omega
  have aux : D.move unitStep t = u :=
    Subtype.ext (congrArg Tm.gen (zero_add unitStep))
  rw [action_obj,aux] at e
  exact (D.same_at (x := t) (y := u) (n := 0) ⟨trivial,(zeroCore 1).fits⟩
    ⟨trivial,core.fits⟩).mp ((D.eq_mk t u).mp e.symm)

end Tower

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

namespace Tower

variable (D : Tower W S)

def constTm (b : A) (hb : W.rk b < D.cap) : Low W D.cap := ⟨.c b,hb⟩

def literal (b : A) (hb : W.rk b < D.cap) : D.Model := D.obj (D.constTm b hb)

theorem low_value {t : Low W D.cap} (h : D.InUse n t.val)
    (hl : W.rk (D.read n t.val) < (D.stage n).height) :
    D.obj t = D.literal (D.read n t.val) (hl.trans (D.height_lt _)) := by
  apply (D.eq_mk _ _).mpr
  exact (D.same_at (x := t) (y := D.constTm _ (hl.trans (D.height_lt _))) h
    ⟨hl,trivial⟩).mpr rfl

theorem fixed (x : Low W D.cap) (hx : ∀ a, D.action a (D.obj x) = D.obj x) :
    ∃ (b : A) (hb : W.rk b < D.cap), D.obj x = D.literal b hb := by
  obtain ⟨i,bdd,core⟩ := ((D.eventually_bdd _ x.property).and
    (after_succ (uses_core x.val))).exists
  let d := i+1
  have h : D.InUse i x.val := ⟨bdd,core.mono fun _ hg => hg.fits⟩
  have h' : D.InUse i (D.move (offset d) x).val :=
    ⟨bdd.shifted _,core.shifted _ fun _ hg => hg.off⟩
  have eq := (D.same_at h h').mp ((D.eq_mk _ _).mp (hx (offset d)).symm)
  have k := D.increase h (Nat.le_succ i)
  rcases (D.next i).2.2 x.val bdd core eq with low|ne
  · exact ⟨_,_,D.low_value k low⟩
  · have k' : D.InUse (i+1) (D.move (newShift d) x).val :=
      ⟨k.1.shifted _,core.shifted _ fun _ hg => hg.next⟩
    exact (ne ((D.same_at k k').mp ((D.eq_mk _ _).mp (hx (newShift d)).symm))).elim

theorem mem_literal {x y : A} (hx : W.rk x < D.cap) (hy : W.rk y < D.cap) :
    D.mem (D.literal x hx) (D.literal y hy) ↔ W.E x y := by
  exact ⟨fun h => (Eventually.exists (f := atTop) (p := fun _ : ℕ => W.E x y) h).choose_spec,
    fun h => Eventually.of_forall (f := atTop) (p := fun _ : ℕ => W.E x y) fun _ => h⟩

theorem covered (x : D.Model) {b : A} (hb : W.rk b < D.cap)
    (mem : D.mem x (D.literal b hb)) :
    ∃ (c : A) (hc : W.rk c < D.cap), x = D.literal c hc := by
  obtain ⟨t,rfl⟩ := D.mk_onto x
  let y := D.constTm b hb
  obtain ⟨i,h,k⟩ := ((D.eventually_inUse t).and (D.eventually_inUse y)).exists
  have hy : W.rk b < (D.stage i).height := k.1
  have ht : W.E (D.read i t.val) b := (D.rel_at h k).mp mem
  exact ⟨_,_,D.low_value h ((W.lower ht).trans hy)⟩

end Tower

end OMA.S_mo_350746

namespace OMA.S_mo_350746


section
variable {U V : Type*} {E : U → U → Prop} {j : U → U} {R : V → V → Prop} {k : V → V}

theorem cons_map (f : U → V) {n : ℕ} (x : U) (v : Fin n → U) :
    (fun i => f (Fin.cons (α := fun _ : Fin (n+1) => U) x v i)) = Fin.cons (f x) (fun i => f (v i)) := by
  funext i
  cases i using Fin.cases <;> simp

theorem ev_map {f : U → V} (a : Function.Bijective f)
    (r : ∀ x y, R (f x) (f y) ↔ E x y) (c : ∀ x, k (f x) = f (j x))
    {n : ℕ} (φ : Fm n) (u : Fin n → U) :
    ev R k φ (fun i => f (u i)) ↔ ev E j φ u := by
  induction φ with
  | eq i l => exact a.1.eq_iff
  | mem i l => exact r _ _
  | graph i l => rw [ev,ev,c,a.1.eq_iff]
  | neg φ ih => exact not_congr (ih _)
  | both φ ψ ih ik => exact and_congr (ih _) (ik _)
  | ex φ ih =>
    have h (x : U) := ih (Fin.cons x u)
    simp only [cons_map] at h
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := a.2 y
      exact ⟨x,(h x).mp hy⟩
    · rintro ⟨x,hx⟩
      exact ⟨f x,(h x).mpr hx⟩

theorem named_map {f : U → V} (a : Function.Bijective f)
    (r : ∀ x y, R (f x) (f y) ↔ E x y) (c : ∀ x, k (f x) = f (j x))
    {s : U} (h : Named E j s) : Named R k (f s) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := a.2 y
  exact (ev_map a r c φ (fun _ => x)).trans ((hφ x).trans a.1.eq_iff.symm)

end
open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

namespace Tower

variable (D : Tower W S)

theorem named_literal {s : D.Model} (h : Named D.mem (D.action unitStep) s) :
    ∃ (b : A) (hb : W.rk b < D.cap), s = D.literal b hb := by
  obtain ⟨x,rfl⟩ := D.mk_onto s
  apply D.fixed x
  obtain ⟨φ,hφ⟩ := h
  intro a
  have commute (y : D.Model) : D.action unitStep (D.action a y) = D.action a (D.action unitStep y) := by
    rw [act_add,act_add,add_comm]
  exact (hφ _).mp ((ev_map (D.act_bijective a) (D.pres_mem a) commute φ
    (fun _ => D.obj x)).mpr ((hφ _).mpr rfl))

theorem full : FullOnNamed D.mem (D.action unitStep) := by
  intro s hs R
  obtain ⟨b,hb,rfl⟩ := D.named_literal hs
  obtain ⟨c,le,sep⟩ := W.sep b fun z => ∃ h : W.rk z < D.cap, R (D.literal z h)
  have hc := le.trans_lt hb
  refine ⟨D.literal c hc,fun z => ⟨fun hz => ?_,fun hz => ?_⟩⟩
  · obtain ⟨u,hu,rfl⟩ := D.covered z hc hz
    obtain ⟨mem,_,ok⟩ := (sep u).mp ((D.mem_literal hu hc).mp hz)
    exact ⟨(D.mem_literal hu hb).mpr mem,ok⟩
  · obtain ⟨u,hu,rfl⟩ := D.covered z hb hz.1
    exact (D.mem_literal hu hc).mpr ((sep u).mpr
      ⟨(D.mem_literal hu hb).mp hz.1,hu,hz.2⟩)

end Tower

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

abbrev Label := Σ k : ℕ, Fm (k+1)

open Classical in
noncomputable def tests : {k : ℕ} → Fm k → Finset Label
  | _, .eq _ _ => ∅
  | _, .mem _ _ => ∅
  | _, .graph _ _ => ∅
  | _, .neg φ => tests φ
  | _, .both φ ψ => tests φ ∪ tests ψ
  | k, .ex φ => insert ⟨k,φ⟩ (tests φ)

def Adequate (W : Ground A) (S : Sk A) (L : Finset Label) :=
  ∀ {k} (φ : Fm (k+1)), (⟨k,φ⟩ : Label) ∈ L → ∀ v : Fin k → A,
    (∃ x, ev W.E id φ (Fin.cons x v)) → ev W.E id φ (Fin.cons (S φ v) v)

theorem Adequate.sub {L L' : Finset Label} (h : Adequate W S L) (e : L' ⊆ L) :
    Adequate W S L' :=
  fun {_} φ hφ => h φ (e hφ)

-- Only labels in the given finite list have to be interpreted by
-- actual choice of witnesses. The remaining functions are constant.
theorem witnesses (W : Ground A) (F : Finset Sent) :
    ∃ S : Sk A, (∀ σ ∈ F, Adequate W S (tests σ)) ∧
      ∃ L : Finset Label, ∀ (k : ℕ) (φ : Fm (k+1)), (⟨k,φ⟩ : Label) ∉ L →
        ∀ v : Fin k → A, S φ v = W.idx 0 := by
  classical
  let L := F.biUnion tests
  let S : Sk A := fun {k} φ v =>
    if (⟨k,φ⟩ : Label) ∈ L then
      if h : ∃ x, ev W.E id φ (Fin.cons x v) then h.choose else W.idx 0
    else W.idx 0
  have ok : Adequate W S L := by
    intro k φ hφ v h
    simp only [S,if_pos hφ,dif_pos h]
    exact h.choose_spec
  refine ⟨S,fun σ hσ => ok.sub ?_,L,?_⟩
  · intro t ht
    exact Finset.mem_biUnion.mpr ⟨σ,hσ,ht⟩
  · intro k φ hφ v
    simp only [S,if_neg hφ]

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

namespace Tower

variable (D : Tower W S)

theorem limit_eq (x y : Low W D.cap) :
    ∀ᶠ i in atTop, D.obj x = D.obj y ↔ D.read i x.val = D.read i y.val :=
  ((D.eventually_inUse x).and (D.eventually_inUse y)).mono fun _ h =>
    (D.eq_mk x y).trans (D.same_at h.1 h.2)

theorem limit_mem (x y : Low W D.cap) :
    ∀ᶠ i in atTop, D.mem (D.obj x) (D.obj y) ↔ W.E (D.read i x.val) (D.read i y.val) :=
  ((D.eventually_inUse x).and (D.eventually_inUse y)).mono fun _ h =>
    (D.mem_mk x y).trans (D.rel_at h.1 h.2)

theorem limit_ev {k : ℕ} (φ : Fm k) (h : Adequate W S (tests φ))
    (v : Fin k → Low W D.cap) :
    ∀ᶠ i in atTop, ev D.mem id φ (fun j => D.obj (v j)) ↔
      ev W.E id φ (fun j => D.read i (v j).val) := by
  classical
  induction φ with
  | eq j l => exact D.limit_eq _ _
  | mem j l => exact D.limit_mem _ _
  | graph j l => exact D.limit_eq _ _
  | neg φ ih => exact (ih h v).mono fun _ e => not_congr e
  | both φ ψ ih ik =>
    rw [tests] at h
    exact ((ih (h.sub Finset.subset_union_left) v).and
      (ik (h.sub Finset.subset_union_right) v)).mono fun _ e => and_congr e.1 e.2
  | @ex k φ ih =>
    rw [tests] at h
    have step (t : Low W D.cap) :
        ∀ᶠ i in atTop, ev D.mem id φ (Fin.cons (D.obj t) (fun j => D.obj (v j))) ↔
          ev W.E id φ (Fin.cons (D.read i t.val) (fun j => D.read i (v j).val)) := by
      apply (ih (h.sub (Finset.subset_insert _ _)) (Fin.cons t v)).mono
      intro i e
      rw [←cons_map D.obj,←cons_map (fun u : Low W D.cap => D.read i u.val)]
      exact e
    by_cases ex : ∃ y, ev D.mem id φ (Fin.cons y (fun j => D.obj (v j)))
    · obtain ⟨y,hy⟩ := ex
      obtain ⟨t,rfl⟩ := D.mk_onto y
      exact (step t).mono fun i e =>
        ⟨fun _ => ⟨_,e.mp hy⟩,fun _ => ⟨_,hy⟩⟩
    · let t : Low W D.cap := ⟨.app φ (fun j => (v j).val),fun j => (v j).property⟩
      refine (step t).mono fun i e => ⟨fun a => (ex a).elim,fun a => ?_⟩
      exact ⟨D.obj t,e.mpr (h φ (Finset.mem_insert_self _ _) _ a)⟩

theorem limit_true (σ : Sent) (h : Adequate W S (tests σ)) :
    TrueAt D.mem σ ↔ TrueAt W.E σ := by
  obtain ⟨i,hi⟩ := (D.limit_ev σ h Fin.elim0).exists
  unfold TrueAt
  convert hi using 2

end Tower

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Set Order Filter
variable {A : Type 1} {W : Ground A} {n m : ℕ} {α β : O}
variable {S : Sk A} {v w : Index → A}

theorem finite_transfer (W : Ground A) (F : Finset Sent) :
    ∃ (B : Type) (E : B → B → Prop) (j : B → B),
      Auto E j ∧ FullOnNamed E j ∧ ∀ σ ∈ F, TrueAt E σ ↔ TrueAt W.E σ := by
  obtain ⟨S,h,_⟩ := witnesses W F
  obtain ⟨D⟩ := tower_exists W S
  let B := Shrink.{0} D.Model
  let e : B ≃ D.Model := (equivShrink.{0} D.Model).symm
  let E : B → B → Prop := fun x y => D.mem (e x) (e y)
  let f := D.action unitStep
  let j : B → B := fun x => e.symm (f (e x))
  have comm (x : B) : f (e x) = e (j x) := (e.apply_symm_apply _).symm
  have rel (x y : B) : D.mem (e x) (e y) ↔ E x y := Iff.rfl
  refine ⟨B,E,j,⟨e.symm.bijective.comp (D.is_auto.1.comp e.bijective),?_,?_⟩,?_,?_⟩
  · obtain ⟨y,hy⟩ := D.is_auto.2.1
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,fun eq => hy ((comm x).trans (congrArg e eq))⟩
  · intro x y
    rw [←rel,←comm,←comm]
    exact D.is_auto.2.2 _ _
  · intro s hs R
    obtain ⟨y,hy⟩ := D.full _ (named_map e.bijective rel comm hs) (fun x => R (e.symm x))
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,fun z => ?_⟩
    have eq := hy (e z)
    rw [e.symm_apply_apply] at eq
    exact eq
  · intro σ hσ
    apply Iff.trans _ (D.limit_true σ (h σ hσ))
    have eq := ev_map (j := id) (k := id) e.bijective rel (fun _ => rfl) σ Fin.elim0
    unfold TrueAt
    convert eq.symm using 2

noncomputable def sets : Ground ZFSet.{0} where
  E x y := x ∈ y
  rk := ZFSet.rank
  idx := Ordinal.toZFSet
  height := Ordinal.rank_toZFSet
  small i := by
    let f : {x : ZFSet // x.rank < i} → ↥(ZFSet.vonNeumann i) :=
      fun x => ⟨x.val,ZFSet.mem_vonNeumann.mpr x.property⟩
    exact small_of_injective (f := f) (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(ZFSet.vonNeumann i) => z.val) h))
  lower h := ZFSet.rank_lt_of_mem h
  sep x R := ⟨ZFSet.sep R x,ZFSet.rank_mono (fun _ h => (ZFSet.mem_sep.mp h).1),
    fun _ => ZFSet.mem_sep⟩

end OMA.S_mo_350746

namespace OMA.S_mo_350746


abbrev Fragments := Finset Sent

structure Family where
  B : Fragments → Type
  E : ∀ i, B i → B i → Prop
  j : ∀ i, B i → B i
  auto : ∀ i, Auto (E i) (j i)
  schemeAt : ∀ i, Scheme (E i) (j i)

open Filter

namespace Family

variable (M : Family)

noncomputable def u : Ultrafilter Fragments := Ultrafilter.of atTop

abbrev Seq := ∀ i, M.B i

def eqv : Setoid M.Seq where
  r x y := ∀ᶠ i in (u : Filter Fragments), x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun {_ _} h => h.mono fun _ e => e.symm,
    fun {_ _ _} h k => (h.and k).mono fun _ e => e.1.trans e.2⟩

abbrev ProdM := Quotient M.eqv

def put : M.Seq → M.ProdM := Quotient.mk M.eqv

theorem onto : Function.Surjective M.put := Quotient.mk_surjective

theorem eq_put (x y : M.Seq) :
    M.put x = M.put y ↔ ∀ᶠ i in (u : Filter Fragments), x i = y i := Quotient.eq

def mem : M.ProdM → M.ProdM → Prop :=
  Quotient.lift₂ (fun x y : M.Seq => ∀ᶠ i in (u : Filter Fragments), M.E i (x i) (y i)) (by
    intro x y x' y' h k
    apply propext
    exact eventually_congr ((Eventually.and h k).mono fun i e => by rw [e.1,e.2]))

def move : M.ProdM → M.ProdM :=
  Quotient.map (fun x : M.Seq => fun i => M.j i (x i))
    (fun _ _ h => Eventually.mono h fun i e => congrArg (M.j i) e)

theorem mem_put (x y : M.Seq) :
    M.mem (M.put x) (M.put y) ↔ ∀ᶠ i in (u : Filter Fragments), M.E i (x i) (y i) := Iff.rfl

theorem move_put (x : M.Seq) :
    M.move (M.put x) = M.put (fun i => M.j i (x i)) := rfl

theorem is_auto : Auto M.mem M.move := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x y
    obtain ⟨s,rfl⟩ := M.onto x
    obtain ⟨t,rfl⟩ := M.onto y
    rw [move_put,move_put,eq_put,eq_put]
    exact fun e => e.mono fun i hi => (M.auto i).1.1 hi
  · intro x
    obtain ⟨s,rfl⟩ := M.onto x
    choose t ht using fun i => (M.auto i).1.2 (s i)
    exact ⟨M.put t,(M.eq_put _ _).mpr (Eventually.of_forall ht)⟩
  · choose x hx using fun i => (M.auto i).2.1
    refine ⟨M.put x,fun h => ?_⟩
    rw [move_put,eq_put] at h
    obtain ⟨i,hi⟩ := h.exists
    exact hx i hi
  · intro x y
    obtain ⟨s,rfl⟩ := M.onto x
    obtain ⟨t,rfl⟩ := M.onto y
    rw [move_put,move_put,mem_put,mem_put]
    exact eventually_congr (Eventually.of_forall fun i => (M.auto i).2.2 _ _)

-- Choice of a sequence of witnesses on a large set of indices.
theorem pick (p : ∀ i, M.B i → Prop)
    (h : ∀ᶠ i in (u : Filter Fragments), ∃ x, p i x) :
    ∃ a : M.Seq, ∀ᶠ i in (u : Filter Fragments), p i (a i) := by
  have each (i : Fragments) : ∃ y, (∃ x, p i x) → p i y := by
    by_cases e : ∃ x, p i x
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    · exact ⟨(M.auto i).2.1.choose, fun h => (e h).elim⟩
  choose a ha using each
  exact ⟨a,h.mono ha⟩

end Family

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Filter

namespace Family

variable (M : Family)

theorem los_with (f : ∀ i, M.B i → M.B i) (J : M.ProdM → M.ProdM)
    (move : ∀ t, J (M.put t) = M.put (fun i => f i (t i))) {k : ℕ} (φ : Fm k) (v : Fin k → M.Seq) :
    ev M.mem J φ (fun l => M.put (v l)) ↔
      ∀ᶠ i in (u : Filter Fragments), ev (M.E i) (f i) φ (fun l => v l i) := by
  induction φ with
  | eq j l => exact M.eq_put _ _
  | mem j l => exact M.mem_put _ _
  | graph j l =>
    rw [ev,move]
    exact M.eq_put (fun i => f i (v j i)) (v l)
  | neg φ ih => exact (not_congr (ih _)).trans Ultrafilter.eventually_not.symm
  | both φ ψ ih ik => exact (and_congr (ih _) (ik _)).trans eventually_and.symm
  | @ex k φ ih =>
    have step (t : M.Seq) :
        ev M.mem J φ (Fin.cons (M.put t) (fun l => M.put (v l))) ↔
          ∀ᶠ i in (u : Filter Fragments),
            ev (M.E i) (f i) φ (Fin.cons (t i) (fun l => v l i)) := by
      rw [←cons_map M.put,ih]
      apply eventually_congr
      refine Eventually.of_forall fun i => ?_
      rw [←cons_map (fun x : M.Seq => x i)]
    rw [ev]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨t,rfl⟩ := M.onto x
      exact ((step t).mp hx).mono fun i hi => ⟨_,hi⟩
    · intro h
      obtain ⟨t,ht⟩ := M.pick
        (fun i x => ev (M.E i) (f i) φ (Fin.cons x (fun l => v l i))) h
      exact ⟨M.put t,(step t).mpr ht⟩

theorem los {k : ℕ} (φ : Fm k) (v : Fin k → M.Seq) :
    ev M.mem M.move φ (fun l => M.put (v l)) ↔
      ∀ᶠ i in (u : Filter Fragments), ev (M.E i) (M.j i) φ (fun l => v l i) :=
  M.los_with M.j M.move M.move_put φ v

theorem pure_los (σ : Sent) :
    TrueAt M.mem σ ↔ ∀ᶠ i in (u : Filter Fragments), TrueAt (M.E i) σ := by
  refine Iff.trans ?_ ((M.los_with (fun _ => id) id (fun _ => rfl) σ Fin.elim0).trans ?_)
  · unfold TrueAt
    exact Iff.of_eq (congrArg (ev M.mem id σ) (Subsingleton.elim _ _))
  · apply eventually_congr
    refine Eventually.of_forall fun i => ?_
    exact Iff.of_eq (congrArg (ev (M.E i) id σ) (Subsingleton.elim _ _))

end Family

end OMA.S_mo_350746

namespace OMA.S_mo_350746

open Filter

namespace Family

variable (M : Family)

theorem lift_iff {p q : Fragments → Prop}
    (h : (∀ᶠ i in (u : Filter Fragments), p i) ↔ ∀ᶠ i in (u : Filter Fragments), q i) :
    ∀ᶠ i in (u : Filter Fragments), p i ↔ q i :=
  ((Ultrafilter.eventually_imp.mpr h.mp).and (Ultrafilter.eventually_imp.mpr h.mpr)).mono
    fun _ e => ⟨e.1,e.2⟩

theorem named_components {s : M.Seq} (h : Named M.mem M.move (M.put s)) :
    ∀ᶠ i in (u : Filter Fragments), Named (M.E i) (M.j i) (s i) := by
  obtain ⟨φ,hφ⟩ := h
  let P := fun i (x : M.B i) => ev (M.E i) (M.j i) φ (fun _ => x) ↔ x = s i
  have all (t : M.Seq) : ∀ᶠ i in (u : Filter Fragments), P i (t i) :=
    lift_iff ((M.los φ (fun _ => t)).symm.trans ((hφ _).trans (M.eq_put t s)))
  have good : ∀ᶠ i in (u : Filter Fragments), ∀ x, P i x := by
    by_contra bad
    have fail := Ultrafilter.eventually_not.mpr bad
    obtain ⟨t,ht⟩ := M.pick (fun i x => ¬P i x) (fail.mono fun _ => not_forall.mp)
    exact (Ultrafilter.eventually_not.mp ht) (all t)
  exact good.mono fun _ e => ⟨φ,e⟩

theorem los_instance {n : ℕ} (φ : Fm (n+1)) (v : Fin n → M.Seq) (z : M.Seq) :
    ev M.mem M.move φ (Fin.cons (M.put z) (fun l => M.put (v l))) ↔
      ∀ᶠ i in (u : Filter Fragments),
        ev (M.E i) (M.j i) φ (Fin.cons (z i) (fun l => v l i)) := by
  rw [←cons_map M.put,M.los]
  apply eventually_congr
  refine Eventually.of_forall fun i => ?_
  rw [←cons_map (fun x : M.Seq => x i)]

theorem scheme : Scheme M.mem M.move := by
  intro x h n φ w
  obtain ⟨s,rfl⟩ := M.onto x
  choose v hv using fun l => M.onto (w l)
  rw [show w = (fun l => M.put (v l)) from (funext hv).symm]
  let R := fun i (z : M.B i) => ev (M.E i) (M.j i) φ (Fin.cons z (fun l => v l i))
  obtain ⟨t,ht⟩ := M.pick (fun i y => ∀ z, M.E i z y ↔ M.E i z (s i) ∧ R i z)
    ((M.named_components h).mono fun i hi => M.schemeAt i _ hi n φ (fun l => v l i))
  refine ⟨M.put t,fun z => ?_⟩
  obtain ⟨a,rfl⟩ := M.onto z
  rw [M.mem_put,M.mem_put,M.los_instance,←eventually_and]
  exact eventually_congr (ht.mono fun i e => e (a i))

theorem contains (σ : Sent) : ∀ᶠ i in (u : Filter Fragments), σ ∈ i := by
  classical
  exact ((eventually_ge_atTop ({σ} : Fragments)).filter_mono (Ultrafilter.of_le _)).mono
    fun _ h => Finset.singleton_subset_iff.mp h

end Family

theorem compact {U : Type*} {R : U → U → Prop} (h : FiniteExpansion R) :
    ∃ (B : Type) (E : B → B → Prop) (j : B → B),
      Auto E j ∧ Scheme E j ∧ ∀ σ, TrueAt E σ ↔ TrueAt R σ := by
  choose B E j ha hf ht using h
  let M : Family := ⟨B,E,j,ha,hf⟩
  refine ⟨M.ProdM,M.mem,M.move,M.is_auto,M.scheme,fun σ => ?_⟩
  rw [M.pure_los]
  exact (eventually_congr ((Family.contains σ).mono fun i hi => ht i σ hi)).trans eventually_const

end OMA.S_mo_350746

namespace OMA.S_mo_350746

theorem conservative {U : Type*} {R : U → U → Prop} (h : FiniteExpansion R) :
    ConservativeAt R := by
  obtain ⟨B,E,j,a,s,t⟩ := compact h
  have elem : Elementary E j := fun _ φ v =>
    ev_map (j := id) (k := id) a.1 a.2.2 (fun _ => rfl) φ v
  intro T σ hp hc
  exact (t σ).mp (hc B E j (fun ψ hψ => (t ψ).mpr (hp ψ hψ)) elem a.2.1 s)

theorem transfer {A : Type 1} (W : Ground A) : Transfer W.E ∧ ConservativeAt W.E := by
  have expand : FiniteExpansion W.E := by
    intro F
    obtain ⟨B,E,j,a,h,t⟩ := finite_transfer W F
    exact ⟨B,E,j,a,fun s hs _ φ v =>
      h s hs (fun z => ev E j φ (Fin.cons z v)),t⟩
  exact ⟨⟨finite_transfer W,compact expand⟩,conservative expand⟩

end OMA.S_mo_350746

open OMA.S_mo_350746

theorem OMA.solution : type_of% @OMA.S_mo_350746.main := by
  exact ⟨fun _ W => transfer W, (transfer sets).1, fun _ _ h => conservative h⟩
