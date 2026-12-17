import Std

/-!
A certificate for adaptive quantitative tests on two disjoint populations.

A label's signal says whether to include it after a given history. The two
populations use independent signals, with the same history available to both.
The observations are ordinary sums of the two inclusion bits.
-/

namespace CountTests

abbrev History := List Nat
abbrev Signal := History → Bool
abbrev Region := History → Prop
abbrev Rect := Nat × Nat

def replies : Nat → Signal → Signal → History
  | 0, _, _ => []
  | k + 1, f, g =>
      let z := (f []).toNat + (g []).toNat
      z :: replies k (fun h => f (z :: h)) (fun h => g (z :: h))

/-- A strategy assigns each label an inclusion decision at each history.
All pairs must have different reply words. -/
def Searchable (k a b : Nat) : Prop :=
  ∃ f g : Nat → Signal, ∀ i j i' j' : Nat,
    i < a → j < b → i' < a → j' < b →
    replies k (f i) (g j) = replies k (f i') (g j') → i = i' ∧ j = j'

def Covers (k : Nat) (r : Rect) (A : Region) : Prop :=
  ∃ f g : Nat → Signal,
    (∀ i j, i < r.1 → j < r.2 → A (replies k (f i) (g j))) ∧
    (∀ i j i' j', i < r.1 → j < r.2 → i' < r.1 → j' < r.2 →
      replies k (f i) (g j) = replies k (f i') (g j') → i = i' ∧ j = j')

def minus (A B : Region) : Region := fun w => A w ∧ ¬ B w

/-- Disjoint components have private labels and must use disjoint reply words. -/
def Pack (k : Nat) : List Rect → Region → Prop
  | [], _ => True
  | r :: rs, A =>
      ∃ B : Region, (∀ w, B w → A w) ∧ Covers k r B ∧ Pack k rs (minus A B)

def Good (k : Nat) (L : List Rect) := Pack k L (fun _ => True)

variable {k : Nat} {A B : Region} {a b : Nat} {x y : Rect} {L M : List Rect}

theorem Good.searchable (h : Good k [(a,b)]) : Searchable k a b := by
  obtain ⟨_, _, ⟨f, g, _, hu⟩, _⟩ := h
  exact ⟨f, g, hu⟩

theorem replies_symm (k : Nat) (f g : Signal) : replies k f g = replies k g f := by
  induction k generalizing f g with
  | zero => rfl
  | succ n ih =>
      simp only [replies, Nat.add_comm (f []).toNat (g []).toNat]
      exact congrArg (List.cons _) (ih _ _)

theorem Covers.swap (h : Covers k x A) : Covers k (x.2, x.1) A := by
  obtain ⟨f, g, u, v⟩ := h
  refine ⟨g, f, ?_, ?_⟩
  · intro i j hi hj
    rw [replies_symm]
    exact u j i hj hi
  · intro i j i' j' hi hj hi' hj' e
    rw [replies_symm _ (g i) (f j), replies_symm _ (g i') (f j')] at e
    exact (v j i j' i' hj hi hj' hi' e).symm

theorem Pack.mono (h : Pack k L A) (ab : ∀ w, A w → B w) : Pack k L B := by
  induction L generalizing A B with
  | nil => trivial
  | cons r rs ih =>
      obtain ⟨C, ca, u, v⟩ := h
      exact ⟨C, fun w cw => ab w (ca w cw), u,
        ih v (fun w z => ⟨ab w z.1, z.2⟩)⟩

theorem Pack.exchange (h : Pack k (x :: y :: L) A) : Pack k (y :: x :: L) A := by
  obtain ⟨S, sa, u, T, ts, v, rest⟩ := h
  refine ⟨T, fun w tw => (ts w tw).1, v, S, ?_, u, rest.mono ?_⟩
  · exact fun w sw => ⟨sa w sw, fun tw => (ts w tw).2 sw⟩
  · exact fun _ z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩

theorem pack_perm (p : L.Perm M) : Pack k L A ↔ Pack k M A := by
  induction p generalizing A with
  | nil => exact Iff.rfl
  | cons _ _ ih => simp only [Pack, ih]
  | swap => exact ⟨Pack.exchange, Pack.exchange⟩
  | trans _ _ u v => exact Iff.trans u v

def ordered (r : Rect) := if r.1 < r.2 then (r.2,r.1) else r

def put (r : Rect) : List Rect → List Rect
  | [] => [r]
  | s :: t => if r.1 < s.1 ∨ (r.1 = s.1 ∧ r.2 ≤ s.2)
              then r :: s :: t else s :: put r t

def normalize : List Rect → List Rect
  | [] => []
  | r :: t =>
      if r.1 = 0 ∨ r.2 = 0 then normalize t else put (ordered r) (normalize t)

theorem put_perm (r : Rect) (L : List Rect) : (put r L).Perm (r :: L) := by
  induction L with
  | nil => exact .refl _
  | cons u us ih =>
      rw [put]
      split
      · exact .refl _
      · exact (List.Perm.cons u ih).trans (.swap r u us)

theorem Pack.denorm (h : Pack k (normalize L) A) : Pack k L A := by
  induction L generalizing A with
  | nil => exact h
  | cons x xs ih =>
      rw [normalize] at h
      split at h
      next e =>
        refine ⟨fun _ => False, fun _ z => z.elim, ?_, (ih h).mono (fun _ z => ⟨z,id⟩)⟩
        refine ⟨fun _ _ => false,fun _ _ => false,?_,?_⟩
        · intro i j p q
          omega
        · intro i j i' j' p q
          omega
      next =>
        obtain ⟨U, hU, cov, tail⟩ := (pack_perm (put_perm _ _)).mp h
        refine ⟨U,hU,?_,ih tail⟩
        unfold ordered at cov
        split at cov
        · exact cov.swap
        · exact cov

theorem trivial_empty (k : Nat) : Good k [] := by trivial

theorem trivial_one (k : Nat) : Good k [(1,1)] := by
  refine ⟨fun _ => True,fun _ h => h,?_,trivial⟩
  exact ⟨fun _ _ => false,fun _ _ => false,fun _ _ _ _ => trivial, by
    intro i j i' j' p q r s _
    change i < 1 at p
    change j < 1 at q
    change i' < 1 at r
    change j' < 1 at s
    omega⟩


def branch (A B C : Region) : Region
  | 0 :: w => A w
  | 1 :: w => B w
  | 2 :: w => C w
  | _ => False

def union (A B : Region) : Region := fun w => A w ∨ B w

def send (bit : Bool) (same other : Signal) : Signal
  | [] => bit
  | 1 :: w => other w
  | _ :: w => same w

/-- A cut divides the first side into groups of sizes a and b, and the
second into c and d. The selected groups have sizes b and d. -/
structure Cut where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

theorem rectangle {a b c d : Nat} {A B C D : Region}
    (h0 : Covers k (a,c) A) (h01 : Covers k (a,d) B)
    (h10 : Covers k (b,c) C) (h2 : Covers k (b,d) D)
    (sep : ∀ w, B w → C w → False) :
    Covers (k+1) (a+b,c+d) (branch A (union B C) D) := by
  obtain ⟨f0, g0, e0, u0⟩ := h0
  obtain ⟨fl, gl, el, ul⟩ := h01
  obtain ⟨fr, gr, er, ur⟩ := h10
  obtain ⟨f2, g2, e2, u2⟩ := h2
  let F : Nat → Signal := fun i =>
    if i < a then send false (f0 i) (fl i) else send true (f2 (i-a)) (fr (i-a))
  let G : Nat → Signal := fun j =>
    if j < c then send false (g0 j) (gr j) else send true (g2 (j-c)) (gl (j-c))
  have eq0 (i j) (hi : i < a) (hj : j < c) :
      replies (k+1) (F i) (G j) = 0 :: replies k (f0 i) (g0 j) := by
    simp only [F,G,if_pos hi,if_pos hj]
    rfl
  have eql (i j) (hi : i < a) (hj : ¬j < c) :
      replies (k+1) (F i) (G j) = 1 :: replies k (fl i) (gl (j-c)) := by
    simp only [F,G,if_pos hi,if_neg hj]
    rfl
  have eqr (i j) (hi : ¬i < a) (hj : j < c) :
      replies (k+1) (F i) (G j) = 1 :: replies k (fr (i-a)) (gr j) := by
    simp only [F,G,if_neg hi,if_pos hj]
    rfl
  have eq2 (i j) (hi : ¬i < a) (hj : ¬j < c) :
      replies (k+1) (F i) (G j) = 2 :: replies k (f2 (i-a)) (g2 (j-c)) := by
    simp only [F,G,if_neg hi,if_neg hj]
    rfl
  refine ⟨F,G,?_,?_⟩
  · intro i j hi hj
    change i < a+b at hi
    change j < c+d at hj
    by_cases p : i < a <;> by_cases q : j < c
    · rw [eq0 i j p q]
      exact e0 i j p q
    · rw [eql i j p q]
      exact Or.inl (el i (j-c) p (by show j-c < d; omega))
    · rw [eqr i j p q]
      exact Or.inr (er (i-a) j (by show i-a < b; omega) q)
    · rw [eq2 i j p q]
      exact e2 (i-a) (j-c) (by show i-a < b; omega) (by show j-c < d; omega)
  · intro i j i' j' hi hj hi' hj' h
    change i < a+b at hi
    change j < c+d at hj
    change i' < a+b at hi'
    change j' < c+d at hj'
    by_cases p : i < a <;> by_cases q : j < c <;>
      by_cases r : i' < a <;> by_cases s : j' < c <;>
      first | rw [eq0 i j p q] at h | rw [eql i j p q] at h
            | rw [eqr i j p q] at h | rw [eq2 i j p q] at h
    all_goals
      first | rw [eq0 i' j' r s] at h | rw [eql i' j' r s] at h
            | rw [eqr i' j' r s] at h | rw [eq2 i' j' r s] at h
    all_goals simp only [List.cons.injEq, true_and, false_and, Nat.reduceEqDiff] at h
    all_goals try contradiction
    · exact u0 i j i' j' p q r s h
    · have t := ul i (j-c) i' (j'-c) p (by show j-c < d; omega) r (by show j'-c < d; omega) h
      omega
    · have l := el i (j-c) p (by show j-c < d; omega)
      rw [h] at l
      exact (sep _ l (er (i'-a) j' (by show i'-a < b; omega) s)).elim
    · have l := er (i-a) j (by show i-a < b; omega) q
      rw [h] at l
      exact (sep _ (el i' (j'-c) r (by show j'-c < d; omega)) l).elim
    · have t := ur (i-a) j (i'-a) j' (by show i-a < b; omega) q (by show i'-a < b; omega) s h
      omega
    · have t := u2 (i-a) (j-c) (i'-a) (j'-c) (by show i-a < b; omega)
        (by show j-c < d; omega) (by show i'-a < b; omega) (by show j'-c < d; omega) h
      omega


def parent (v : Cut) : Rect := (v.a + v.b, v.c + v.d)
def left (v : Cut) : Rect := (v.a, v.c)
def right (v : Cut) : Rect := (v.b, v.d)
def middle : List Cut → List Rect
  | [] => []
  | v :: vs => (v.a, v.d) :: (v.b, v.c) :: middle vs

private theorem branch_mono {U V W A B C : Region} (p : ∀ w, A w → U w)
    (q : ∀ w, B w → V w) (r : ∀ w, C w → W w) :
    ∀ w, branch A B C w → branch U V W w := by
  intro w
  match w with
  | [] => exact id
  | 0 :: t => exact p t
  | 1 :: t => exact q t
  | 2 :: t => exact r t
  | (_ + 3) :: _ => exact id

private theorem branch_tail (U V W A B C D : Region) :
    ∀ w, branch (minus U A) (minus (minus V B) C) (minus W D) w →
      minus (branch U V W) (branch A (union B C) D) w := by
  intro w
  match w with
  | [] => exact False.elim
  | 0 :: _ => exact id
  | 1 :: _ => exact fun z => ⟨z.1.1, fun f => Or.elim f z.1.2 z.2⟩
  | 2 :: _ => exact id
  | (_ + 3) :: _ => exact False.elim

theorem combine (v : List Cut) (U V W : Region)
    (p : Pack k (v.map left) U)
    (q : Pack k (middle v) V)
    (r : Pack k (v.map right) W) :
    Pack (k+1) (v.map parent) (branch U V W) := by
  induction v generalizing U V W with
  | nil => trivial
  | cons u us ih =>
      obtain ⟨A, ha, ca, ta⟩ := p
      obtain ⟨B, hb, cb, C, hc, cc, tc⟩ := q
      obtain ⟨D, hd, cd, td⟩ := r
      have sep : ∀ w, B w → C w → False := fun w x y => (hc w y).2 x
      have sub : ∀ w, union B C w → V w :=
        fun w e => Or.elim e (hb w) (fun f => (hc w f).1)
      exact ⟨_,branch_mono ha sub hd,rectangle ca cb cc cd sep,
        (ih _ _ _ ta tc td).mono (branch_tail _ _ _ _ _ _ _)⟩

/-- A list of cuts is certified by strategies for its three lists of
descendants. A reply of one puts both off-diagonal parts in the same list. -/
theorem step (k : Nat) (v : List Cut)
    (p : Good k (normalize (v.map left)))
    (q : Good k (normalize (middle v)))
    (r : Good k (normalize (v.map right))) :
    Good (k+1) (v.map parent) :=
  (combine v _ _ _ (Pack.denorm p) (Pack.denorm q) (Pack.denorm r)).mono (fun _ _ => trivial)

theorem pairTest : Searchable 1 2 1 :=
  Good.searchable (step 0 [⟨1,1,1,0⟩] (trivial_one 0) (trivial_one 0) (trivial_empty 0))

end CountTests

