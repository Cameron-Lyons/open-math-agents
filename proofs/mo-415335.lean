import OMAStatements.S_mo_415335

/-!
# A Cauchy sequence of Lp classes with no limit
Credit: @Cameron-Lyons

Use finite-coordinate cylinders over a thin index set with unbounded levels.
The two constant bit assignments in each row carry the mass. At every finite
stage the desired trace has a representative. Countable additivity is proved
by finite truncation. No representative of the forced limiting trace exists.
-/

namespace OMA.S_mo_415335

variable {I : Type} {level : I → ℕ} {E : Ev I}

/- Finite supports cannot be picked simultaneously by hypothesis. We recover
the least support of each cylinder by a uniform formula instead. -/

def core (level : I → ℕ) (E : Ev I) (i : I) : Prop :=
  ∀ S, Supports level S E → S i

lemma larger {S T : I → Prop} (hs : Supports level S E) (h : ∀ i, S i → T i) :
    Supports level T E :=
  fun n y z a => hs n y z (fun i hi si => a i hi (h i si))

lemma intersect (d : ∀ q : Prop, Decidable q) {S T : I → Prop}
    (hs : Supports level S E) (ht : Supports level T E) :
    Supports level (fun i => S i ∧ T i) E := by
  intro n y z h
  let u := fun i => @ite Prop (S i) (d (S i)) (y i) (z i)
  refine (hs n y u ?_).trans (ht n u z ?_)
  · intro i _ si
    unfold u
    rw [if_pos si]
  · intro i hi ti
    unfold u
    cases d (S i) with
    | isFalse ns => rw [if_neg ns]
    | isTrue si =>
      rw [if_pos si]
      exact h i hi ⟨si, ti⟩

lemma leastAux (d : ∀ q : Prop, Decidable q) (l : List I)
    (h : Supports level (fun i => core level E i ∨ i ∈ l) E) :
    Supports level (core level E) E := by
  induction l with
  | nil =>
    apply larger h
    rintro i (hi|hi)
    · exact hi
    · exact (List.not_mem_nil hi).elim
  | cons a l ih =>
    apply ih
    cases d (core level E a) with
    | isTrue ha =>
      apply larger h
      rintro i (hi|hi)
      · exact Or.inl hi
      · rcases List.mem_cons.mp hi with eq|mem
        · exact Or.inl (eq ▸ ha)
        · exact Or.inr mem
    | isFalse ha =>
      cases d (∃ T, Supports level T E ∧ ¬ T a) with
      | isTrue ht =>
        obtain ⟨T, hT, hn⟩ := ht
        apply larger (intersect d h hT)
        rintro i ⟨hi|hi, ti⟩
        · exact Or.inl hi
        · rcases List.mem_cons.mp hi with eq|mem
          · exact (hn (eq ▸ ti)).elim
          · exact Or.inr mem
      | isFalse no =>
        apply False.elim
        apply ha
        intro S hs
        cases d (S a) with
        | isTrue yes => exact yes
        | isFalse bad => exact (no ⟨S, hs, bad⟩).elim

lemma leastSupport (d : ∀ q : Prop, Decidable q) (he : Cyl level E) :
    Small (core level E) ∧ Supports level (core level E) E := by
  obtain ⟨S, ⟨l, hl⟩, hs⟩ := he
  exact ⟨⟨l, fun i hi => hl i (hi S hs)⟩,
    leastAux d l (larger hs (fun i hi => Or.inr (hl i hi)))⟩

lemma sigmaCyl (d : ∀ q : Prop, Decidable q) (level : I → ℕ) (thin : Thin I) :
    Sigma (Cyl level) := by
  refine ⟨⟨fun _ => False, ⟨[], fun _ h => h.elim⟩, fun _ _ _ _ => Iff.rfl⟩, ?_, ?_⟩
  · rintro E ⟨S, fin, hs⟩
    exact ⟨S, fin, fun n y z h => not_congr (hs n y z h)⟩
  · intro E hE
    have H := fun j => leastSupport d (hE j)
    refine ⟨_, thin (fun j => core level (E j)) (fun j => (H j).1), ?_⟩
    intro n y z h
    have hh := fun j => (H j).2 n y z (fun i hi c => h i hi ⟨j,c⟩)
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j, (hh j).mp hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨j, (hh j).mpr hj⟩

lemma highRow (level : I → ℕ) (l : List I) :
    ∃ n, ∀ i ∈ l, level i < n := by
  induction l with
  | nil => exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (level a + 1) n, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with eq|mem
    · subst i
      exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (hn i mem) (Nat.le_max_right _ _)

lemma sameRow (he : Cyl level E) :
    ∃ n, E (point n false) ↔ E (point n true) := by
  obtain ⟨S, ⟨l,hl⟩, hs⟩ := he
  obtain ⟨n,hn⟩ := highRow level l
  refine ⟨n, hs n _ _ ?_⟩
  intro i eq si
  exact (Nat.ne_of_lt (hn i (hl i si)) eq).elim

end OMA.S_mo_415335

namespace OMA.S_mo_415335
namespace MassProof

variable {I K : Type} [Field K] (d : ∀ p : Prop, Decidable p)

theorem yes {p : Prop} (hp : p) : (val d p : K) = 1 := by unfold val; rw [if_pos hp]
theorem no {p : Prop} (hp : ¬ p) : (val d p : K) = 0 := by unfold val; rw [if_neg hp]

def cut (E : ℕ → Ev I) (m : ℕ) : Ev I := fun x => ∃ j, j < m ∧ E j x

theorem cutSucc (E : ℕ → Ev I) (disj : ∀ j k x, E j x → E k x → j = k)
    (m : ℕ) (x : Omega I) :
    (val d (cut E (m+1) x) : K) = val d (cut E m x) + val d (E m x) := by
  cases d (E m x) with
  | isTrue hm =>
    have old : ¬ cut E m x := by
      rintro ⟨j, hj, hx⟩
      exact Nat.ne_of_lt hj (disj j m x hx hm)
    have new : cut E (m+1) x := ⟨m, Nat.lt_succ_self m, hm⟩
    rw [yes d new, no d old, yes d hm, zero_add]
  | isFalse hm =>
    have eq : cut E (m+1) x = cut E m x := by
      apply propext
      constructor
      · rintro ⟨j, hj, hx⟩
        obtain hs | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
        · exact ⟨j, hs, hx⟩
        exact False.elim (hm hx)
      · rintro ⟨j, hj, hx⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
    rw [eq, no d hm, add_zero]

/-- For a finite family the disjoint union identity holds at each fixed truncation. -/
theorem finiteMass (w : ℕ → K) (E : ℕ → Ev I)
    (disj : ∀ j k x, E j x → E k x → j = k) (m n : ℕ) :
    pref (fun j => mass d w (E j) n) m = mass d w (cut E m) n := by
  induction m with
  | zero =>
    have empty (x : Omega I) : ¬ cut E 0 x := by
      rintro ⟨j, hj, _⟩
      exact Nat.not_lt_zero j hj
    change 0 = mass d w (cut E 0) n
    unfold mass
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pref, ← ih, no d (empty _), no d (empty _), add_zero, mul_zero, add_zero]
  | succ m ih =>
    rw [pref, ih]
    unfold mass
    clear ih
    induction n with
    | zero => exact add_zero 0
    | succ n ih =>
      rw [pref, pref, pref, add_add_add_comm, ih, cutSucc d E disj m, cutSucc d E disj m]
      rw [add_add_add_comm (val d (cut E m (point n false))), ← mul_add]

theorem stabilize (d : ∀ p : Prop, Decidable p) (E : ℕ → Ev I) (x : Omega I) :
    ∃ r : ℕ, ∀ m ≥ r, cut E m x = (∃ j, E j x) := by
  cases d (∃ j, E j x) with
  | isTrue h =>
    obtain ⟨j, hj⟩ := h
    exact ⟨j+1, fun m hm => propext ⟨fun _ => ⟨j, hj⟩, fun _ => ⟨j, hm, hj⟩⟩⟩
  | isFalse h =>
    refine ⟨0, fun _ _ => propext ⟨?_, fun a => False.elim (h a)⟩⟩
    rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- At each truncation only finitely many endpoint memberships have to stabilize. -/
theorem stabilizeMass (w : ℕ → K) (E : ℕ → Ev I) (n : ℕ) :
    ∃ r : ℕ, ∀ m ≥ r, mass d w (cut E m) n = mass d w (fun x => ∃ j, E j x) n := by
  unfold mass
  induction n with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := stabilize d E (point n false)
    obtain ⟨t, ht⟩ := stabilize d E (point n true)
    refine ⟨max r (max s t), ?_⟩
    intro m hm
    have le := Nat.le_trans (Nat.le_max_right _ _) hm
    rw [pref, pref, hr m (Nat.le_trans (Nat.le_max_left _ _) hm),
      hs m (Nat.le_trans (Nat.le_max_left _ _) le),
      ht m (Nat.le_trans (Nat.le_max_right _ _) le)]

theorem freeDichotomy {K : Type} [LinearOrder K] {a b : K} (h : a ≤ b) : a = b ∨ a < b := by
  by_cases h' : b ≤ a
  · exact Or.inl (le_antisymm h h')
  exact Or.inr (lt_iff_le_not_ge.mpr ⟨h, h'⟩)

theorem freeOrder (K : Type) [Field K] [LinearOrder K] [o : IsStrictOrderedRing K] :
    IsOrderedRing K := by
  have mulMono : ∀ {a b c : K}, 0 ≤ a → b ≤ c → a*b ≤ a*c := by
    intro a b c ha hbc
    rcases freeDichotomy ha with e | e
    · rw [← e, zero_mul, zero_mul]
    rcases freeDichotomy hbc with f | f
    · rw [f]
    exact le_of_lt (PosMulStrictMono.mul_lt_mul_of_pos_left e f)
  exact { toIsOrderedAddMonoid := o.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
          toZeroLEOneClass := o.toZeroLEOneClass
          mul_le_mul_of_nonneg_left := fun {_} ha {_ _} h => mulMono ha h
          mul_le_mul_of_nonneg_right := fun {c} hc {a b} h => by
            rw [mul_comm a c, mul_comm b c]
            exact mulMono hc h }

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem valMono {p q : Prop} (pq : p → q) : (val d p : K) ≤ val d q := by
  cases d p with
  | isTrue hp => rw [yes d hp, yes d (pq hp)]
  | isFalse hp =>
    rw [no d hp]
    cases d q with
    | isTrue hq => rw [yes d hq]; exact zero_le_one
    | isFalse hq => rw [no d hq]

theorem massMono (w : ℕ → K) (pos : ∀ n, 0 < w n)
    (A B : Ev I) (ab : ∀ x, A x → B x) (n : ℕ) : mass d w A n ≤ mass d w B n := by
  let _ : IsOrderedRing K := freeOrder K
  unfold mass
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [pref, pref]
    exact add_le_add ih (mul_le_mul_of_nonneg_left
      (add_le_add (valMono d (ab _)) (valMono d (ab _))) (le_of_lt (pos n)))

end MassProof

lemma sigmaMass {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : ∀ p : Prop, Decidable p) (w : ℕ → K) (pos : ∀ n, 0 < w n) : SigmaMass I K d w := by
  intro E disj c
  constructor
  · intro bound m n
    rw [MassProof.finiteMass d w E disj]
    refine le_trans (MassProof.massMono d w pos _ _ ?_ n) (bound n)
    rintro x ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · intro bound n
    obtain ⟨r, hr⟩ := MassProof.stabilizeMass d w E n
    rw [← hr r (Nat.le_refl r), ← MassProof.finiteMass d w E disj]
    exact bound r n

end OMA.S_mo_415335

namespace OMA.S_mo_415335

variable {I K : Type} {level : I → ℕ} [Field K] [LinearOrder K]

/-- This sequence is defined directly on traces. -/
def stage (K : Type) [Zero K] [One K] (j : ℕ) : Trace K :=
  fun n b => if n < j then (if b then 1 else 0) else 0

lemma hitRows (onto : ∀ n, ∃ i, level i = n) (j : ℕ) :
    ∃ l : List I, ∀ n, n < j → ∃ i ∈ l, level i = n := by
  induction j with
  | zero => exact ⟨[], fun n h => (Nat.not_lt_zero n h).elim⟩
  | succ j ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨a, ha⟩ := onto j
    refine ⟨a :: l, ?_⟩
    intro n hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with eq|lt
    · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha.trans eq.symm⟩
    · obtain ⟨i, hi, e⟩ := hl n lt
      exact ⟨i, List.mem_cons.mpr (Or.inr hi), e⟩

lemma stageRep (d : ∀ q : Prop, Decidable q) (onto : ∀ n, ∃ i, level i = n) (j : ℕ) :
    ∃ g, Rep (Cyl level) (stage K j) g := by
  obtain ⟨l, hl⟩ := hitRows onto j
  let A : Ev I := fun x => x.1 < j ∧ ∃ i ∈ l, level i = x.1 ∧ x.2 i
  have ha : Supports level (fun i => i ∈ l) A := by
    intro n y z h
    constructor
    · rintro ⟨hn, i, hi, eq, hy⟩
      exact ⟨hn, i, hi, eq, (h i eq hi).mp hy⟩
    · rintro ⟨hn, i, hi, eq, hz⟩
      exact ⟨hn, i, hi, eq, (h i eq hi).mpr hz⟩
  refine ⟨fun x => val d (A x), ?_, ?_⟩
  · intro c
    refine ⟨fun i => i ∈ l, ⟨l, fun _ hi => hi⟩, ?_⟩
    intro n y z h
    change (c < val d (A (n,y))) ↔ c < val d (A (n,z))
    rw [propext (ha n y z h)]
  · intro n b
    change val d (A (point n b)) = stage K j n b
    unfold val stage
    rcases Nat.lt_or_ge n j with lt|ge
    · rw [if_pos lt]
      cases b with
      | false =>
        have no : ¬ A (point n false) := by
          rintro ⟨_, _, _, _, e⟩
          exact Bool.false_ne_true e
        rw [if_neg no]
        rfl
      | true =>
        obtain ⟨i, hi, eq⟩ := hl n lt
        rw [if_pos (show A (point n true) from ⟨lt, i, hi, eq, rfl⟩)]
        rfl
    · rw [if_neg (Nat.not_lt.mpr ge), if_neg (show ¬ A (point n b) from
        fun h => Nat.not_lt.mpr ge h.1)]

lemma noTrace (A : Ev I) (h : Cyl level A) (off : ∀ n, ¬ A (point n false))
    (on : ∀ n, A (point n true)) : False := by
  obtain ⟨n, he⟩ := sameRow h
  exact off n (he.mpr (on n))

lemma noSequence (one : (0 : K) < 1) (hs : Sigma (Cyl level)) :
    ¬ ∃ g : ℕ → Omega I → K, ∀ j, Rep (Cyl level) (stage K j) (g j) := by
  rintro ⟨g,hg⟩
  have h := hs.2.2 (fun j x => 0 < g j x) (fun j => (hg j).1 0)
  apply noTrace _ h
  · rintro i ⟨j,hj⟩
    change 0 < g j (point i false) at hj
    rw [(hg j).2, stage] at hj
    rcases Nat.lt_or_ge i j with lt|ge
    · rw [if_pos lt] at hj
      exact lt_irrefl (0 : K) hj
    · rw [if_neg (Nat.not_lt.mpr ge)] at hj
      exact lt_irrefl (0 : K) hj
  · intro i
    refine ⟨i+1, ?_⟩
    rw [(hg (i+1)).2, stage, if_pos (Nat.lt_succ_self i)]
    exact one

end OMA.S_mo_415335

namespace OMA.S_mo_415335

variable {I K : Type} {level : I → ℕ} [Field K]
    {P : K → K} {w : ℕ → K}

lemma bit (j n : ℕ) (b : Bool) : stage K j n b = 0 ∨ stage K j n b = 1 := by
  unfold stage
  rcases Nat.lt_or_ge n j with lt|ge
  · rw [if_pos lt]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [if_neg (Nat.not_lt.mpr ge)]
    exact Or.inl rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma unitPos (hw : Probability w) : (0 : K) < 1 := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  have h := hw.2.1 1
  change 0 + (w 0 + w 0) ≤ 1 at h
  rw [zero_add] at h
  exact lt_of_lt_of_le (add_pos (hw.1 0) (hw.1 0)) h

lemma costBit (p : Power P) (x : K) (h : x = 0 ∨ x = 1) : P x ≤ 1 := by
  rcases h with h|h
  · rw [h, p.1]
    exact zero_le_one
  · rw [h, p.2.1]

lemma costDiff (p : Power P) (x y : K) (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) : P (x - y) ≤ 1 := by
  rcases hy with h|h
  · rw [h, sub_zero]
    exact costBit p _ hx
  · rw [h]
    rcases hx with e|e
    · rw [e, zero_sub, p.2.2.1]
    · rw [e, sub_self, p.1]
      exact zero_le_one

lemma pairBound (hw : Probability w) (i : ℕ) {x y : K} (hx : x ≤ 1) (hy : y ≤ 1) :
    w i * (x + y) ≤ w i + w i := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) (le_of_lt (hw.1 i))
  rwa [mul_add (w i) 1 1, mul_one] at h

lemma finiteStage (d : ∀ q : Prop, Decidable q) (onto : ∀ n, ∃ i, level i = n)
    (hw : Probability w) (p : Power P) (j : ℕ) : InLp (Cyl level) w P (stage K j) := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  refine ⟨stageRep d onto j, 1, ?_⟩
  intro n
  apply le_trans _ (hw.2.1 n)
  unfold integral
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [pref, pref]
    exact add_le_add ih (pairBound hw n (costBit p _ (bit j n false)) (costBit p _ (bit j n true)))

lemma tailBound (hw : Probability w) (f : ℕ → K) (N : ℕ)
    (early : ∀ i, i < N → f i = 0) (bound : ∀ i, f i ≤ w i + w i)
    (n : ℕ) : pref f n + pref (fun i => w i + w i) N ≤ 1 := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  let W := fun i => w i + w i
  have init : ∀ m, m ≤ N → pref f m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [pref, early m hm, ih (Nat.le_of_succ_le hm), add_zero]
  rcases Nat.le_total n N with le|ge
  · rw [init n le, zero_add]
    exact hw.2.1 N
  apply le_trans _ (hw.2.1 n)
  change pref f n + pref W N ≤ pref W n
  induction n, ge using Nat.le_induction with
  | base => rw [init N (Nat.le_refl N), zero_add]
  | succ n _ ih =>
    rw [pref, add_right_comm, pref]
    exact add_le_add ih (bound n)

lemma stagesCauchy (hw : Probability w) (p : Power P) : IsCauchyLp w P (stage K) := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  intro ε he
  obtain ⟨N,hN⟩ := hw.2.2 ε he
  refine ⟨N, ?_⟩
  intro j k hj hk n
  apply lt_of_le_of_lt _ (sub_lt_comm.mp hN)
  apply le_sub_iff_add_le.mpr
  unfold integral
  apply tailBound hw
  · intro i hi
    dsimp only
    rw [stage, stage, stage, stage, if_pos (Nat.lt_of_lt_of_le hi hj),
      if_pos (Nat.lt_of_lt_of_le hi hk), if_pos (Nat.lt_of_lt_of_le hi hj),
      if_pos (Nat.lt_of_lt_of_le hi hk)]
    rw [sub_self, sub_self, p.1, add_zero, mul_zero]
  · intro i
    exact pairBound hw i (costDiff p _ _ (bit j i false) (bit k i false))
      (costDiff p _ _ (bit j i true) (bit k i true))

end OMA.S_mo_415335

namespace OMA.S_mo_415335

variable {I K : Type} {level : I → ℕ} [Field K] [LinearOrder K]
    {P : K → K} {w : ℕ → K}

lemma nonnegPower (d : ∀ q : Prop, Decidable q) (p : Power P) (x : K) : 0 ≤ P x := by
  cases d (x = 0) with
  | isTrue e => rw [e,p.1]
  | isFalse h => exact le_of_lt (p.2.2.2 x h)

variable [IsStrictOrderedRing K]

lemma intNonneg (d : ∀ q : Prop, Decidable q) (hw : Probability w) (p : Power P)
    (u : Trace K) (n : ℕ) : 0 ≤ integral w P u n := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  unfold integral
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [pref]
    exact add_nonneg ih (mul_nonneg (le_of_lt (hw.1 n))
      (add_nonneg (nonnegPower d p _) (nonnegPower d p _)))

lemma forced (d : ∀ q : Prop, Decidable q) (hw : Probability w) (p : Power P)
    {u : Trace K} (hu : TendsLp w P (stage K) u) (n : ℕ) :
    u n false = 0 ∧ u n true = 1 := by
  let _ : IsOrderedRing K := MassProof.freeOrder K
  have impossible : ¬ 0 < P (0 - u n false) + P (1 - u n true) := by
    intro pos
    have hpos := mul_pos (hw.1 n) pos
    obtain ⟨N,hN⟩ := hu _ hpos
    let j := max N (n+1)
    have nj : n < j := Nat.le_max_right _ _
    have bound := hN j (Nat.le_max_left _ _) (n+1)
    let a : Trace K := fun i b => stage K j i b - u i b
    have le := le_add_of_nonneg_left (a := w n * (P (a n false) + P (a n true)))
      (intNonneg d hw p a n)
    have bad : w n * (P (a n false) + P (a n true)) <
        w n * (P (0 - u n false) + P (1 - u n true)) := lt_of_le_of_lt le bound
    unfold a stage at bad
    rw [if_pos nj, if_pos nj] at bad
    exact lt_irrefl _ bad
  constructor
  · cases d (0 - u n false = 0) with
    | isTrue e => exact (sub_eq_zero.mp e).symm
    | isFalse h =>
      exact (impossible (add_pos_of_pos_of_nonneg (p.2.2.2 _ h) (nonnegPower d p _))).elim
  · cases d (1 - u n true = 0) with
    | isTrue e => exact (sub_eq_zero.mp e).symm
    | isFalse h =>
      exact (impossible (add_pos_of_nonneg_of_pos (nonnegPower d p _) (p.2.2.2 _ h))).elim

lemma noLimit (d : ∀ q : Prop, Decidable q) (hw : Probability w) (p : Power P) :
    ¬ ∃ u, InLp (Cyl level) w P u ∧ TendsLp w P (stage K) u := by
  rintro ⟨u, ⟨⟨g,hg⟩, _⟩, hu⟩
  have h := forced d hw p hu
  apply noTrace _ (hg.1 0)
  · intro n
    rw [hg.2, (h n).1]
    exact lt_irrefl _
  · intro n
    rw [hg.2, (h n).2]
    exact unitPos hw

end OMA.S_mo_415335

open OMA.S_mo_415335

theorem OMA.solution : type_of% @OMA.S_mo_415335.main := by
  intro d I level thin onto K _ _ _ w hw
  have hs := sigmaCyl d level thin
  refine ⟨hs, sigmaMass d w hw.1, stage K, noSequence (unitPos hw) hs, ?_⟩
  intro P p
  exact ⟨finiteStage d onto hw p, stagesCauchy hw p, noLimit d hw p⟩
