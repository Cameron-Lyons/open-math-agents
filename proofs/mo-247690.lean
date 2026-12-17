import OMAStatements.S_mo_247690

namespace OMA.S_mo_247690

variable {K : Type} [LinearOrder K] {U : Measure K} {g : K → K} {f : List K → K}


theorem dne (D : Decisions) {p : Prop} (h : ¬ p → False) : p := by
  cases D p with
  | isTrue y => exact y
  | isFalse n => exact False.elim (h n)

theorem split_prop (D : Decisions) (p : Prop) : p ∨ ¬ p := by
  cases D p with
  | isTrue y => exact Or.inl y
  | isFalse n => exact Or.inr n

theorem miss {p : K → Prop} (n : ¬ U.large p) : U.large (fun x => ¬ p x) :=
  (U.ultra p).resolve_left n

theorem always (U : Measure K) {p : K → Prop} (h : ∀ x, p x) : U.large p :=
  U.up (U.tails U.zero) fun x _ => h x

theorem choose_cell (D : Decisions) (U : Measure K) (a : K)
    (p : K → K → Prop) (h : U.large (fun x => ∃ i, i < a ∧ p i x)) :
    ∃ i, i < a ∧ U.large (p i) := by
  apply dne D
  intro n
  have hm := U.complete a (fun i x => ¬ p i x) (fun i l =>
    miss (U := U) (p := p i) (fun hp => n ⟨i, l, hp⟩))
  obtain ⟨x, ⟨i, l, hi⟩, fail⟩ := U.hit (U.both h hm)
  exact fail i l hi

theorem bound (U : Measure K) : Regular K := by
  intro a f
  exact U.hit (U.complete a (fun i x => f i < x) fun i _ => U.tails (f i))

theorem repeat_rows (U : Measure K) : Repetition K := by
  intro a bit
  let p := fun k x => bit x k ↔ U.large (fun y => bit y k)
  have each : ∀ k, U.large (p k) := by
    intro k
    rcases U.ultra (fun y => bit y k) with yes|no
    · exact U.up yes fun _ hx => ⟨fun _ => yes, fun _ => hx⟩
    · have notAll : ¬ U.large (fun y => bit y k) := by
        intro b
        obtain ⟨x, h1, h2⟩ := U.hit (U.both no b)
        exact h1 h2
      exact U.up no fun _ hx =>
        ⟨fun h => False.elim (hx h), fun h => False.elim (notAll h)⟩
  have rows := U.complete a p (fun k _ => each k)
  obtain ⟨i, hi⟩ := U.hit rows
  obtain ⟨j, hj, lt⟩ := U.hit (U.both rows (U.tails i))
  exact ⟨i, j, lt, fun k hk => (hi k hk).trans (hj k hk).symm⟩

def High (U : Measure K) (g : K → K) :=
  ∀ b : K, U.large (fun x => b < g x)

theorem bounded_cell (D : Decisions) (U : Measure K) (g : K → K) (n : ¬ High U g) :
    ∃ i, U.large (fun x => g x = i) := by
  apply dne D
  intro h
  apply n
  intro b
  obtain ⟨a, ba⟩ := U.hit (U.tails b)
  have m := U.complete a (fun i x => g x ≠ i) (fun i _ =>
    miss (U := U) (p := fun x => g x = i) (fun p => h ⟨i, p⟩))
  exact U.up m fun x hx => ba.trans_le
    (le_of_not_gt fun l => hx _ l rfl)

theorem no_drop {Z : Type} {r : Z → Z → Prop} (w : WellFounded r)
    (z : ℕ → Z) (h : ∀ n, r (z (n+1)) (z n)) : False := by
  have avoid : ∀ t, ∀ n, z n ≠ t := by
    intro t
    apply w.induction t
    intro u ih n eq
    exact ih (z (n+1)) (eq ▸ h n) (n+1) rfl
  exact avoid (z 0) 0 rfl

/-- One deterministic replacement at each stage suffices. Countable
completeness rules out an endless descent modulo the filter. -/
theorem stop (D : Decisions) (U : Measure K) (good : (K → K) → Prop)
    (step : (K → K) → K → K)
    (less : ∀ g, High U g → ¬ good g →
      High U (step g) ∧ U.large (fun x => step g x < g x)) :
    ∃ g, High U g ∧ good g := by
  apply dne D
  intro bad
  let z : ℕ → K → K := Nat.rec id (fun _ v => step v)
  have next : ∀ n, z (n+1) = step (z n) := fun _ => rfl
  have high : ∀ n, High U (z n) := by
    intro n
    induction n with
    | zero => exact U.tails
    | succ n ih =>
      rw [next]
      exact (less _ ih (fun h => bad ⟨_, ih, h⟩)).1
  have drop := U.countable (fun n x => z (n+1) x < z n x)
    (fun n => (less _ (high n) (fun h => bad ⟨_, high n, h⟩)).2)
  obtain ⟨x, hx⟩ := U.hit drop
  exact no_drop U.wf (fun n => z n x) hx

end OMA.S_mo_247690

namespace OMA.S_mo_247690

variable {K : Type} [LinearOrder K] {U : Measure K} {g : K → K} {f : List K → K}


/-- Hold a finite list fixed, then take n iterated measure quantifiers. -/
def Vote (U : Measure K) (g : K → K) (f : List K → K) : ℕ → List K → K → Prop
  | 0, s, i => f s = i
  | n+1, s, i => U.large (fun x => Vote U g f n (s ++ [g x]) i)

theorem unique_vote {n : ℕ} {s : List K} {i j : K}
    (hi : Vote U g f n s i) (hj : Vote U g f n s j) : i = j := by
  induction n generalizing s with
  | zero =>
    rw [Vote] at hi hj
    exact hi.symm.trans hj
  | succ n ih =>
    rw [Vote] at hi hj
    obtain ⟨x, a, b⟩ := U.hit (U.both hi hj)
    exact ih a b

theorem tail_vote (D : Decisions) (reg : Regressive U.toOrdData f)
    (g : K → K) {a : K} (pos : U.zero < a) (n : ℕ) (s : List K) :
    ∃ b, b < a ∧ Vote U g f n (a :: s) b := by
  induction n generalizing s with
  | zero => exact ⟨_, reg a pos s, by rw [Vote]⟩
  | succ n ih =>
    have h := choose_cell D U a (fun i x => Vote U g f n ((a :: s) ++ [g x]) i)
      (always U fun x => ih (s ++ [g x]))
    obtain ⟨i, lt, vote⟩ := h
    exact ⟨i, lt, by rw [Vote]; exact vote⟩

def prediction (U : Measure K) (f : List K → K) (g : K → K) (n : ℕ) (x : K) :=
  U.first (fun b => b < g x ∧ Vote U g f n [g x] b)

def Settled (U : Measure K) (g : K → K) (f : List K → K) (n : ℕ) :=
  ∃ i, Vote U g f (n+1) [] i

theorem predicts (D : Decisions) (reg : Regressive U.toOrdData f)
    (high : High U g) (n : ℕ) :
    U.large (fun x => prediction U f g n x < g x ∧
      Vote U g f n [g x] (prediction U f g n x)) :=
  U.up (high U.zero) fun _ hx => U.picks (tail_vote D reg g hx n [])

theorem lower_color (D : Decisions) (reg : Regressive U.toOrdData f)
    (high : High U g) (n : ℕ) (bad : ¬ Settled U g f n) :
    High U (prediction U f g n) ∧ U.large (fun x => prediction U f g n x < g x) := by
  have votes := predicts D reg high n
  refine ⟨?_, U.up votes fun _ h => h.1⟩
  apply dne D
  intro bounded
  obtain ⟨i, hi⟩ := bounded_cell D _ _ bounded
  apply bad
  refine ⟨i, ?_⟩
  rw [Vote]
  exact U.up (U.both votes hi) fun _ h => h.2 ▸ h.1.2

def back (U : Measure K) (C : K → Prop) (a : K) :=
  U.first fun b => ∀ i, i < a → C i → i ≤ b

theorem lower_club (D : Decisions) {C : K → Prop} (club : Club U.toOrdData C)
    (high : High U g) (bad : ¬ U.large (fun x => C (g x))) :
    High U (fun x => back U C (g x)) ∧ U.large (fun x => back U C (g x) < g x) := by
  have ub (a : K) : ∀ i, i < a → C i → i ≤ back U C a :=
    U.picks (p := fun b => ∀ i, i < a → C i → i ≤ b)
      ⟨a, fun _ h _ => h.le⟩
  constructor
  · intro b
    obtain ⟨i, l, c⟩ := club.1 b
    exact U.up (high i) fun x h => l.trans_le (ub _ i h c)
  · apply U.up (U.both (high U.zero) (miss bad))
    intro x h
    apply dne D
    intro nn
    apply h.2
    apply club.2 _ h.1
    intro b lb
    apply dne D
    intro missC
    have u : ∀ i, i < g x → C i → i ≤ b :=
      fun i l c => le_of_not_gt fun h' => missC ⟨i,h',l,c⟩
    exact nn ((U.minimal (p := fun b => ∀ i, i < g x → C i → i ≤ b) u).trans_lt lb)

end OMA.S_mo_247690

namespace OMA.S_mo_247690

variable {K : Type} [LinearOrder K] {U : Measure K} {g : K → K} {f : List K → K}


def selectNat (D : Decisions) (p : ℕ → Prop) : ℕ :=
  letI : DecidablePred p := fun n => D (p n)
  @dite ℕ (∃ n, p n) (D _) (fun h => Nat.find h) (fun _ => 0)

theorem select_spec (D : Decisions) {p : ℕ → Prop} (h : ∃ n, p n) :
    p (selectNat D p) := by
  let _ : DecidablePred p := fun n => D (p n)
  unfold selectNat
  rw [dif_pos h]
  exact Nat.find_spec h

/-- Local normalization for this club and this coloring only.
A failed test selects a particular smaller representative. -/
theorem prepare (D : Decisions) {C : K → Prop} (club : Club U.toOrdData C)
    (reg : Regressive U.toOrdData f) :
    ∃ g, High U g ∧ U.large (fun x => C (g x)) ∧ ∀ n, Settled U g f n := by
  let inC := fun g : K → K => U.large (fun x => C (g x))
  let fails := fun g n => ¬ Settled U g f n
  let good := fun g => inC g ∧ ∀ n, Settled U g f n
  let step := fun g => @ite (K → K) (inC g) (D _)
    (prediction U f g (selectNat D (fails g))) (fun x => back U C (g x))
  apply stop D U good step
  intro g high no
  rcases split_prop D (inC g) with yes|absent
  · have n : ∃ k, fails g k := by
      apply dne D
      exact fun h => no ⟨yes, fun i => dne D fun bad => h ⟨i, bad⟩⟩
    dsimp only [step]
    rw [if_pos yes]
    exact lower_color D reg high _ (select_spec D n)
  · dsimp only [step]
    rw [if_neg absent]
    exact lower_club D club high absent

def Keeps (U : Measure K) (g : K → K) (f : List K → K) (s : List K) (y : K) :=
  ∀ (n : ℕ) (i : K), Vote U g f (n+1) s i → Vote U g f n (s ++ [y]) i

theorem keeps_many (D : Decisions) (U : Measure K) (g : K → K) (f : List K → K)
    (s : List K) : U.large (fun x => Keeps U g f s (g x)) := by
  apply U.countable (fun n x => ∀ i, Vote U g f (n+1) s i → Vote U g f n (s ++ [g x]) i)
  intro n
  rcases split_prop D (∃ i, Vote U g f (n+1) s i) with ⟨i, h⟩|bad
  · have v := h
    rw [Vote] at v
    exact U.up v fun _ l _ m => (unique_vote h m) ▸ l
  · exact always U fun _ i h => False.elim (bad ⟨i,h⟩)

def Earlier (a : K) (s : List K) := ∀ i ∈ s, i < a

/-- No cardinal arithmetic and no simultaneous choice of bijections
with smaller ordinals are needed for intersection over all histories. -/
theorem all_histories (U : Measure K) (a : K)
    (p : List K → K → Prop) (many : ∀ s, U.large (p s)) :
    U.large (fun x => ∀ s, Earlier a s → p s x) := by
  have len : ∀ n : ℕ, ∀ q : List K → K → Prop, (∀ s, U.large (q s)) →
      U.large (fun x => ∀ s, s.length = n → Earlier a s → q s x) := by
    intro n
    induction n with
    | zero =>
      intro q h
      apply U.up (h [])
      intro x ok s l _
      cases s with
      | nil => exact ok
      | cons _ _ => exact False.elim (Nat.succ_ne_zero _ l)
    | succ n ih =>
      intro q h
      have z := U.complete a (fun i x => ∀ s : List K, s.length = n → Earlier a s →
        q (i :: s) x) fun i _ => ih (fun s => q (i :: s)) (fun s => h (i :: s))
      apply U.up z
      intro x ok s l ear
      cases s with
      | nil => exact False.elim (Nat.succ_ne_zero _ l.symm)
      | cons i t =>
        exact ok i (ear i List.mem_cons_self) t (Nat.succ.inj l)
          (fun j h' => ear j (List.mem_cons_of_mem _ h'))
  have z := U.countable (fun n x => ∀ s : List K, s.length = n → Earlier a s → p s x)
    (fun n => len n p many)
  exact U.up z fun x h s => h s.length s rfl

end OMA.S_mo_247690

namespace OMA.S_mo_247690

variable {K : Type} [LinearOrder K] {U : Measure K} {g : K → K} {f : List K → K}


variable {C : K → Prop}

def Ready (U : Measure K) (g : K → K) (C : K → Prop) (f : List K → K)
    (a : K) (q : K → K) (y : K) :=
  C y ∧ (∀ i, i < a → q i < y) ∧
    ∀ s, Earlier a s → Keeps U g f (s.map q) y

theorem available (D : Decisions) (high : High U g)
    (inside : U.large (fun x => C (g x))) (f : List K → K) (a : K) (q : K → K) :
    ∃ y, Ready U g C f a q y := by
  have gt := U.complete a (fun i x => q i < g x) fun i _ => high (q i)
  have ok := all_histories U a (fun s x => Keeps U g f (s.map q) (g x))
    fun s => keeps_many D U g f (s.map q)
  obtain ⟨x, hx⟩ := U.hit (U.both inside (U.both gt ok))
  exact ⟨g x, hx⟩

theorem build (D : Decisions) (high : High U g)
    (inside : U.large (fun x => C (g x))) (f : List K → K) :
    ∃ h : K → K, ∀ a, Ready U g C f a h (h a) := by
  let step := fun (a : K) (r : ∀ i, i < a → K) =>
    U.first (Ready U g C f a (fun i => if hi : i < a then r i hi else U.zero))
  let h : K → K := WellFounded.fix (C := fun _ => K) U.wf step
  refine ⟨h, ?_⟩
  intro a
  let q := fun i => if i < a then h i else U.zero
  have ea : h a = U.first (Ready U g C f a q) := by
    unfold h
    rw [WellFounded.fix_eq]
    rfl
  have eh : ∀ i, i < a → q i = h i := fun _ hi => if_pos hi
  have p : Ready U g C f a q (h a) := by
    rw [ea]
    exact U.picks (available D high inside f a q)
  refine ⟨p.1, fun i hi => ?_, fun s hs => ?_⟩
  · rw [← eh i hi]
    exact p.2.1 i hi
  · have eq : s.map q = s.map h := List.map_congr_left fun i hi => eh i (hs i hi)
    rw [← eq]
    exact p.2.2 s hs

end OMA.S_mo_247690

namespace OMA.S_mo_247690

variable {K : Type} [LinearOrder K] {U : Measure K} {g : K → K} {f : List K → K}


variable {C : K → Prop}

theorem carry {h : K → K} (hr : ∀ a, Ready U g C f a h (h a))
    (s : List K) (inc : Inc s) :
    ∀ (n : ℕ) (i : K), Vote U g f (n + s.length) [] i → Vote U g f n (s.map h) i := by
  suffices this : ∀ t : List K, Inc t.reverse → ∀ (n : ℕ) (i : K),
      Vote U g f (n + t.reverse.length) [] i → Vote U g f n (t.reverse.map h) i by
    have z := this s.reverse
    rw [List.reverse_reverse] at z
    exact z inc
  intro t
  induction t with
  | nil => exact fun _ _ _ vote => vote
  | cons x t ih =>
    rw [List.reverse_cons]
    intro asc n i vote
    have p := List.pairwise_append.mp asc
    have earlier : Earlier x t.reverse := fun a ha => p.2.2 a ha x List.mem_cons_self
    rw [List.map_append]
    apply (hr x).2.2 t.reverse earlier n i
    apply ih p.1 (n+1) i
    rw [List.length_append] at vote
    rw [Nat.add_right_comm n 1, Nat.add_assoc]
    exact vote

theorem long (D : Decisions) (U : Measure K)
    (C : K → Prop) (club : Club U.toOrdData C)
    (f : List K → K) (reg : Regressive U.toOrdData f) :
    ∃ h, Homogeneous C f h := by
  obtain ⟨g, high, inside, settled⟩ := prepare D club reg
  obtain ⟨h, hr⟩ := build D high inside f
  refine ⟨h, fun i => (hr i).1, fun i j ij => (hr j).2.1 i ij, ?_⟩
  have existsVote : ∀ n, ∃ i, Vote U g f n [] i := by
    intro n
    cases n with
    | zero => exact ⟨f [], by rw [Vote]⟩
    | succ n => exact settled n
  intro s t is' it len
  obtain ⟨i, vote⟩ := existsVote s.length
  have hs := carry hr s is' 0 i (by rw [Nat.zero_add]; exact vote)
  have ht := carry hr t it 0 i (by rw [Nat.zero_add, ← len]; exact vote)
  rw [Vote] at hs ht
  exact hs.trans ht.symm

end OMA.S_mo_247690

namespace OMA.S_mo_247690


variable {K : Type} [LinearOrder K]

theorem fast (o : OrdData K) (reg : Regular K) (F : K → K) :
    ∃ h : K → K, ∀ i j, i < j → h i < h j ∧ F (h i) < h j := by
  let req := fun (j : K) (r : ∀ i, i < j → K) (b : K) =>
    ∀ i (l : i < j), max (r i l) (F (r i l)) < b
  let step := fun j r => o.first (req j r)
  let h := WellFounded.fix (C := fun _ => K) o.wf step
  refine ⟨h, ?_⟩
  intro i j ij
  have ok : req j (fun i _ => h i) (h j) := by
    have eq : h j = step j (fun i _ => h i) := WellFounded.fix_eq _ _ _
    rw [eq]
    apply o.picks
    obtain ⟨b, hb⟩ := reg j fun i => max (h i) (F (h i))
    exact ⟨b, hb⟩
  exact ⟨(le_max_left _ _).trans_lt (ok i ij), (le_max_right _ _).trans_lt (ok i ij)⟩

end OMA.S_mo_247690

namespace OMA.S_mo_247690


/-- A bound for all possible decisions at once. Locally there are
real codes. The bound does not depend on a simultaneous enumeration
of these sets of codes. -/
theorem local_bound (K : Type) [LinearOrder K] : LocalBound K := by
  intro o reg a limit R P A blank row small trace bounded thin forces agree
  let works := fun (d : K) (r : R) (u : K → A) (b : K) =>
    ∃ q c, forces q r c ∧ c < b ∧
      (∀ k, k < d → u k = row q k) ∧ ∀ k, b ≤ k → row q k = blank
  let cost := fun d r u => o.first (works d r u)
  let F := fun d => o.first (fun t => ∀ (r : R) (p : P), cost d r (row p) < t)
  have local_lt : ∀ d r p, cost d r (row p) < F d := by
    intro d
    refine o.picks (p := fun t => ∀ (r : R) (p : P), cost d r (row p) < t) ?_
    obtain ⟨code, covers⟩ := trace d
    obtain ⟨t, ht⟩ := small fun r s => cost d r (code s)
    refine ⟨t, ?_⟩
    intro r p
    obtain ⟨s, hs⟩ := covers p
    have eq : works d r (row p) = works d r (code s) := by
      funext b
      apply propext
      constructor
      · rintro ⟨q, c, hc, cb, same, endq⟩
        exact ⟨q, c, hc, cb, fun k kd => (hs k kd).trans (same k kd), endq⟩
      · rintro ⟨q, c, hc, cb, same, endq⟩
        exact ⟨q, c, hc, cb, fun k kd => (hs k kd).symm.trans (same k kd), endq⟩
    unfold cost
    rw [eq]
    exact ht r s
  obtain ⟨h, along⟩ := fast o reg F
  obtain ⟨t, ht⟩ := reg a h
  refine ⟨t, ?_⟩
  intro p r b dec
  obtain ⟨i, ia, gap⟩ := thin p h fun k j kj _ => (along k j kj).1
  obtain ⟨j, ij, ja⟩ := limit i ia
  let d := h i
  let u := cost d r (row p)
  have hu : works d r (row p) u := by
    apply o.picks
    obtain ⟨m, hm⟩ := bounded p
    obtain ⟨v, hv⟩ := small fun _ _ => b
    exact ⟨max m v, p, b, dec, (hv r r).trans_le (le_max_right _ _),
      fun _ _ => rfl, fun k l => hm k ((le_max_left m v).trans l)⟩
  obtain ⟨q, c, dc, cu, same, empty⟩ := hu
  have uj : u < h j := (local_lt d r p).trans (along i j ij).2
  have eq : b = c := by
    apply agree p q r _ _ dec dc
    intro k
    rcases lt_or_ge k d with kd|dk
    · exact Or.inl (same k kd)
    rcases lt_or_ge k (h j) with kj|jk
    · exact Or.inr (Or.inl (gap j ja k dk kj))
    · exact Or.inr (Or.inr (empty k (uj.le.trans jk)))
  exact eq ▸ cu.trans (uj.trans (ht j ja))

end OMA.S_mo_247690

namespace OMA.S_mo_247690

variable {K : Type} [LinearOrder K] {U : Measure K} {g : K → K} {f : List K → K}


theorem fit_of_long {C : K → Prop} {h : K → K} (hom : Homogeneous C f h)
    (e : ℕ → K) (n : ℕ) : Fit C f e (h ∘ e) n := by
  refine ⟨fun i _ => hom.1 (e i), ?_, ?_⟩
  · intro i j _ _
    refine ⟨hom.2.1 _ _, ?_⟩
    intro lt
    rcases lt_trichotomy (e i) (e j) with l|eq|r
    · exact l
    · exact False.elim (lt.ne (congrArg h eq))
    · exact False.elim (lt.asymm (hom.2.1 _ _ r))
  · intro s t _ _ hs ht len
    rw [← List.map_map, ← List.map_map]
    exact hom.2.2 _ _ hs ht (by rw [List.length_map, List.length_map, len])

theorem pattern (D : Decisions) (U : Measure K) (o : OrdData K) : PatternTest o := by
  intro C club f reg e fail
  have eq : o.zero = U.zero := le_antisymm (o.bottom _) (U.bottom _)
  unfold Club at club
  unfold Regressive at reg
  rw [eq] at club reg
  obtain ⟨h, hom⟩ := long D U C club f reg
  obtain ⟨Z, r, wf, rank, drop⟩ := fail
  exact no_drop wf (fun n => rank (part (h ∘ e) n))
    fun n => drop (h ∘ e) n (fit_of_long hom e (n+1))

theorem comparison (D : Decisions) (T : Type) [LinearOrder T] (sp : Spectrum T) :
    Necessary T ∧ ¬ Columns T := by
  constructor
  · intro a
    obtain ⟨b, lt, ⟨U⟩⟩ := sp a
    exact ⟨b, lt, bound U, repeat_rows U, pattern D U⟩
  · rintro ⟨a, bit, sep⟩
    obtain ⟨b, lt, ⟨U⟩⟩ := sp a
    obtain ⟨i, j, ij, same⟩ := repeat_rows U ⟨a, lt⟩ fun i k => bit i.val k.val
    obtain ⟨k, ka, diff⟩ := sep i.val j.val ij
    exact diff (same ⟨k, ka.trans lt⟩ ka)

end OMA.S_mo_247690

open OMA.S_mo_247690

theorem OMA.solution : type_of% @OMA.S_mo_247690.main := by
  intro D
  exact ⟨fun _ _ => long D, fun _ _ => comparison D _, local_bound⟩
