import OMAStatements.S_mo_194526

/-!
# Player I has a winning strategy

First build a generic seed column from a pair of generic columns.
A hidden partition of the rows has a bounded code plus at most one
extra point below each one in the seed, separately for each piece.

For a dense test of a finite history, run countably many extensions
to pass that test after every bounded modification indexed below
the final height. Mark that height with a one in the first column.
This gives a dense ground test on the unmodified history. Applying
it to a generic extension of the play proves that changing the last
column on a whole piece preserves genericity, even if earlier moves
were made by an arbitrary opponent.

Use one piece per later turn to cover every zero of the first column.
A generic full product must contain a row of zeros on all even columns.
-/

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K] {M N P : Matrix K} {a b : K}
variable {w : Width} {n : ℕ} {V : Set (Test K)}

lemma taller (d : Data K) (b : K) : ∃ a, b < a := by
  obtain ⟨a,h⟩ := d.above (fun _ => b)
  exact ⟨a,h 0⟩

lemma Agree.refl (b : K) (M : Matrix K) : Agree b M M := fun _ _ _ => rfl

lemma Agree.symm (h : Agree b M N) : Agree b N M := fun i x hx => (h i x hx).symm

lemma Agree.trans (h : Agree b M N) (g : Agree b N P) : Agree b M P :=
  fun i x hx => (h i x hx).trans (g i x hx)

lemma Agree.down (h : Agree b M N) (ab : a ≤ b) : Agree a M N :=
  fun i x hx => h i x (hx.trans_le ab)

lemma snap_stop (w : Width) (b : K) (M : Matrix K) : (snap w b M).stop = b := rfl

lemma snap_read {i : ℕ} {x : K} (hi : w i) (hx : x < a) :
    (snap w a M).val i x = M i x := by
  classical
  simp [snap,hi,hx]

lemma snap_same (h : ∀ i, w i → ∀ x, x < a → M i x = N i x) :
    snap w a M = snap w a N := by
  classical
  unfold snap
  congr 1
  funext i x
  split
  · next e => exact h i e.1 x e.2
  · rfl

lemma Agree.same (h : Agree b M N) (w : Width) : snap w b M = snap w b N :=
  snap_same (fun i _ => h i)

lemma generic_of_same (h : Generic V w M) (e : ∀ i, w i → M i = N i) : Generic V w N := by
  intro D mem dense
  obtain ⟨a,ha⟩ := h D mem dense
  exact ⟨a,(snap_same (a := a) (w := w) (M := M) (N := N)
    (fun i hi x _ => congrFun (e i hi) x)) ▸ ha⟩

lemma generic_zero (d : Data K) (M : Matrix K) : Generic V (width 0) M := by
  intro D _ h
  obtain ⟨N,a,_,_,hit⟩ := h M d.start
  have eq : snap (width 0) a N = snap (width 0) a M :=
    snap_same (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  exact ⟨a,eq ▸ hit⟩

lemma put_here {J : Type} (M : Matrix J) (n : ℕ) (f : Col J) : put M n f n = f := by
  simp [put]

lemma put_other {J : Type} {i n : ℕ} (h : i ≠ n) (M : Matrix J) (f : Col J) :
    put M n f i = M i := by
  simp [put,h]

lemma get_two (d : Data K) (ex : Extensible V) :
    ∃ M, Generic V (width 2) M := by
  let z : Matrix K := fun _ _ => false
  obtain ⟨a,ha⟩ := ex 0 z (generic_zero d z)
  obtain ⟨b,hb⟩ := ex 1 _ ha
  exact ⟨_,hb⟩

lemma marked (d : Data K) (gr : Ground d V) (gm : Generic V (width 2) M) (x : K) :
    ∃ z, x ≤ z ∧ M 0 z = true := by
  let D : Test K := fun p => ∃ z, x ≤ z ∧ z < p.stop ∧ p.val 0 z = true
  have mem : D ∈ V := by
    have g := gr.2 _ gr.1 (fun _ => x) (.ex (.conj (.le 1 0) (.conj (.within 0) (.one 0))))
    simpa only [eval,bind] using g
  have dense : Dense (width 2) D := by
    intro N b
    let z := max b x
    obtain ⟨a,za⟩ := taller d z
    let F : Matrix K := fun i y => if y = z then true else N i y
    refine ⟨F,a,(le_max_left b x).trans za.le,?_,z,le_max_right _ _,za,?_⟩
    · intro i y hy
      have yz : y ≠ z := ne_of_lt (hy.trans_le (le_max_left b x))
      simp [F,yz]
    · rw [snap_read (show width 2 0 from Nat.zero_lt_succ _) za]
      simp [F]
  obtain ⟨a,z,xz,za,hz⟩ := gm D mem dense
  exact ⟨z,xz,(snap_read (show width 2 0 from Nat.zero_lt_succ _) (show z < a from za)).symm.trans hz⟩

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K] {a b x z : K} {c c' : Col K}
variable {M N : Matrix K} {d : Data K} {n : ℕ} {V : Set (Test K)}

lemma next_local (eq : ∀ y, y < b → c y = c' y) (h : Next c x z) (lt : z < b) :
    Next c' x z := by
  refine ⟨h.1,(eq z lt).symm.trans h.2.1,?_⟩
  intro r xr hr
  rcases le_or_gt z r with le|gt
  · exact le
  · exact h.2.2 r xr ((eq r (gt.trans lt)).trans hr)

lemma done_same (d : Data K) (n : ℕ) (eq : ∀ x, x < b → c x = c' x) :
    done d c n b = done d c' n b := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨z,lt,h,e⟩
    exact ⟨z,lt,next_local eq h lt,e⟩
  · rintro ⟨z,lt,h,e⟩
    exact ⟨z,lt,next_local (fun y hy => (eq y hy).symm) h lt,e⟩

lemma seed_same (d : Data K) (hx : x < b)
    (eq : ∀ i, i < 2 → ∀ y, y < b → M i y = N i y) : seed d M x = seed d N x := by
  classical
  have e (n : ℕ) : done d (M 0) n x = done d (N 0) n x :=
    done_same d n (fun y hy => eq 0 (by decide) y (hy.trans hx))
  simp only [seed,e,eq 1 (by decide) x hx]

lemma read_image (d : Data K) (b : K) (M : Matrix K) :
    imageWord d (snap (width 2) b M) = snap (width 1) b (fun _ => seed d M) := by
  apply snap_same
  intro i _ x hx
  exact seed_same d hx (fun _ hi _ hy => snap_read (w := width 2) hi hy)

lemma all_codes (d : Data K) (b : K) (c : Col K) :
    ∃ a, b ≤ a ∧ ∀ x ≥ a, ∀ n, ∃ k, k < x ∧ d.read k = done d c n b := by
  have h (n : ℕ) : ∃ k, d.read k = done d c n b := by
    apply d.codes _ b
    rintro x ⟨z,lt,g,_⟩
    exact g.1.trans_lt lt
  choose k eq using h
  obtain ⟨u,hu⟩ := d.above k
  exact ⟨max b u,le_max_left _ _,fun _ ge n =>
    ⟨k n,(hu n).trans_le ((le_max_right _ _).trans ge),eq n⟩⟩

/-- On a gap in the markers, the completed pieces stay unchanged.
Past a common bound on their codes all payload bits pass through. -/
lemma long_gap (d : Data K) (b : K) (M : Matrix K)
    (gap : ∀ z ≥ b, M 0 z = false) :
    ∃ a, b ≤ a ∧ ∀ x ≥ a, ∀ n, ∃ k, k < x ∧ d.read k = done d (M 0) n x := by
  obtain ⟨a,ba,h⟩ := all_codes d b (M 0)
  refine ⟨a,ba,?_⟩
  intro x ax n
  obtain ⟨k,kx,e⟩ := h x ax n
  refine ⟨k,kx,e.trans ?_⟩
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z,lt,hz,f⟩
    exact ⟨z,lt.trans_le (ba.trans ax),hz,f⟩
  · rintro ⟨z,_,hz,f⟩
    have lt : z < b := lt_of_not_ge fun ge => by
      have e1 := hz.2.1
      rw [gap z ge] at e1
      contradiction
    exact ⟨z,lt,hz,f⟩

lemma image_dense {D : Test K} (d : Data K) (dense : Dense (width 1) D) :
    Dense (width 2) (fun p => D (imageWord d p)) := by
  classical
  intro M b
  let N : Matrix K := fun i x => if x < b then M i x else false
  obtain ⟨a,ba,h⟩ := long_gap d b N (by intro z ge; simp [N,not_lt.mpr ge])
  obtain ⟨R,r,ar,eq,hit⟩ := dense (fun _ => seed d N) a
  let P : Matrix K := fun i x => if x < a then N i x else if i = 1 then R 0 x else N i x
  have mark : P 0 = N 0 := by funext x; simp [P]
  refine ⟨P,r,ba.trans ar,?_,?_⟩
  · intro i x hx
    simp [P,N,hx,hx.trans_le ba]
  change D (imageWord d (snap (width 2) r P))
  rw [read_image]
  have same : snap (width 1) r (fun _ => seed d P) = snap (width 1) r R := by
    apply snap_same
    intro i hi x _
    have i0 : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    rcases lt_or_ge x a with lt|ge
    · apply Eq.trans _ (eq 0 x lt)
      exact seed_same d lt (by intro j _ y hy; simp [P,hy])
    · have yes : ∀ n, ∃ k, k < x ∧ d.read k = done d (P 0) n x := by
        rw [mark]
        exact h _ ge
      simp only [seed,if_pos yes]
      simp [P,not_lt.mpr ge]
  rw [same]
  exact hit

lemma first_generic (gr : Ground d V) (gm : Generic V (width 2) M) :
    Generic V (width 1) (fun _ => seed d M) := by
  intro D mem hd
  have yes : (fun p => D (imageWord d p)) ∈ V := by
    simpa only [eval] using gr.2 D mem (fun _ => d.start) .image
  obtain ⟨b,hb⟩ := gm _ yes (image_dense d hd)
  rw [read_image] at hb
  exact ⟨b,hb⟩

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K] {d : Data K} {M : Matrix K} {V : Set (Test K)}
variable {c : Col K} {n : ℕ} {a b z w x y : K}

/-- Each row is assigned the number it has in the enumeration at the
next marker. The number need only be unique within that interval. -/
def piece (d : Data K) (c : Col K) (n : ℕ) : Set K :=
  {x | ∃ z, Next c x z ∧ d.number z x = n}

lemma covers [WellFoundedLT K] (gr : Ground d V) (gm : Generic V (width 2) M) (x : K) :
    ∃ n, x ∈ piece d (M 0) n := by
  obtain ⟨z,⟨xz,mz⟩,first⟩ :=
    wellFounded_lt.has_min {r | x ≤ r ∧ M 0 r = true} (marked d gr gm x)
  exact ⟨d.number z x,z,⟨xz,mz,fun r xr mr => le_of_not_gt (first r ⟨xr,mr⟩)⟩,rfl⟩

lemma one_extra (hx : x ∈ piece d c n) (hy : y ∈ piece d c n)
    (xb : x < b) (yb : y < b) (nx : x ∉ done d c n b)
    (ny : y ∉ done d c n b) : x = y := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  have bz : b ≤ z := le_of_not_gt (fun h => nx ⟨z,h,hz,ez⟩)
  have bw : b ≤ w := le_of_not_gt (fun h => ny ⟨w,h,hw,ew⟩)
  have zw : z = w := le_antisymm
    (hz.2.2 _ (xb.le.trans bw) hw.2.1) (hw.2.2 _ (yb.le.trans bz) hz.2.1)
  subst w
  exact d.unique z x y hz.1 hw.1 (ez.trans ew.symm)

def CodedAt (d : Data K) (S : Set K) (b : K) : Prop :=
  ∃ k < b, ∃ l < b, ∃ f : Bool, ∀ x < b, x ∈ S ↔ x ∈ small d k l f

lemma code_piece (n : ℕ) (mark : seed d M b = true) :
    CodedAt d (piece d (M 0) n) b := by
  classical
  have h : ∀ j, ∃ k, k < b ∧ d.read k = done d (M 0) j b := by
    by_contra h
    simp [seed,h] at mark
  obtain ⟨k,kb,ek⟩ := h n
  have old {r : K} (hr : r ∈ d.read k) : r ∈ piece d (M 0) n := by
    rw [ek] at hr
    obtain ⟨z,_,hz,num⟩ := hr
    exact ⟨z,hz,num⟩
  refine ⟨k,kb,?_⟩
  by_cases left : ∃ y < b, y ∈ piece d (M 0) n ∧ y ∉ d.read k
  · obtain ⟨y,yb,hy,ny⟩ := left
    refine ⟨y,yb,true,?_⟩
    intro x xb
    constructor
    · intro hx
      by_cases inK : x ∈ d.read k
      · exact Or.inl inK
      · rw [ek] at inK ny
        exact Or.inr ⟨rfl,one_extra hx hy xb yb inK ny⟩
    · rintro (hx|⟨_,eq⟩)
      · exact old hx
      · exact eq ▸ hy
  · refine ⟨k,kb,false,?_⟩
    intro x xb
    simp only [small,Set.mem_ofPred_eq,Bool.false_eq_true,false_and,or_false]
    exact ⟨fun hx => by_contra fun nx => left ⟨x,xb,hx,nx⟩,old⟩

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K]

abbrev Job (K : Type) := K × K × Bool

/-- Enumerate all pairs of parameters below a given bound together with
both flags. Repetitions and extra entries are harmless. -/
lemma lists (d : Data K) :
    ∃ f : K → ℕ → Job K, ∀ b k l, k < b → l < b → ∀ e : Bool,
      ∃ j, f b j = (k,l,e) := by
  classical
  let read := fun (b : K) (m : ℕ) =>
    if h : ∃ x, x ≤ b ∧ d.number b x = m then h.choose else b
  have rev (b x : K) (hx : x < b) : read b (d.number b x) = x := by
    have h : ∃ y, y ≤ b ∧ d.number b y = d.number b x := ⟨x,hx.le,rfl⟩
    simp only [read,dif_pos h]
    exact d.unique b _ _ h.choose_spec.1 hx.le h.choose_spec.2
  refine ⟨fun b j => (read b j.unpair.1,read b j.unpair.2.unpair.1,
    decide (j.unpair.2.unpair.2 = 1)),?_⟩
  intro b k l kb lb f
  refine ⟨Nat.pair (d.number b k) (Nat.pair (d.number b l) (if f then 1 else 0)),?_⟩
  cases f <;> simp [rev b k kb,rev b l lb]

abbrev Stage (K : Type) := K × Matrix K

def Runs (s t : Stage K) : Prop := s.1 ≤ t.1 ∧ Agree s.1 s.2 t.2

lemma Runs.trans {s t u : Stage K} (a : Runs s t) (b : Runs t u) : Runs s u :=
  ⟨a.1.trans b.1,a.2.trans (b.2.down a.1)⟩

/-- Schedule job j from the list opened at stage i on step pair i j.
The first projection of an unpaired number is never larger than it. -/
noncomputable def build {Z : Type} (start : Z) (step : Z → Z → ℕ → Z) : ℕ → Z :=
  wellFounded_lt.fix (C := fun _ : ℕ => Z)
    (fun m => match m with
    | 0 => fun _ => start
    | i+1 => fun rec => step (rec i (Nat.lt_succ_self i))
      (rec i.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le i))) i.unpair.2)

lemma build_zero {Z : Type} (start : Z) (step : Z → Z → ℕ → Z) :
    build start step 0 = start := by
  rw [build,WellFounded.fix_eq]

lemma build_step {Z : Type} (start : Z) (step : Z → Z → ℕ → Z) (i : ℕ) :
    build start step (i+1) = step (build start step i)
      (build start step i.unpair.1) i.unpair.2 := by
  rw [build,WellFounded.fix_eq]

lemma sequenced (d : Data K) (R : Job K → Stage K → Prop)
    (extend : ∀ (j : Job K) (s : Stage K), ∃ t, Runs s t ∧ R j t) (s : Stage K) :
    ∃ q : ℕ → Stage K, q 0 = s ∧ (∀ i j, i ≤ j → Runs (q i) (q j)) ∧
      ∀ i k l, k < (q i).1 → l < (q i).1 → ∀ f, ∃ m, R (k,l,f) (q m) := by
  obtain ⟨list,all⟩ := lists d
  choose next works using extend
  let step (u v : Stage K) (j : ℕ) := next (list v.1 j) u
  let q := build s step
  have stage (i : ℕ) : Runs (q i) (q (i+1)) ∧
      R (list (q i.unpair.1).1 i.unpair.2) (q (i+1)) := by
    have eq : q (i+1) = step (q i) (q i.unpair.1) i.unpair.2 := build_step _ _ i
    rw [eq]
    exact works _ _
  refine ⟨q,build_zero _ _,?_,?_⟩
  · intro i j h
    induction h with
    | refl => exact ⟨le_rfl,Agree.refl _ _⟩
    | @step j _ ih => exact ih.trans (stage j).1
  · intro i k l hk hl f
    obtain ⟨j,eq⟩ := all _ k l hk hl f
    have a := (stage (Nat.pair i j)).2
    rw [Nat.unpair_pair] at a
    exact ⟨_,eq ▸ a⟩

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K] [WellFoundedLT K]

lemma row_limit (d : Data K) (a : ℕ → K) :
    ∃ u, (∀ n, a n ≤ u) ∧ ∀ x < u, ∃ i, x < a i := by
  obtain ⟨b,hb⟩ := d.above a
  obtain ⟨u,hu,least⟩ := wellFounded_lt.has_min {z | ∀ i, a i ≤ z}
    ⟨b,fun i => (hb i).le⟩
  refine ⟨u,hu,?_⟩
  intro x xu
  exact by_contra fun h => least x (fun i => le_of_not_gt (fun lt => h ⟨i,lt⟩)) xu

/-- Unite the compatible rectangles, put a one at the first row
outside their union, and take any taller cutoff. -/
lemma merged (d : Data K) (q : ℕ → Stage K) (chain : ∀ i j, i ≤ j → Runs (q i) (q j)) :
    ∃ (N : Matrix K) (u a : K), u < a ∧ N 0 u = true ∧
      (∀ i, Runs (q i) (u,N)) ∧ ∀ x < u, ∃ i, x < (q i).1 := by
  obtain ⟨u,ub,below⟩ := row_limit d (fun i => (q i).1)
  obtain ⟨a,ua⟩ := taller d u
  have coherent (i : ℕ) (x : K) : ∃ bit : Bool, ∀ m, x < (q m).1 → (q m).2 i x = bit := by
    by_cases h : ∃ m, x < (q m).1
    · obtain ⟨m,hm⟩ := h
      refine ⟨(q m).2 i x,?_⟩
      intro j hj
      rcases le_total j m with jm|mj
      · exact (chain j m jm).2 i x hj
      · exact ((chain m j mj).2 i x hm).symm
    · exact ⟨false,fun m hm => (h ⟨m,hm⟩).elim⟩
  choose B agree using coherent
  let N : Matrix K := fun i x => if x = u then true else B i x
  refine ⟨N,u,a,ua,by simp [N],?_,below⟩
  intro m
  refine ⟨ub m,?_⟩
  intro i x hx
  have e : x ≠ u := ne_of_lt (hx.trans_le (ub m))
  simp [N,e,agree i x m hx]

lemma collect (d : Data K) (R : Job K → Stage K → Prop)
    (extend : ∀ (j : Job K) (s : Stage K), ∃ t, Runs s t ∧ R j t) (s : Stage K) :
    ∃ (N : Matrix K) (u a : K), u < a ∧ N 0 u = true ∧ Runs s (u,N) ∧
      ∀ k < u, ∀ l < u, ∀ f, ∃ t, Runs t (u,N) ∧ R (k,l,f) t := by
  obtain ⟨q,zero,chain,jobs⟩ := sequenced d R extend s
  obtain ⟨N,u,a,ua,one,holds,below⟩ := merged d q chain
  refine ⟨N,u,a,ua,one,zero ▸ holds 0,?_⟩
  intro k ku l lu f
  obtain ⟨i,hi⟩ := below (max k l) (max_lt ku lu)
  obtain ⟨m,hm⟩ := jobs i k l ((le_max_left _ _).trans_lt hi)
    ((le_max_right _ _).trans_lt hi) f
  exact ⟨q m,holds m,hm⟩

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} {S U : Set K} {M N : Matrix K} {x : K} {n i : ℕ}

lemma fill_at (S : Set K) (n : ℕ) (M : Matrix K) (x : K) :
    fill S n M n x = true ↔ (x ∈ S ∧ M 0 x = false) ∨ M n x = true := by
  classical
  simp only [fill,put_here]
  split <;> simp_all

lemma fill_at_other (S : Set K) (M : Matrix K) (hi : i ≠ n) :
    fill S n M i = M i := put_other hi _ _

lemma fill_eq (n : ℕ) (hs : x ∈ S ↔ x ∈ U) (h : M i x = N i x) (h0 : M 0 x = N 0 x) :
    fill S n M i x = fill U n N i x := by
  classical
  by_cases hi : i = n
  · subst i
    simp only [fill,put_here,hs,h,h0]
  · rw [fill_at_other _ _ hi,fill_at_other _ _ hi,h]

lemma fill_miss (n : ℕ) (M : Matrix K) (h : x ∉ S) :
    fill S n M i x = M i x := by
  classical
  by_cases hi : i = n
  · subst i
    simp [fill,put,h]
  · rw [fill_at_other _ _ hi]

variable [LinearOrder K] {a b : K} {D : Test K}

lemma changed_eq (d : Data K) (n : ℕ) (k l : K) (f : Bool) (M : Matrix K) (ba : b ≤ a) :
    changedWord d n k l b f (snap (width (n+1)) a M) =
      snap (width (n+1)) b (fill (small d k l f) n M) := by
  unfold changedWord
  rw [snap_stop,min_eq_left ba]
  apply snap_same
  intro i hi x hx
  exact fill_eq n Iff.rfl (snap_read hi (hx.trans_le ba))
    (snap_read (show width (n+1) 0 from Nat.zero_lt_succ _) (hx.trans_le ba))

lemma small_short (d : Data K) (k l : K) (f : Bool) : ∃ b, ∀ x ∈ small d k l f, x < b := by
  obtain ⟨r,hr⟩ := d.short k
  obtain ⟨u,hu⟩ := taller d l
  refine ⟨max r u,?_⟩
  rintro x (h|⟨_,rfl⟩)
  · exact (hr x h).trans_le (le_max_left _ _)
  · exact hu.trans_le (le_max_right _ _)

/-- A single bounded overwrite can be absorbed into the starting
condition before invoking density. -/
lemma fill_dense (bound : ∃ b, ∀ x ∈ S, x < b) (dense : Dense (width (n+1)) D)
    (M : Matrix K) (b : K) :
    ∃ N a, b ≤ a ∧ Agree b M N ∧ D (snap (width (n+1)) a (fill S n N)) := by
  obtain ⟨r,hr⟩ := bound
  let u := max b r
  have bu : b ≤ u := le_max_left _ _
  obtain ⟨R,a,ua,eq,hit⟩ := dense (fill S n M) u
  let N : Matrix K := fun i x => if x < u then M i x else R i x
  have smallEq (i x) (hx : x < u) : N i x = M i x := if_pos hx
  have same : fill S n N = R := by
    funext i x
    rcases lt_or_ge x u with lt|ge
    · exact (fill_eq n Iff.rfl (smallEq i x lt) (smallEq 0 x lt)).trans (eq i x lt)
    · have outside : x ∉ S := fun h => (hr x h).not_ge ((le_max_right b r).trans ge)
      rw [fill_miss _ _ outside]
      exact if_neg (not_lt.mpr ge)
  refine ⟨N,a,bu.trans ua,fun i x hx => (smallEq i x (hx.trans_le bu)).symm,?_⟩
  rw [same]
  exact hit

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K]
variable {d : Data K} {M : Matrix K} {S : Set K} {V : Set (Test K)} {n : ℕ} {D : Test K}

/-- A single test asks for one common cutoff working for all small
codes below it. The marker in column zero will tell us that the
actual, possibly unbounded, change agrees locally with one of them. -/
def CheckAll (d : Data K) (n : ℕ) (D : Test K) (p : Word K) : Prop :=
  ∃ u, u < p.stop ∧ p.val 0 u = true ∧
    ∀ k < u, ∀ l < u, ∀ f : Bool, ∃ b ≤ u, D (changedWord d n k l b f p)

def request (n : ℕ) (f : Bool) : Query :=
  .ex (.conj (.le 0 3) (.changed n 2 1 0 f))

def checkAllQuery (n : ℕ) : Query :=
  .ex (.conj (.within 0) (.conj (.one 0) (.all (.imp (.lt 0 1)
    (.all (.imp (.lt 0 2) (.conj (request n false) (request n true))))))))

lemma check_ground (gr : Ground d V) (n : ℕ) (mem : D ∈ V) :
    CheckAll d n D ∈ V := by
  have h := gr.2 D mem (fun _ => d.start) (checkAllQuery n)
  have eq : (fun p => eval d D p (fun _ => d.start) (checkAllQuery n)) = CheckAll d n D := by
    funext p
    apply propext
    simp only [CheckAll,checkAllQuery,request,eval,bind,Bool.forall_bool]
  rw [eq] at h
  exact h

variable [WellFoundedLT K]

lemma check_dense (d : Data K) (h : Dense (width (n+1)) D) :
    Dense (width (n+1)) (CheckAll d n D) := by
  intro M a
  let R := fun (j : Job K) (s : Stage K) =>
    D (snap (width (n+1)) s.1 (fill (small d j.1 j.2.1 j.2.2) n s.2))
  have extend (j : Job K) (s : Stage K) : ∃ t, Runs s t ∧ R j t := by
    obtain ⟨N,b,le,eq,hit⟩ := fill_dense (small_short d j.1 j.2.1 j.2.2) h s.2 s.1
    exact ⟨(b,N),⟨le,eq⟩,hit⟩
  obtain ⟨N,u,r,ur,one,old,all⟩ := collect d R extend (a,M)
  refine ⟨N,r,old.1.trans ur.le,old.2,u,ur,?_,?_⟩
  · exact (snap_read (show width (n+1) 0 from Nat.zero_lt_succ _) ur).trans one
  intro k ku l lu f
  obtain ⟨t,ok,hit⟩ := all k ku l lu f
  refine ⟨t.1,ok.1,?_⟩
  rw [changed_eq d n k l f N (ok.1.trans ur.le)]
  have same : Agree t.1 (fill (small d k l f) n t.2) (fill (small d k l f) n N) :=
    fun i x hx => fill_eq n Iff.rfl (ok.2 i x hx) (ok.2 0 x hx)
  rw [← same.same]
  exact hit

lemma adjust (gr : Ground d V) (gen : Generic V (width (n+1)) M)
    (localCode : ∀ u, M 0 u = true → CodedAt d S u) :
    Generic V (width (n+1)) (fill S n M) := by
  intro D mem dense
  obtain ⟨a,u,ua,one,all⟩ :=
    gen _ (check_ground gr n mem) (check_dense d dense)
  change u < a at ua
  rw [snap_read (show width (n+1) 0 from Nat.zero_lt_succ _) ua] at one
  obtain ⟨k,ku,l,lu,f,agree⟩ := localCode u one
  obtain ⟨b,bu,hit⟩ := all k ku l lu f
  rw [changed_eq d n k l f M (bu.trans ua.le)] at hit
  have same : Agree b (fill S n M) (fill (small d k l f) n M) :=
    fun i x hx => fill_eq n (agree x (hx.trans_le bu)) rfl rfl
  refine ⟨b,?_⟩
  rw [same.same]
  exact hit

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K] {V : Set (Test K)}
variable {n : ℕ} {M N R : Matrix K} {d : Data K}

def LegalMove (V : Set (Test K)) (n : ℕ) (M : Matrix K) (f : Col K) : Prop :=
  Generic V (width (2*n)) M → Generic V (width (2*n+1)) (put M (2*n) f)

def Turn (d : Data K) (V : Set (Test K)) (R : Matrix K) (n : ℕ) (M : Matrix K)
    (f : Col K) : Prop :=
  LegalMove V n M f ∧ (n = 0 → f = seed d R) ∧
    ∀ j, n = j+1 → M 0 = seed d R → ∀ x ∈ piece d (R 0) j, M 0 x = false → f x = true

lemma can_start (gr : Ground d V) (gg : Generic V (width 2) R) (M : Matrix K) :
    Turn d V R 0 M (seed d R) := by
  refine ⟨?_,fun _ => rfl,fun j e => (Nat.succ_ne_zero j e.symm).elim⟩
  intro _
  apply generic_of_same (first_generic gr gg)
  intro i hi
  have e : i = 0 := Nat.lt_one_iff.mp hi
  subst i
  exact (put_here _ _ _).symm

lemma any_move (ex : Extensible V) (n : ℕ) (M : Matrix K) :
    ∃ f, LegalMove V n M f := by
  by_cases h : Generic V (width (2*n)) M
  · obtain ⟨f,hf⟩ := ex _ M h
    exact ⟨f,fun _ => hf⟩
  · exact ⟨fun _ => true,fun p => (h p).elim⟩

variable [WellFoundedLT K]

lemma has_turn (gr : Ground d V) (ex : Extensible V) (gg : Generic V (width 2) R)
    (n : ℕ) (M : Matrix K) : ∃ f, Turn d V R n M f := by
  cases n with
  | zero => exact ⟨_,can_start gr gg M⟩
  | succ j =>
    obtain ⟨f,legal⟩ := any_move ex (j+1) M
    by_cases first : M 0 = seed d R
    · let i := 2*(j+1)
      have nz : 0 ≠ i := by unfold i; omega
      let P := put M i f
      have zero : P 0 = M 0 := put_other nz M f
      let S := piece d (R 0) j
      let N := fill S i P
      refine ⟨N i,?_,fun e => (Nat.succ_ne_zero j e).elim,?_⟩
      · intro h
        have next : Generic V (width (i+1)) N := by
          apply adjust gr (legal h)
          intro u hu
          apply code_piece
          change P 0 u = true at hu
          rw [zero,first] at hu
          exact hu
        apply generic_of_same next
        intro k _
        change N k = put M i (N i) k
        by_cases ki : k = i
        · subst k
          exact (put_here _ _ _).symm
        · rw [put_other ki]
          exact (fill_at_other S P ki).trans (put_other ki M f)
      · intro m em _ x hx h0
        have eq := Nat.succ.inj em
        subst m
        exact (fill_at S i P x).mpr (Or.inl ⟨hx,(congrFun zero x).trans h0⟩)
    · exact ⟨f,legal,fun h => (Nat.succ_ne_zero j h).elim,fun _ _ e => (first e).elim⟩

end OMA.S_mo_194526

namespace OMA.S_mo_194526

variable {K : Type} [LinearOrder K] {V : Set (Test K)} {R M N : Matrix K}
variable {d : Data K} {n : ℕ} {f : Col K}

lemma turn_same (h : Turn d V R n M f) (eq : ∀ i < 2*n, M i = N i) :
    Turn d V R n N f := by
  refine ⟨?_,h.2.1,?_⟩
  · intro g
    have gm : Generic V (width (2*n)) M := generic_of_same g (fun i hi => (eq i hi).symm)
    apply generic_of_same (h.1 gm)
    intro i hi
    by_cases e : i = 2*n
    · subst i
      simp [put]
    · rw [put_other e,put_other e]
      exact eq i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) e)
  · intro j en fst x hx nx
    have e : M 0 = N 0 := eq 0 (by omega)
    exact h.2.2 j en (e.trans fst) x hx ((congrFun e x).trans nx)

/-- For the full countable product a rectangle may set an entire
new row to zero, including every future turn of the first player. -/
lemma blank_row (gr : Ground d V) (gm : Generic V full M) :
    ∃ x, ∀ j, M (2*j) x = false := by
  let D : Test K := fun p => ∃ x, x < p.stop ∧ ∀ j, p.val (2*j) x = false
  have mem : D ∈ V := by
    simpa only [eval,bind] using
      gr.2 _ gr.1 (fun _ => d.start) (.ex (.conj (.within 0) (.zeroEven 0)))
  have dense : Dense full D := by
    intro N b
    obtain ⟨a,ba⟩ := taller d b
    let P : Matrix K := fun i y => if y = b then false else N i y
    refine ⟨P,a,ba.le,?_,b,ba,?_⟩
    · intro i y hy
      simp [P,hy.ne]
    · intro j
      rw [snap_read (show full (2*j) from trivial) ba]
      simp [P]
  obtain ⟨a,x,hx,h⟩ := gm D mem dense
  exact ⟨x,fun j => (snap_read (show full (2*j) from trivial)
    (show x < a from hx)).symm.trans (h j)⟩

def pad {J : Type} (n : ℕ) (h : Fin (2*n) → Col J) : Matrix J :=
  fun i => if e : i < 2*n then h ⟨i,e⟩ else fun _ => false

variable [WellFoundedLT K]

lemma strategy (gr : Ground d V) (ex : Extensible V) (gg : Generic V (width 2) R) :
    ∃ s : Strategy K, ∀ n M, Turn d V R n M (s n (past M n)) := by
  choose s hs using fun n h => has_turn gr ex gg n (pad n h)
  refine ⟨s,?_⟩
  intro n M
  apply turn_same (hs n (past M n))
  intro i hi
  simp [pad,hi,past]

lemma wins_of_turns (gr : Ground d V) (gg : Generic V (width 2) R)
    {s : Strategy K} (good : ∀ n M, Turn d V R n M (s n (past M n))) : Wins V s := by
  refine ⟨fun n M => (good n M).1,?_⟩
  intro M follows gen
  have fst : M 0 = seed d R := (follows 0).trans ((good 0 M).2.1 rfl)
  obtain ⟨x,hx⟩ := blank_row gr gen
  obtain ⟨j,hj⟩ := covers gr gg x
  have setBit := (good (j+1) M).2.2 j rfl fst x hj (hx 0)
  have one : M (2*(j+1)) x = true := (congrFun (follows (j+1)) x).trans setBit
  exact Bool.false_ne_true ((hx (j+1)).symm.trans one)

end OMA.S_mo_194526

open OMA.S_mo_194526

theorem OMA.solution : type_of% @OMA.S_mo_194526.main := by
  intro K order wf d V gr ex
  obtain ⟨R,gg⟩ := get_two d ex
  obtain ⟨s,good⟩ := strategy gr ex gg
  exact ⟨s,wins_of_turns gr gg good⟩
