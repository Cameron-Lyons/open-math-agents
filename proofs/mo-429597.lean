import OMAStatements.S_mo_429597
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Choose

/-!
For each node store its time history as one discrete coordinate.
Also store the row of child values for each node and time below
the last as one discrete coordinate. The two types of coordinates
range over countable groups (count_tracks). Agreement of coordinates
and eventual-value tests are now closed conditions (closed_link).
Revealing just time zero is injective by unique_paths.

To show strictness, interpolate the finitely many values requested
of the n-th child, including a freely prescribed final value.
Thus all successor tests up to the last time can hold even when
the root's children alternate at the last time (separate).
-/

namespace OMA.S_mo_429597

open Set Order Cardinal

variable {J : Type*} [LinearOrder J] {f g : J → ℤ}

theorem step_zero : Steps (0 : J → ℤ) := ⟨∅,fun _ _ _ => rfl⟩

theorem Steps.add (hf : Steps f) (hg : Steps g) : Steps (f + g) := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨t,k⟩ := hg
  refine ⟨s ∪ t,fun i j e => ?_⟩
  exact congrArg₂ (· + ·) (h i j fun l hl => e l (Finset.mem_union_left _ hl))
    (k i j fun l hl => e l (Finset.mem_union_right _ hl))

theorem Steps.neg (hf : Steps f) : Steps (-f) := by
  obtain ⟨s,h⟩ := hf
  exact ⟨s,fun i j e => congrArg Neg.neg (h i j e)⟩

def tracks (A : Type*) [LinearOrder A] : AddSubgroup (A → ℤ) where
  carrier := {x | Steps x}
  zero_mem' := step_zero
  add_mem' := Steps.add
  neg_mem' := Steps.neg

theorem tail_steps {h : ℕ → ℤ} {y : ℤ} {m : ℕ} (e : ∀ n ≥ m, h n = y) :
    Steps h := by
  refine ⟨Finset.range m,fun i j eq => ?_⟩
  have one : ∀ a b, (∀ k ∈ Finset.range m, k < a ↔ k < b) → a < b → m ≤ a := by
    intro a b hh ab
    by_contra! ha
    exact lt_irrefl a ((hh a (Finset.mem_range.mpr ha)).mpr ab)
  rcases lt_trichotomy i j with ij|rfl|ji
  · have mi := one i j eq ij
    exact (e i mi).trans (e j (mi.trans ij.le)).symm
  · rfl
  · have mj := one j i (fun k hk => (eq k hk).symm) ji
    exact (e i (mj.trans ji.le)).trans (e j mj).symm

theorem same_tail {h : ℕ → ℤ} {x y : ℤ} (hx : ∃ m, ∀ n ≥ m, h n = x)
    (hy : ∃ m, ∀ n ≥ m, h n = y) : x = y := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact (hm _ (le_max_left m n)).symm.trans (hn _ (le_max_right m n))


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Cardinal Order Set

theorem big_group : Uncountable G := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨n,hn⟩ := hf (fun s : Node => f (s.headD 0) s + 1)
  have h : f n [n] = f n [n] + 1 := congrFun hn [n]
  omega

theorem count_open (a : W) : Countable (Iio a.val) := by
  apply countable_coe_iff.mpr
  rw [← le_aleph0_iff_set_countable, mk_Iio_ordinal, ← lift_aleph0.{1,0}, lift_le]
  exact lt_aleph_one_iff.mp (lt_ord.mp (mem_Iio.mp a.2))

theorem count_shut (a : W) : Countable (Iic a.val) := by
  apply countable_coe_iff.mpr
  apply (countable_insert.mpr (countable_coe_iff.mp (count_open a)) :
    (insert a.val (Iio a.val)).Countable).mono
  intro i hi
  exact (mem_Iic.mp hi).eq_or_lt.elim (fun e => Or.inl e) (fun l => Or.inr l)

variable {J : Type*} [LinearOrder J]

theorem count_tracks [Countable J] : Countable (tracks J) := by
  classical
  let bits (s : Finset J) (i : J) : s → Prop := fun k => k.val < i
  let read : (Σ s : Finset J, (s → Prop) → ℤ) → (J → ℤ) :=
    fun w i => w.2 (bits w.1 i)
  apply countable_coe_iff.mpr
  apply (countable_range read).mono
  intro f hf
  obtain ⟨s,h⟩ : Steps f := hf
  refine ⟨⟨s,Function.extend (bits s) f (fun _ => 0)⟩,?_⟩
  funext i
  change Function.extend (bits s) f (fun _ => 0) (bits s i) = f i
  rw [Function.extend_def]
  split
  next e =>
    apply h
    intro k hk
    exact Iff.of_eq (congrFun (Classical.choose_spec e) ⟨k,hk⟩)
  next e => exact (e ⟨i,rfl⟩).elim


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set Order Cardinal

variable {a : Time}

theorem constant_below {f : Iic a → ℤ} (hf : Steps f) (i : Time)
    (ia : i ≤ a) (li : IsSuccLimit i) :
    ∃ t < i, ∀ j (hj : j ≤ a), t ≤ j → j ≤ i →
      f ⟨j,hj⟩ = f ⟨i,ia⟩ := by
  obtain ⟨s,h⟩ := hf
  have cut : ∃ t < i, ∀ k ∈ s, k.val < i → k.val < t := by
    let r := s.filter (fun k => k.val < i)
    by_cases hr : r.Nonempty
    · obtain ⟨k,hk,big⟩ := r.exists_max_image Subtype.val hr
      refine ⟨succ k.val,li.succ_lt (Finset.mem_filter.mp hk).2,fun m hm mi => ?_⟩
      exact (big m (Finset.mem_filter.mpr ⟨hm,mi⟩)).trans_lt (lt_succ _)
    · refine ⟨0,li.pos,fun m hm mi => ?_⟩
      exact (hr ⟨m,Finset.mem_filter.mpr ⟨hm,mi⟩⟩).elim
  obtain ⟨t,ti,ht⟩ := cut
  refine ⟨t,ti,fun j hj tj ji => h _ _ ?_⟩
  intro k hk
  change k.val < j ↔ k.val < i
  exact ⟨fun e => e.trans_le ji,fun e => (ht k hk e).trans_le tj⟩

theorem unique_paths {F H : Node → Iic a → ℤ} (hF : Paths a F) (hH : Paths a H)
    (e : ∀ s, F s (start a) = H s (start a)) : F = H := by
  have aux : ∀ i : Time, ∀ hi : i ≤ a, ∀ s, F s ⟨i,hi⟩ = H s ⟨i,hi⟩ := by
    intro i
    induction i using Ordinal.limitRecOn with
    | zero => exact fun _ => e
    | add_one i ih =>
      intro ia s
      rw [← succ_eq_add_one] at ia
      let k : Iio a := ⟨i,succ_le_iff.mp ia⟩
      have hz : F s (nextTime k) = H s (nextTime k) := by
        apply same_tail (hF.2 s k)
        obtain ⟨m,hm⟩ := hH.2 s k
        exact ⟨m,fun n hn => (ih (le_of_lt (succ_le_iff.mp ia)) (n :: s)).trans (hm n hn)⟩
      exact hz
    | limit i li ih =>
      intro ia s
      obtain ⟨m,mi,hm⟩ := constant_below (hF.1 s) i ia li
      obtain ⟨n,ni,hn⟩ := constant_below (hH.1 s) i ia li
      have ji := (max_lt mi ni).le
      exact (hm _ (ji.trans ia) (le_max_left m n) ji).symm.trans <|
        (ih _ (max_lt mi ni) (ji.trans ia) s).trans (hn _ (ji.trans ia) (le_max_right m n) ji)
  funext s i
  exact aux i i.2 s


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set Order Cardinal

variable {a b : Time}

def inc (h : a ≤ b) (i : Iic a) : Iic b :=
  ⟨i,mem_Iic.mpr ((mem_Iic.mp i.2).trans h)⟩

theorem restrict_paths (h : a ≤ b) {F : Node → Iic b → ℤ} (p : Paths b F) :
    Paths a (fun s i => F s (inc h i)) := by
  constructor
  · intro s
    obtain ⟨t,ht⟩ := p.1 s
    have inj : Function.Injective (inc h) :=
      fun _ _ e => Subtype.ext (congrArg (fun x : Iic b => x.val) e)
    refine ⟨t.preimage (inc h) inj.injOn,fun i j e => ht _ _ ?_⟩
    intro k hk
    by_cases ka : k.val ≤ a
    · exact e ⟨k.val,ka⟩ (Finset.mem_preimage.mpr hk)
    · exact iff_of_false (fun l => ka ((show k.val < i.val from l).le.trans i.2))
        (fun l => ka ((show k.val < j.val from l).le.trans j.2))
  · exact fun s k => p.2 s ⟨k.val, (mem_Iio.mp k.2).trans_le h⟩

theorem less_time (h : a ≤ b) {x : G} (p : Labelling b x) : Labelling a x := by
  obtain ⟨F,hF,hx⟩ := p
  exact ⟨_,restrict_paths h hF,hx⟩


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set Order Cardinal

theorem interpolate {J : Type*} [LinearOrder J] (s : Finset J) (g : J → ℤ) :
    ∃ f : J → ℤ, Steps f ∧ ∀ j ∈ s, f j = g j := by
  classical
  let bits (i : J) : s → Prop := fun k => k.val < i
  let key : s → s → Prop := fun i => bits i.val
  have hk : Function.Injective key := by
    intro i j eq
    apply le_antisymm
    · by_contra! h
      exact lt_irrefl j ((Iff.of_eq (congrFun eq j)).mp h)
    · by_contra! h
      exact lt_irrefl i ((Iff.of_eq (congrFun eq i)).mpr h)
  let v := Function.extend key (fun i => g i.val) (fun _ => 0)
  refine ⟨fun i => v (bits i),⟨s,fun i j e => ?_⟩,fun j hj => ?_⟩
  · exact congrArg v (funext fun k => propext (e k k.2))
  · exact hk.extend_apply (fun i => g i.val) (fun _ => 0) ⟨j,hj⟩

def lastTime (a : Time) : Iic a := ⟨a,mem_Iic.mpr le_rfl⟩

def digit (n : ℕ) : ℤ := ↑(n % 2)

theorem no_digit_limit (z : ℤ) : ¬ ∃ m, ∀ n ≥ m, digit n = z := by
  rintro ⟨m,h⟩
  have e := h (2*m) (by omega)
  have l := h (2*m+1) (by omega)
  unfold digit at e l
  omega

theorem children (a : W) :
    ∃ c : (Iic a.val → ℤ) → ℕ → (Iic a.val → ℤ),
      (∀ f n, Steps (c f n)) ∧
      (∀ f n, c f n (lastTime a.val) = digit n) ∧
      ∀ f (k : Iio a.val), ∃ m : ℕ, ∀ n ≥ m, c f n (now k) = f (nextTime k) := by
  classical
  let := count_shut a
  let : Nonempty (Iic a.val) := ⟨lastTime _⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Iic a.val)
  let u (n : ℕ) := insert (lastTime a.val) ((Finset.range n).image e)
  let g (f : Iic a.val → ℤ) (n : ℕ) (i : Iic a.val) :=
    if h : i.val < a.val then f (nextTime (a := a.val) ⟨i.val,h⟩) else digit n
  have all (f : Iic a.val → ℤ) (n : ℕ) := interpolate (u n) (g f n)
  choose c hs hv using all
  refine ⟨c,hs,fun f n => ?_,fun f k => ?_⟩
  · rw [hv _ _ _ (Finset.mem_insert_self _ _)]
    simp [g,lastTime]
  · obtain ⟨m,hm⟩ := he (now k)
    refine ⟨m+1,fun n hn => ?_⟩
    have h : now k ∈ u n := Finset.mem_insert_of_mem <|
      Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr hn,hm⟩
    rw [hv f n _ h]
    exact dif_pos (show (now k).val < a.val from k.2)


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set Order Cardinal

def grow {a : Time} (c : (Iic a → ℤ) → ℕ → Iic a → ℤ) : Node → Iic a → ℤ
  | [] => 0
  | n :: s => c (grow c s) n

theorem separate (a : W) : ∃ x : G, Labelling a.val x ∧
    ∀ b : Time, a.val < b → ¬ Labelling b x := by
  obtain ⟨c,hs,hend,hfollow⟩ := children a
  let F := grow c
  have p : Paths a.val F := by
    constructor
    · rintro (_|⟨n,s⟩)
      · exact step_zero
      · exact hs _ _
    · exact fun s k => hfollow (F s) k
  refine ⟨fun s => F s (start a.val),⟨F,p,fun s => rfl⟩,?_⟩
  rintro b h ⟨D,d,eq⟩
  have same : (fun s i => D s (inc h.le i)) = F :=
    unique_paths (restrict_paths h.le d) p eq
  let k : Iio b := ⟨a.val,h⟩
  apply no_digit_limit (D [] (nextTime k))
  obtain ⟨m,hm⟩ := d.2 [] k
  refine ⟨m,fun n hn => ?_⟩
  have e : D [n] (now k) = F [n] (lastTime a.val) :=
    congrFun (congrFun same [n]) (lastTime a.val)
  exact (hend (F []) n).symm.trans (e.symm.trans (hm n hn))


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set

abbrev Tape (a : Time) := ↥(tracks (Iic a))
abbrev Row := ↥(tracks ℕ)
abbrev Book (a : Time) := (Node → Tape a) × (Node × Iio a → Row)

variable {a : Time}

def Link (x : Book a) (s : Node) (k : Iio a) : Prop :=
  (∀ n, (x.2 (s,k)).val n = (x.1 (n :: s)).val (now k)) ∧
  ∃ m, ∀ n ≥ m, (x.2 (s,k)).val n = (x.1 s).val (nextTime k)

def archive (b : Time) : AddSubgroup (Book b) where
  carrier := {x | ∀ s k, Link x s k}
  zero_mem' := fun _ _ => ⟨fun _ => rfl,0,fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy s k
    obtain ⟨ex,m,hm⟩ := hx s k
    obtain ⟨ey,n,hn⟩ := hy s k
    exact ⟨fun i => congrArg₂ (· + ·) (ex i) (ey i),max m n,fun i hi =>
      congrArg₂ (· + ·) (hm i ((le_max_left _ _).trans hi)) (hn i ((le_max_right _ _).trans hi))⟩
  neg_mem' := by
    intro x hx s k
    obtain ⟨ex,m,hm⟩ := hx s k
    exact ⟨fun i => congrArg Neg.neg (ex i),m,fun i hi => congrArg Neg.neg (hm i hi)⟩

theorem tracks_ok (x : archive a) : Paths a (fun s => (x.val.1 s).val) := by
  refine ⟨fun s => (x.val.1 s).2,fun s k => ?_⟩
  obtain ⟨e,m,hm⟩ := x.2 s k
  exact ⟨m,fun n hn => (e n).symm.trans (hm n hn)⟩

def reveal (b : Time) : (archive b) →+ G where
  toFun x s := (x.val.1 s).val (start b)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem one_book : Function.Injective (reveal a) := by
  intro x y eq
  have ht := unique_paths (tracks_ok x) (tracks_ok y) (fun s => congrFun eq s)
  apply Subtype.ext
  apply Prod.ext
  · funext s
    exact Subtype.ext (congrFun ht s)
  · funext ⟨s,k⟩
    apply Subtype.ext
    funext n
    exact ((x.2 s k).1 n).trans
      ((congrFun (congrFun ht (n :: s)) (now k)).trans ((y.2 s k).1 n).symm)

theorem range_iff (x : G) : x ∈ (reveal a).range ↔ Labelling a x := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,tracks_ok p,fun _ => rfl⟩
  · rintro ⟨F,f,h⟩
    let r : Node × Iio a → Row := fun c =>
      ⟨fun n => F (n :: c.1) (now c.2),by
        obtain ⟨m,hm⟩ := f.2 c.1 c.2
        exact tail_steps hm⟩
    let z : Book a := (fun s => ⟨F s,f.1 s⟩,r)
    have good : z ∈ archive a := fun s k => ⟨fun _ => rfl,f.2 s k⟩
    exact ⟨⟨z,good⟩,funext h⟩


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set

variable {a : Time} [TopologicalSpace (Tape a)] [DiscreteTopology (Tape a)]
  [TopologicalSpace Row] [DiscreteTopology Row]

theorem closed_link (s : Node) (k : Iio a) :
    IsClosed {x : Book a | Link x s k} := by
  have left (t : Node) : Continuous (fun x : Book a => x.1 t) :=
    (continuous_apply t).comp continuous_fst
  have right : Continuous (fun x : Book a => x.2 (s,k)) :=
    (continuous_apply (s,k)).comp continuous_snd
  let E : Set (Row × Tape a) := {p | ∃ m, ∀ n ≥ m, p.1.val n = p.2.val (nextTime k)}
  have e : IsClosed {x : Book a |
      ∃ m, ∀ n ≥ m, (x.2 (s,k)).val n = (x.1 s).val (nextTime k)} :=
    (isClosed_discrete E).preimage (right.prodMk (left s))
  apply IsClosed.inter _ e
  change IsClosed {x : Book a | ∀ n, (x.2 (s,k)).val n = (x.1 (n :: s)).val (now k)}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun n => ?_
  let A : Set (Row × Tape a) := {p | p.1.val n = p.2.val (now k)}
  exact (isClosed_discrete A).preimage (right.prodMk (left (n :: s)))

theorem closed_book : IsClosed (archive a : Set (Book a)) := by
  change IsClosed {x : Book a | ∀ s k, Link x s k}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun s => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter (closed_link s)

omit [DiscreteTopology Row] in
theorem continuous_reveal : Continuous (reveal a) := by
  apply continuous_pi
  intro s
  have h : Continuous (fun x : Book a => x.1 s) :=
    (continuous_apply s).comp continuous_fst
  have v : Continuous (fun t : Tape a => t.val (start a)) := continuous_of_discreteTopology
  exact v.comp (h.comp continuous_subtype_val)


end OMA.S_mo_429597

namespace OMA.S_mo_429597

open Set

theorem via_polish {P : Type 1} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] [PolishSpace P] (j : P →+ G)
    (c : Continuous j) (e : Function.Injective j) : Polishable j.range := by
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have m := c.measurableEmbedding e
  exact ⟨m.measurableSet_range,P,inferInstance,inferInstance,inferInstance,inferInstance,
    j,c,e,rfl,fun _ hu => m.measurableSet_image' hu.measurableSet⟩

theorem presentation (a : W) : Polishable (reveal a.val).range := by
  let := count_shut a
  let := count_open a
  let : Countable (Tape a.val) := count_tracks
  let : Countable Row := count_tracks
  let _ : TopologicalSpace (Tape a.val) := ⊥
  let _ : DiscreteTopology (Tape a.val) := ⟨rfl⟩
  let _ : TopologicalSpace Row := ⊥
  let _ : DiscreteTopology Row := ⟨rfl⟩
  have : PolishSpace Row := inferInstance
  have : PolishSpace (Tape a.val) := inferInstance
  have : Countable (Node × Iio a.val) := inferInstance
  have : PolishSpace (Node → Tape a.val) := inferInstance
  have : PolishSpace (Node × Iio a.val → Row) := inferInstance
  have : PolishSpace (Book a.val) := inferInstance
  have : PolishSpace (archive a.val) := (closed_book (a := a.val)).polishSpace
  exact via_polish _ continuous_reveal one_book

theorem strict_decrease : StrictAnti (fun a : W => (reveal a.val).range) := by
  intro a b h
  constructor
  · intro x hx
    exact (range_iff x).mpr (less_time (show a.val ≤ b.val from h.le) ((range_iff x).mp hx))
  · obtain ⟨x,hx,bad⟩ := separate a
    exact fun H => bad b.val h ((range_iff x).mp <| H ((range_iff x).mpr hx))


end OMA.S_mo_429597

open OMA.S_mo_429597

theorem OMA.solution : type_of% @OMA.S_mo_429597.main := by
  exact ⟨inferInstance,inferInstance,big_group,fun a => (reveal a.val).range,
    fun _ x => range_iff x,strict_decrease,strict_decrease.injective,presentation⟩
