import OMAStatements.S_mo_483518
import Mathlib.Tactic.Tauto

namespace OMA.S_mo_483518

def Opp (y z w : U) := (z ∈ y ∧ w ∉ y) ∨ (z ∉ y ∧ w ∈ y)

def Four (D : Set U) :=
  ∀ x ∈ D, ∃ y ∈ D, ∀ z ∈ D, ∃ w ∈ D,
    z ∉ x ∨ (y ∈ x ∧ y ∉ z) ∨ (y ∉ x ∧ w ∈ x ∧ z ∈ w ∧ Opp y z w)

theorem rewrite_sentence (D : Set U) (a : Var → U) : eval D sentence a ↔ Four D := by
  simp [eval,sentence,Four,Opp]

theorem change_color {y z w : U} (h : Opp y z w) : z ∈ y ↔ w ∉ y := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact iff_of_true h1 h2
  · exact iff_of_false h1 (not_not.mpr h2)

end OMA.S_mo_483518

namespace OMA.S_mo_483518

open Function

variable {A : Type*}

def Reach (f : A → A) (u v : A) := ∃ i j : ℕ, f^[i] u = f^[j] v

def components (f : A → A) : Setoid A where
  r := Reach f
  iseqv := by
    constructor
    · exact fun _ => ⟨0,0,rfl⟩
    · rintro u v ⟨i,j,h⟩
      exact ⟨j,i,h.symm⟩
    · rintro u v w ⟨i,j,h⟩ ⟨m,n,k⟩
      refine ⟨m+i,j+n,?_⟩
      rw [iterate_add_apply,iterate_add_apply,h,← k,
          ← iterate_add_apply,← iterate_add_apply,Nat.add_comm m j]

def Free (f : A → A) := ∀ x n, f^[n+1] x ≠ x

theorem forward_inj {f : A → A} (hf : Free f) (x : A) :
    Function.Injective (fun n : ℕ => f^[n] x) := by
  have strict (m n : ℕ) (h : m < n) : f^[m] x ≠ f^[n] x := by
    intro he
    apply hf (f^[m] x) (n-m-1)
    rw [← iterate_add_apply,show n-m-1+1+m = n by omega]
    exact he.symm
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (strict _ _ h' h)
  · exact h'
  · exact False.elim (strict _ _ h' h.symm)

theorem offsets {f : A → A} (hf : Free f) {x y : A} {a b c d : ℕ}
    (h : f^[a] x = f^[b] y) (k : f^[c] x = f^[d] y) : c+b = a+d := by
  apply forward_inj hf y
  change f^[c+b] y = f^[a+d] y
  rw [iterate_add_apply,iterate_add_apply,← h,← k,
      ← iterate_add_apply,← iterate_add_apply,Nat.add_comm c a]

/-- For each component choose an origin. The two forward paths need only
intersect, and the difference of their lengths has well-defined parity. -/
theorem colorable (f : A → A) (hf : Free f) :
    ∃ C : A → Prop, ∀ x, C x ↔ ¬C (f x) := by
  classical
  let R := components f
  let root (x : A) := (Quotient.mk R x).out
  have root_reach (x : A) : Reach f x (root x) :=
    @Quotient.exact _ R x (root x) (Quotient.out_eq (Quotient.mk R x)).symm
  have root_same (x : A) : root x = root (f x) :=
    congrArg Quotient.out (@Quotient.sound _ R x (f x) (show Reach f x (f x) from ⟨1,0,rfl⟩))
  choose a b h using root_reach
  refine ⟨fun x => a x % 2 = b x % 2,?_⟩
  intro x
  have hh : f^[a (f x)+1] x = f^[b (f x)] (root x) := by
    rw [iterate_succ_apply,h,root_same x]
  have eq := offsets hf (h x) hh
  omega

abbrev Points (x : U) := {z : U // z ∈ x}

theorem no_cycle (x : U) (f : Points x → Points x) (hf : ∀ v, v.val ∈ (f v).val) :
    Free f := by
  intro v n h
  let path (i : ℕ) := (f^[i] v).val
  obtain ⟨_,⟨i,rfl⟩,hm⟩ := ZFSet.mem_wf.has_min (Set.range path) ⟨path 0,0,rfl⟩
  have up (j : ℕ) : path j ∈ path (j+1) := by
    unfold path
    rw [iterate_succ_apply']
    exact hf _
  cases i with
  | zero =>
    have he : path (n+1) = path 0 := congrArg Subtype.val h
    exact hm (path n) ⟨n,rfl⟩ (he ▸ up n)
  | succ i => exact hm (path i) ⟨i,rfl⟩ (up i)

end OMA.S_mo_483518

namespace OMA.S_mo_483518

theorem zfc_true (a : Var → U) : eval Set.univ sentence a := by
  classical
  rw [rewrite_sentence]
  intro x _
  by_cases hm : ∃ y : U, y ∈ x ∧ ∀ z : U, z ∈ x → y ∉ z
  · obtain ⟨y,hy,h⟩ := hm
    refine ⟨y,Set.mem_univ _,?_⟩
    intro z _
    refine ⟨x,Set.mem_univ _,?_⟩
    by_cases hz : z ∈ x
    · exact Or.inr (Or.inl ⟨hy,h z hz⟩)
    · exact Or.inl hz
  have next (v : Points x) : ∃ w : Points x, v.val ∈ w.val := by
    by_contra he
    exact hm ⟨v.val,v.property,fun z hz h => he ⟨⟨z,hz⟩,h⟩⟩
  choose f hf using next
  obtain ⟨C,hc⟩ := colorable f (no_cycle x f hf)
  let Y : U := insert x (ZFSet.sep (fun z => ∃ hz : z ∈ x, C ⟨z,hz⟩) x)
  have hY : Y ∉ x := ZFSet.mem_asymm (ZFSet.mem_insert _ _)
  have marks (v : Points x) : v.val ∈ Y ↔ C v := by
    rw [show Y = insert x (ZFSet.sep (fun z => ∃ hz : z ∈ x, C ⟨z,hz⟩) x) from rfl,
      ZFSet.mem_insert_iff,ZFSet.mem_sep]
    constructor
    · rintro (h|⟨_,_,hv⟩)
      · exact False.elim (ZFSet.mem_irrefl x (by have t := v.property; rw [h] at t; exact t))
      · exact hv
    · exact fun h => Or.inr ⟨v.property,v.property,h⟩
  refine ⟨Y,Set.mem_univ _,?_⟩
  intro z _
  by_cases hz : z ∈ x
  · let v : Points x := ⟨z,hz⟩
    refine ⟨(f v).val,Set.mem_univ _,Or.inr (Or.inr ⟨hY,(f v).property,hf v,?_⟩)⟩
    change Opp Y v.val (f v).val
    rw [Opp,marks,marks]
    by_cases h : C (f v)
    · exact Or.inr ⟨fun hn => (hc v).mp hn h,h⟩
    · exact Or.inl ⟨(hc v).mpr h,h⟩
  · exact ⟨x,Set.mem_univ _,Or.inl hz⟩

end OMA.S_mo_483518

namespace OMA.S_mo_483518

theorem num_inj : Function.Injective num := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m =>
      have hm : num m ∈ num 0 := h.symm ▸ (show num m ∈ num (m+1) by simp [num])
      exact False.elim (ZFSet.notMem_empty _ hm)
  | succ n ih =>
    intro m h
    cases m with
    | zero =>
      have hn : num n ∈ num 0 := h ▸ (show num n ∈ num (n+1) by simp [num])
      exact False.elim (ZFSet.notMem_empty _ hn)
    | succ m =>
      rw [num,num,ZFSet.singleton_inj] at h
      exact congrArg Nat.succ (ih h)

theorem stream_mem (s : Ray) (n : ℕ) : num n ∈ stream s ↔ s n = true := by
  rw [stream,ZFSet.mem_range]
  constructor
  · rintro ⟨i,hi⟩
    exact num_inj hi ▸ i.property
  · intro hn
    exact ⟨⟨n,hn⟩,rfl⟩

theorem stream_inj : Function.Injective stream := by
  intro s t h
  funext i
  rw [Bool.eq_iff_iff,← stream_mem,← stream_mem,h]

theorem label_inj : Function.Injective label := by
  intro u v h
  cases u <;> cases v <;> rw [label,label,ZFSet.pair_inj] at h <;>
    obtain ⟨e,d⟩ := h <;> replace e := num_inj e <;> replace d := stream_inj d
  · congr 1
    omega
  · omega
  · omega
  · congr 1
    omega

theorem label_mem (u : Vertex) : label u ∈ labels :=
  ZFSet.mem_range_self _

theorem labels_mem (u : Vertex) : labels ∈ tag u :=
  ZFSet.mem_pair.mpr (Or.inl rfl)

theorem tag_inj : Function.Injective tag := by
  intro u v h
  have hm : label u ∈ tag v := by
    rw [← h]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  rcases ZFSet.mem_pair.mp hm with e|e
  · exact False.elim (ZFSet.mem_irrefl labels (e ▸ label_mem u))
  · exact label_inj e

theorem tags_apart (u v : Vertex) : tag u ∉ tag v := by
  intro h
  rcases ZFSet.mem_pair.mp h with e|e
  · exact ZFSet.mem_irrefl labels (e ▸ labels_mem u)
  · exact ZFSet.mem_asymm (labels_mem u) (e.symm ▸ label_mem v)

theorem node_mem (u : Vertex) (z : U) :
    z ∈ node u ↔ z = tag u ∨ ∃ a, step a = u ∧ node a = z := by
  rw [node,ZFSet.mem_insert_iff,ZFSet.mem_range]
  apply or_congr_right
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
    fun ⟨a,h,ha⟩ => ⟨⟨a,h⟩,ha⟩⟩

theorem tagged (u : Vertex) : tag u ∈ node u :=
  (node_mem _ _).mpr (Or.inl rfl)

theorem separate (u v : Vertex) : node u ≠ tag v :=
  fun e => tags_apart u v (e ▸ tagged u)

theorem node_inj : Function.Injective node := by
  intro u v h
  have hm : tag u ∈ node v := by rw [← h]; exact tagged u
  rcases (node_mem v _).mp hm with e|⟨a,_,e⟩
  · exact tag_inj e
  · exact False.elim (separate a u e)

theorem exact_step (u v : Vertex) : node u ∈ node v ↔ step u = v := by
  rw [node_mem,or_iff_right (separate u v)]
  constructor
  · rintro ⟨a,ha,h⟩
    exact node_inj h ▸ ha
  · exact fun h => ⟨u,h,rfl⟩

theorem vertex_mem (u : Vertex) : node u ∈ graph := ZFSet.mem_range_self _

theorem edge (u : Vertex) : node u ∈ node (step u) :=
  (exact_step _ _).mpr rfl

theorem unique_next (z : U) (h : z ∈ graph) : ∃! w : U, w ∈ graph ∧ z ∈ w := by
  obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp h
  refine ⟨node (step u),⟨vertex_mem _,edge u⟩,?_⟩
  rintro w ⟨hw,hz⟩
  obtain ⟨v,rfl⟩ := ZFSet.mem_range.mp hw
  exact (congrArg node ((exact_step u v).mp hz)).symm

end OMA.S_mo_483518

namespace OMA.S_mo_483518

def Alternates (c : Vertex → Prop) := ∀ v, c v ↔ ¬ c (step v)

theorem forced_colors (D : Set U) (ht : Trans D) (hg : graph ∈ D) (h : Four D) :
    ∃ y ∈ D, Alternates (fun v => node v ∈ y) := by
  obtain ⟨y,hy,k⟩ := h graph hg
  have hy' : y ∉ graph := by
    intro hm
    obtain ⟨z,⟨hz,h'⟩,_⟩ := unique_next y hm
    obtain ⟨_,_,hw⟩ := k z (ht _ hg _ hz)
    rcases hw.resolve_left (not_not.mpr hz) with ⟨_,hn⟩|⟨hn,_⟩
    · exact hn h'
    · exact hn hm
  refine ⟨y,hy,?_⟩
  intro v
  have hv := vertex_mem v
  obtain ⟨w,_,hw⟩ := k _ (ht _ hg _ hv)
  rcases hw.resolve_left (not_not.mpr hv) with ⟨hm,_⟩|⟨_,hm,hv',hc⟩
  · exact False.elim (hy' hm)
  · obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp hm
    rw [(exact_step v u).mp hv']
    exact change_color hc

theorem read_bit (c : Vertex → Prop) (h : Alternates c) (i : ℕ) (s : Ray) :
    c (.main i s) ↔
      if s 0 then ¬c (.main (i+1) (tail s)) else c (.main (i+1) (tail s)) := by
  rw [h (.main i s),step]
  cases hs : s 0
  · simp only [Bool.false_eq_true,if_false]
    rw [h (.extra i (tail s)),step,not_not]
  · rfl

theorem tail_flip (s : Ray) (n : ℕ) :
    tail (flip (n+1) s) = flip n (tail s) := by
  funext i
  simp [tail,flip]

theorem parity_read (c : Vertex → Prop) (h : Alternates c) (s : Ray) (i n : ℕ) :
    c (.main i (flip n s)) ↔ ¬ c (.main i s) := by
  induction n generalizing s i with
  | zero =>
    rw [read_bit c h i (flip 0 s),read_bit c h i s]
    have ht : tail (flip 0 s) = tail s := by
      funext k
      simp [tail,flip]
    rw [ht]
    cases hs : s 0 <;> simp [hs,flip]
  | succ n ih =>
    rw [read_bit c h i (flip (n+1) s),read_bit c h i s,tail_flip,ih]
    have head : flip (n+1) s 0 = s 0 := if_neg (Nat.zero_ne_add_one n)
    rw [head]
    split <;> tauto

theorem negative (D : Set U) (ht : Trans D) (hg : graph ∈ D)
    (a : Var → U) (h : eval D sentence a) : ∃ y ∈ D, Parity (trace start y) := by
  obtain ⟨y,hy,hc⟩ := forced_colors D ht hg ((rewrite_sentence D a).mp h)
  exact ⟨y,hy,fun s n => parity_read _ hc s 0 n⟩

end OMA.S_mo_483518

namespace OMA.S_mo_483518

open Filter Topology

theorem flip_twice (n : ℕ) (s : Ray) : flip n (flip n s) = s := by
  funext i
  by_cases hi : i = n <;> simp [flip,hi]

theorem flip_continuous (n : ℕ) : Continuous (flip n) := by
  apply continuous_pi
  intro i
  by_cases h : i = n
  · simp only [flip,h,if_true]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply _)
  · simp only [flip,if_neg h]
    exact continuous_apply _

theorem flip_limit (s : Ray) : Tendsto (fun n => flip n s) atTop (𝓝 s) := by
  rw [tendsto_pi_nhds]
  intro i
  apply Filter.EventuallyEq.tendsto
  exact (eventually_gt_atTop i).mono fun n hn => if_neg (Nat.ne_of_lt hn)

/-- A nonempty open set meets a sufficiently late flip of itself.
The two comeager approximations would agree on part of this intersection. -/
theorem parity_bad (S : Set Ray) (hp : Parity S) : ¬ BaireMeasurableSet S := by
  intro hb
  obtain ⟨O,ho,he⟩ := hb.residualEq_isOpen
  have h (n : ℕ) : Dense {s | (s ∈ S ↔ s ∈ O) ∧ (flip n s ∈ S ↔ flip n s ∈ O)} := by
    have hm := IsOpenMap.of_inverse (flip_continuous n) (flip_twice n) (flip_twice n)
    have ht := tendsto_residual_of_isOpenMap (flip_continuous n) hm
    have he' : ∀ᶠ s in residual Ray, s ∈ S ↔ s ∈ O :=
      he.mono fun _ eq => Iff.of_eq eq
    exact dense_of_mem_residual (he'.and (ht.eventually he'))
  rcases O.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · obtain ⟨s,hs,hf⟩ := (h 0).nonempty
    rw [hp] at hf
    simp [h0] at hs hf
    exact hs hf
  · obtain ⟨n,hn⟩ := ((flip_limit x).eventually (ho.mem_nhds hx)).exists
    obtain ⟨s,⟨hs,hf⟩,ha,hb'⟩ :=
      (h n).inter_open_nonempty (O ∩ flip n ⁻¹' O) (ho.inter (ho.preimage (flip_continuous n)))
        ⟨x,hx,hn⟩
    exact (hp s n).mp (hb'.mpr hf) (ha.mpr hs)

end OMA.S_mo_483518

open OMA.S_mo_483518

theorem OMA.solution : type_of% @OMA.S_mo_483518.main := by
  refine ⟨rfl,zfc_true,node_inj,exact_step,fun _ => vertex_mem _,unique_next,parity_bad,?_⟩
  intro D ht hg
  refine ⟨negative D ht hg,?_⟩
  intro hbp a h
  obtain ⟨y,hy,hp⟩ := negative D ht hg a h
  exact parity_bad _ hp (hbp y hy)
