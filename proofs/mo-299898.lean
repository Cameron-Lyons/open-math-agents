import OMAStatements.S_mo_299898

namespace OMA.S_mo_299898

namespace Selection

variable {U : Type}

def Listed (s : Set U) := ∃ l : List U, ∀ x, x ∈ s ↔ x ∈ l

def Narrow (t s : Set U) := (∀ x ∈ t, x ∈ s) ∧ ∃ b ∈ s, b ∉ t

lemma shorter (test : U → Bool) (l : List U) {b : U} (hb : b ∈ l)
    (h : test b = false) : (l.filter test).length < l.length := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hb)
  | cons a l ih =>
    cases f : test a with
    | false =>
      rw [List.filter_cons_of_neg (by rw [f]; decide), List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    | true =>
      rw [List.filter_cons_of_pos f, List.length_cons, List.length_cons]
      apply Nat.succ_lt_succ
      apply ih
      rcases List.mem_cons.mp hb with e|m
      · rw [e,f] at h
        contradiction
      · exact m

lemma trim (em : ∀ p : Prop, Decidable p) (l : List U) {s t : Set U}
    (e : ∀ x, x ∈ s ↔ x ∈ l) (h : Narrow t s) :
    ∃ l' : List U, l'.length < l.length ∧ ∀ x, x ∈ t ↔ x ∈ l' := by
  let _ : ∀ p : Prop, Decidable p := em
  let test := fun x => decide (x ∈ t)
  obtain ⟨sub,b,hb,hn⟩ := h
  refine ⟨l.filter test,shorter test l ((e b).mp hb) (decide_eq_false hn),?_⟩
  intro x
  exact ⟨fun hx => List.mem_filter.mpr ⟨(e x).mp (sub x hx), decide_eq_true hx⟩,
    fun hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩

variable (P : Pure)

lemma peak (l : List P.U) :
    l = [] ∨ ∃ z ∈ l, ∀ y ∈ l, P.rank y ≤ P.rank z := by
  induction l with
  | nil => exact .inl rfl
  | cons x l ih =>
    right
    rcases ih with rfl|⟨z,hz,k⟩
    · refine ⟨x,List.mem_cons.mpr (.inl rfl),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact le_refl _
      · exact False.elim (List.not_mem_nil h)
    · rcases le_total (P.rank x) (P.rank z) with u|u
      · refine ⟨z,List.mem_cons.mpr (.inr hz),?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact u
        · exact k y h
      · refine ⟨x,List.mem_cons.mpr (.inl rfl),?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact le_refl _
        · exact le_trans (k y h) u

abbrev Small := {s : Set P.U // s.Nonempty ∧ Listed s}

lemma maximum (s : Small P) :
    ∃ z ∈ s.val, ∀ y ∈ s.val, P.rank y ≤ P.rank z := by
  obtain ⟨l,e⟩ := s.property.2
  rcases peak P l with rfl|⟨z,hz,k⟩
  · obtain ⟨a,ha⟩ := s.property.1
    exact False.elim (List.not_mem_nil ((e a).mp ha))
  · exact ⟨z,(e z).mpr hz,fun y hy => k y ((e y).mp hy)⟩

def Earlier (t s : Small P) :=
  (∀ z ∈ t.val, ∃ x ∈ s.val, P.mem z x) ∨ Narrow t.val s.val

/-- The lexicographic measure can be used in the proof of accessibility
without choosing lists or maxima simultaneously. -/
theorem terminates (em : ∀ p : Prop, Decidable p) : WellFounded (Earlier P) := by
  have key : ∀ r : P.R, ∀ k : ℕ, ∀ s : Small P, (∀ y ∈ s.val, P.rank y ≤ r) →
      ∀ l : List P.U, l.length = k → (∀ y, y ∈ s.val ↔ y ∈ l) → Acc (Earlier P) s := by
    intro r
    induction r using P.wf.induction with
    | h r lower =>
      intro k
      induction k using Nat.strongRecOn with
      | ind k shorterIH =>
        intro s bound l len e
        apply Acc.intro
        intro t h
        rcases h with h|h
        · obtain ⟨z,hz,b⟩ := maximum P t
          obtain ⟨x,hx,m⟩ := h z hz
          obtain ⟨j,ej⟩ := t.property.2
          exact lower _ (lt_of_lt_of_le (P.drop _ _ m) (bound _ hx)) _ t b j rfl ej
        · obtain ⟨j,kj,ej⟩ := trim em l e h
          rw [len] at kj
          exact shorterIH _ kj t (fun y hy => bound _ (h.1 y hy)) j rfl ej
  apply WellFounded.intro
  intro s
  obtain ⟨z,_,b⟩ := maximum P s
  obtain ⟨l,e⟩ := s.property.2
  exact key (P.rank z) l.length s b l rfl e


end Selection

end OMA.S_mo_299898

namespace OMA.S_mo_299898

namespace Selection

variable (P : Pure)

def Splitters (s : Small P) : Set P.U :=
  {z | (∃ x ∈ s.val, P.mem z x) ∧ (∃ y ∈ s.val, ¬ P.mem z y)}

lemma uniqueWhen (em : ∀ p : Prop, Decidable p) {s : Small P}
    (h : ¬ (Splitters P s).Nonempty) : ∃! x, x ∈ s.val := by
  obtain ⟨a,ha⟩ := s.property.1
  refine ⟨a,ha,?_⟩
  intro b hb
  apply P.ext
  intro z
  constructor
  · intro hz
    exact @Decidable.byContradiction _ (em _) (fun k => h ⟨z,⟨b,hb,hz⟩,⟨a,ha,k⟩⟩)
  · intro hz
    exact @Decidable.byContradiction _ (em _) (fun k => h ⟨z,⟨a,ha,hz⟩,⟨b,hb,k⟩⟩)

def Multi := (s : Set P.U) → s.Nonempty → {t : Small P // ∀ x ∈ t.val, x ∈ s}

def UniqueRead := (s : Set P.U) → (∃! x, x ∈ s) → s

/-- The first recursive call looks at objects of strictly lower ranks.
The second reduces the original set. Both return a member. -/
def step (em : ∀ p : Prop, Decidable p) (read : UniqueRead P) (m : Multi P)
    (s : Small P) (prev : (t : Small P) → Earlier P t s → t.val) : s.val := by
  let _ : ∀ p : Prop, Decidable p := em
  if h : (Splitters P s).Nonempty then
    let t := m (Splitters P s) h
    let z := prev t.val (.inl (fun w hw => (t.property w hw).1))
    have hz := t.property z.val z.property
    let u := {x ∈ s.val | P.mem z.val x}
    have l : u.Nonempty := by
      obtain ⟨x,hx,hz'⟩ := hz.1
      exact ⟨x, hx, hz'⟩
    have hs : Narrow u s.val := by
      obtain ⟨x,hx,hz'⟩ := hz.2
      exact ⟨fun _ a => a.1, x, hx, fun a => hz' a.2⟩
    have fin : Listed u := by
      obtain ⟨j,ej⟩ := s.property.2
      obtain ⟨k,_,ek⟩ := trim em j ej hs
      exact ⟨k,ek⟩
    let a := prev ⟨u,l,fin⟩ (.inr hs)
    exact ⟨a.val, a.property.1⟩
  else
    exact read s.val (uniqueWhen P em h)

theorem refineMultiple (em : ∀ p : Prop, Decidable p) (read : UniqueRead P) (m : Multi P) :
    Select P := by
  let sel := (terminates P em).fix (C := fun t => t.val) (step P em read m)
  exact ⟨fun s h => ⟨_,(m s h).property _ (sel (m s h).val).property⟩⟩


end Selection

end OMA.S_mo_299898

namespace OMA.S_mo_299898

noncomputable section

namespace Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : E →L[ℝ] ℝ) (e : E) (he : L e = 1)

def height (v : Ball L) := 1 - ‖v.val‖
def lift (v : Ball L) := v.val + height L v • e
def mass (v : Ball L) := ‖lift L e v‖ + height L v

def proj (w : Cap L) := w.val - L w.val • e
def size (w : Cap L) := ‖proj L e w‖ + L w.val

lemma height_nn (v : Ball L) : 0 ≤ height L v := sub_nonneg.mpr v.property.2

lemma mass_pos (v : Ball L) : 0 < mass L e v := by
  rcases (height_nn L v).eq_or_lt with h|h
  · have hv : ‖v.val‖ = 1 := (sub_eq_zero.mp h.symm).symm
    simp [mass,lift,← h,hv]
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) h

lemma size_pos (w : Cap L) : 0 < size L e w := by
  rcases w.property.1.eq_or_lt with h|h
  · have hw := w.property.2
    rw [← h,add_zero] at hw
    simp [size,proj,← h,hw]
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) h

include he in
lemma liftSum (v : Ball L) : L (lift L e v) = height L v := by
  rw [lift, map_add, v.property.1, L.map_smul, he, smul_eq_mul, mul_one, zero_add]

include he in
lemma projSum (w : Cap L) : L (proj L e w) = 0 := by
  rw [proj, map_sub, L.map_smul, he, smul_eq_mul, mul_one, sub_self]

def toCap (he : L e = 1) (v : Ball L) : Cap L := by
  refine ⟨(mass L e v)⁻¹ • lift L e v,?_⟩
  have h := mass_pos L e v
  rw [L.map_smul, smul_eq_mul, liftSum L e he, norm_smul_of_nonneg (inv_nonneg.mpr h.le)]
  exact ⟨mul_nonneg (inv_nonneg.mpr h.le) (height_nn L v), by
    rw [← mul_add]; exact inv_mul_cancel₀ h.ne'⟩

def toBall (he : L e = 1) (w : Cap L) : Ball L := by
  refine ⟨(size L e w)⁻¹ • proj L e w,?_⟩
  have h := size_pos L e w
  rw [L.map_smul, smul_eq_mul, projSum L e he, mul_zero, norm_smul_of_nonneg (inv_nonneg.mpr h.le)]
  refine ⟨rfl,?_⟩
  calc
    _ ≤ (size L e w)⁻¹ * size L e w :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w.property.1) (inv_nonneg.mpr h.le)
    _ = 1 := inv_mul_cancel₀ h.ne'

lemma capSum (he : L e = 1) (v : Ball L) :
    L (toCap L e he v).val = (mass L e v)⁻¹ * height L v := by
  change L ((mass L e v)⁻¹ • _) = _
  rw [L.map_smul,smul_eq_mul,liftSum L e he]

lemma ballHeight (he : L e = 1) (w : Cap L) :
    height L (toBall L e he w) = (size L e w)⁻¹ * L w.val := by
  have hp := size_pos L e w
  change 1 - ‖(size L e w)⁻¹ • proj L e w‖ = _
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le)]
  apply sub_eq_iff_eq_add'.mpr
  rw [← mul_add]
  exact (inv_mul_cancel₀ hp.ne').symm

lemma capProj (he : L e = 1) (v : Ball L) :
    proj L e (toCap L e he v) = (mass L e v)⁻¹ • v.val := by
  rw [proj,capSum]
  change (mass L e v)⁻¹ • lift L e v - _ = _
  rw [lift, smul_add, mul_smul, add_sub_cancel_right]

lemma ballLift (he : L e = 1) (w : Cap L) :
    lift L e (toBall L e he w) = (size L e w)⁻¹ • w.val := by
  rw [lift, ballHeight]
  change (size L e w)⁻¹ • proj L e w + _ = _
  rw [proj,smul_sub,mul_smul,sub_add_cancel]

lemma left (he : L e = 1) (v : Ball L) : toBall L e he (toCap L e he v) = v := by
  have h := mass_pos L e v
  have u : size L e (toCap L e he v) = (mass L e v)⁻¹ := by
    rw [size,capProj,capSum,norm_smul_of_nonneg (inv_nonneg.mpr h.le),← mul_add,
      height, add_sub_cancel, mul_one]
  apply Subtype.ext
  change (size L e (toCap L e he v))⁻¹ • proj L e (toCap L e he v) = v.val
  rw [u,capProj,inv_inv,smul_inv_smul₀ h.ne']

lemma right (he : L e = 1) (w : Cap L) : toCap L e he (toBall L e he w) = w := by
  have h := size_pos L e w
  have u : mass L e (toBall L e he w) = (size L e w)⁻¹ := by
    rw [mass,ballLift,ballHeight,norm_smul_of_nonneg (inv_nonneg.mpr h.le),← mul_add,
      w.property.2,mul_one]
  apply Subtype.ext
  change (mass L e (toBall L e he w))⁻¹ • lift L e (toBall L e he w) = w.val
  rw [u,ballLift,inv_inv,smul_inv_smul₀ h.ne']

end Radial

end

end OMA.S_mo_299898

namespace OMA.S_mo_299898

noncomputable section

namespace Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (L : E →L[ℝ] ℝ) (e : E) (he : L e = 1)

lemma contCap (h : L e = 1) : Continuous (toCap L e h) := by
  have hv : Continuous (fun v : Ball L => v.val) := continuous_subtype_val
  have ht : Continuous (height L) := continuous_const.sub hv.norm
  have hu : Continuous (lift L e) := hv.add (ht.smul continuous_const)
  have hm : Continuous (mass L e) := hu.norm.add ht
  exact ((hm.inv₀ (fun v => (mass_pos L e v).ne')).smul hu).subtype_mk _

lemma contBall (h : L e = 1) : Continuous (toBall L e h) := by
  have hw : Continuous (fun w : Cap L => w.val) := continuous_subtype_val
  have ht : Continuous (fun w : Cap L => L w.val) := L.continuous.comp hw
  have hu : Continuous (proj L e) := hw.sub (ht.smul continuous_const)
  have hm : Continuous (size L e) := hu.norm.add ht
  exact ((hm.inv₀ (fun w => (size_pos L e w).ne')).smul hu).subtype_mk _

def boundaryMap (h : L e = 1) : Extension L where
  homeo :=
    { toFun := toCap L e h
      invFun := toBall L e h
      left_inv := left L e h
      right_inv := right L e h
      continuous_toFun := contCap L e h
      continuous_invFun := contBall L e h }
  fixes := by
    intro v hv
    change (mass L e v)⁻¹ • lift L e v = v.val
    simp [mass, lift, height, hv]

def origin : Ball L := ⟨0, map_zero _, by simp⟩

/-- A homeomorphism which agrees with the sphere identification
cannot send the centre to any point of the specified sphere. -/
lemma positive (H : Extension L) : 0 < L (H.homeo (origin L)).val := by
  let w := H.homeo (origin L)
  rcases w.property.1.eq_or_lt with h|h
  · have hw := w.property.2
    rw [← h, add_zero] at hw
    let v : Ball L := ⟨w.val, h.symm, hw.le⟩
    have k : H.homeo v = H.homeo (origin L) := Subtype.ext (H.fixes v hw)
    have ev : v = origin L := H.homeo.injective k
    have : ‖v.val‖ = 1 := hw
    simp [ev,origin] at this
  · exact h

def atPoint {A : Type} (a : A) : Fill A := by
  classical
  let e := lp.single (E := fun _ : A => ℝ) 1 a (1 : ℝ)
  apply boundaryMap (lp.tsumCLM ℝ A ℝ) e
  rw [lp.tsumCLM_apply, tsum_eq_single a (fun i hi => lp.single_apply_ne _ _ _ hi)]
  exact lp.single_apply_self _ _ _

end Radial

end

end OMA.S_mo_299898

namespace OMA.S_mo_299898

noncomputable section

open Filter

namespace Radial

variable {A : Type}
abbrev One (α : Type) := lp (fun _ : α => ℝ) 1

def peaks (f : One A) : Set A := {a | ∀ b, ‖f b‖ ≤ ‖f a‖}

lemma finitePeaks (f : One A) (h : 0 < lp.tsumCLM ℝ A ℝ f) :
    (peaks f).Nonempty ∧ (peaks f).Finite := by
  have ex : ∃ a, f a ≠ 0 := by
    by_contra! hn
    have k : f = 0 := by
      apply lp.ext
      funext i
      exact hn i
    simp [k] at h
  obtain ⟨a,ha⟩ := ex
  have pos := norm_pos_iff.mpr ha
  have ht := Metric.tendsto_nhds.mp (Memℓp.summable_of_one f.property).tendsto_cofinite_zero _ pos
  let S := {i | ¬ ‖f i‖ < ‖f a‖}
  have fin : S.Finite := by
    simpa only [dist_zero_right] using (eventually_cofinite.mp ht)
  have ma : a ∈ S := lt_irrefl _
  have ma' := fin.mem_toFinset.mpr ma
  obtain ⟨z,hz,hmax⟩ := fin.toFinset.exists_max_image (fun i => ‖f i‖) ⟨a,ma'⟩
  refine ⟨⟨z,?_⟩,fin.subset ?_⟩
  · intro i
    rcases lt_or_ge ‖f i‖ ‖f a‖ with lt|ge
    · exact le_trans lt.le (hmax a ma')
    · exact hmax i (fin.mem_toFinset.mpr (not_lt.mpr ge))
  · intro i hi
    exact not_lt.mpr (hi a)

def candidates (P : Pure) (F : (s : Set P.U) → s.Nonempty → Fill s) : Selection.Multi P := by
  intro s h
  let L := lp.tsumCLM ℝ s ℝ
  let w := ((F s h).homeo (origin L)).val
  let C : Set P.U := Subtype.val '' peaks w
  have hC := finitePeaks w (positive L (F s h))
  have fin : C.Finite := hC.2.image _
  have listed : Selection.Listed C := by
    refine ⟨fin.toFinset.toList, fun x => ?_⟩
    rw [Finset.mem_toList, fin.mem_toFinset]
  refine ⟨⟨C,hC.1.image _,listed⟩,?_⟩
  rintro _ ⟨i,_,rfl⟩
  exact i.property

/-- The value is specified uniquely. The only use of a description
operation by the selection recursion is on singleton sets. -/
def readSingleton (P : Pure) : Selection.UniqueRead P :=
  fun _ h => ⟨h.exists.choose, h.exists.choose_spec⟩

theorem equivalence (em : ∀ p : Prop, Decidable p) (P : Pure) :
    Simultaneous P ↔ Select P := by
  constructor
  · rintro ⟨F⟩
    exact Selection.refineMultiple P em (readSingleton P) (candidates P F)
  · rintro ⟨s⟩
    exact ⟨fun t h => atPoint (s t h)⟩

end Radial

end

end OMA.S_mo_299898

namespace OMA.S_mo_299898

namespace Traces

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [TopologicalSpace Z]

/-- A closed alternative passes from the countable pairs to their closure.
The use of a weak inequality on each closed piece is deliberate. -/
lemma determines {a : ℕ → Z} {u : Z → X} {v : Z → Y} (hu : Continuous u) (hv : Continuous v)
    (test : Test (u ∘ a) (v ∘ a)) {z w : Z}
    (hz : z ∈ closure (Set.range a)) (hw : w ∈ closure (Set.range a))
    (k : u z = u w) : v z = v w := by
  by_contra h
  obtain ⟨e,he,hle⟩ := exists_rat_btwn (dist_pos.mpr h)
  obtain ⟨d,hd,m⟩ := test e (Rat.cast_pos.mp he)
  let C := {t : Z × Z | (d : ℝ) ≤ dist (u t.1) (u t.2)} ∪
    {t : Z × Z | dist (v t.1) (v t.2) ≤ (e : ℝ)}
  have cl : IsClosed C :=
    (isClosed_le continuous_const ((hu.comp continuous_fst).dist (hu.comp continuous_snd))).union
      (isClosed_le ((hv.comp continuous_fst).dist (hv.comp continuous_snd)) continuous_const)
  have sub : (Set.range a ×ˢ Set.range a) ⊆ C := by
    rintro ⟨x,y⟩ ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    rcases le_or_gt (d : ℝ) (dist (u (a i)) (u (a j))) with l|l
    · exact .inl l
    · exact .inr (m i j l).le
  have hin : (z,w) ∈ closure (Set.range a ×ˢ Set.range a) := by
    rw [closure_prod_eq]
    exact ⟨hz,hw⟩
  rcases closure_minimal sub cl hin with l|l
  · change (d : ℝ) ≤ dist (u z) (u w) at l
    rw [k,dist_self] at l
    exact (Rat.cast_pos.mpr hd : (0:ℝ) < d).not_ge l
  · exact hle.not_ge l

lemma numerical [CompactSpace X] {f : X → Y} (hf : Continuous f)
    (a : ℕ → X) (b : ℕ → Y) (e : ∀ i, f (a i) = b i) : Test a b := by
  intro r hr
  have h := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨d,hd,l⟩ := Metric.uniformContinuous_iff.mp h (r : ℝ) (Rat.cast_pos.mpr hr)
  obtain ⟨q,hq,hqd⟩ := exists_rat_btwn hd
  refine ⟨q,Rat.cast_pos.mp hq,?_⟩
  intro i j hij
  rw [← e i,← e j]
  exact l (lt_trans hij hqd)

lemma onto [CompactSpace Z] {p : Z → X} (hp : Continuous p)
    {a : ℕ → X} (h : DenseRange a) (sub : ∀ i, a i ∈ Set.range p) :
    Function.Surjective p :=
  fun x => h.induction_on (p := fun y => y ∈ Set.range p) x hp.isClosedMap.isClosed_range sub

/-- The compact set of limiting pairs projects homeomorphically onto
both spaces. All choices implicit in inversion have unique values. -/
theorem matching [CompactSpace X] [CompactSpace Y]
    (a : ℕ → X) (b : ℕ → Y) (ha : DenseRange a) (hb : DenseRange b)
    (u : Test a b) (v : Test b a) :
    ∃ H : X ≃ₜ Y, ∀ i, H (a i) = b i := by
  let c : ℕ → X × Y := fun i => (a i,b i)
  let K := closure (Set.range c)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let p : K → X := fun z => z.val.1
  let q : K → Y := fun z => z.val.2
  let s : ℕ → K := fun i => ⟨c i,subset_closure (Set.mem_range_self i)⟩
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have bp : Function.Bijective p := by
    refine ⟨?_,onto hp ha (fun i => ⟨s i,rfl⟩)⟩
    intro z w e
    exact Subtype.ext (Prod.ext e (determines (a := c) continuous_fst continuous_snd u
      z.property w.property e))
  have bq : Function.Bijective q := by
    refine ⟨?_,onto hq hb (fun i => ⟨s i,rfl⟩)⟩
    intro z w e
    exact Subtype.ext (Prod.ext (determines (a := c) continuous_snd continuous_fst v
      z.property w.property e) e)
  let g : K ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p bp) hp
  let h : K ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q bq) hq
  refine ⟨g.symm.trans h,fun i => ?_⟩
  change h (g.symm (g (s i))) = h (s i)
  rw [g.symm_apply_apply]

theorem criterion : TraceCriterion := by
  intro A B _ _ _ _ D f a hf hD ha hb
  constructor
  · rintro ⟨H,e⟩
    exact ⟨numerical H.continuous a _ (fun i => e _ (hD i)),
      numerical H.symm.continuous _ a (fun i => by
        change H.symm (f (a i)) = a i
        rw [← e _ (hD i),H.symm_apply_apply])⟩
  · rintro ⟨u,v⟩
    obtain ⟨H,k⟩ := matching a (f ∘ a) ha hb u v
    refine ⟨H,?_⟩
    intro x hx
    have sub : Set.range a ⊆ D := by
      rintro _ ⟨i,rfl⟩
      exact hD i
    let g : A → B × B := fun t => (H t,f t)
    have cg : ContinuousWithinAt g (Set.range a) x :=
      H.continuous.continuousWithinAt.prodMk ((hf x hx).mono sub)
    have eqs : Set.MapsTo g (Set.range a) {p : B × B | p.1 = p.2} := by
      rintro _ ⟨i,rfl⟩
      exact k i
    have t := cg.mem_closure (ha x) eqs
    rw [(isClosed_eq continuous_fst continuous_snd).closure_eq] at t
    exact t

end Traces

end OMA.S_mo_299898

open OMA.S_mo_299898

theorem OMA.solution : type_of% @OMA.S_mo_299898.main := by
  intro em
  refine ⟨?_, Radial.equivalence em, Traces.criterion⟩
  rintro A ⟨a⟩
  exact ⟨Radial.atPoint a⟩
