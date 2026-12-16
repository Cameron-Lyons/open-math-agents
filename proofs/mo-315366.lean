import OMAStatements.S_mo_315366
import Mathlib.Data.Finset.Max

namespace OMA.S_mo_315366

variable {m n : ℕ} {s t u : Grid} {p q r : Cond} {A : Type}

theorem Refines.refl (n : ℕ) (s : Grid) : Refines n s s := fun _ _ => List.prefix_refl _

theorem Refines.trans (h : Refines n s t) (k : Refines n t u) : Refines n s u :=
  fun i hi => (h i hi).trans (k i hi)

theorem Refines.cut (h : Refines n s t) (le : m ≤ n) : Refines m s t :=
  fun i hi => h i (hi.trans_le le)

/-- Replace just the initial block of coordinates. -/
def mix (n : ℕ) (s t : Grid) : Grid := fun i => if i < n then s i else t i

theorem mixFirst (n : ℕ) (s t : Grid) : Refines n s (mix n s t) := by
  intro i hi
  simp [mix,hi]

theorem Refines.raise (h : Refines m s t) (n : ℕ) : Refines n s (mix m t s) := by
  intro i _
  by_cases hi : i < m
  · simpa [mix,hi] using h i hi
  · simp [mix,hi]

theorem Rule.refine (a : Rule m A) (s : Grid) (n : ℕ) :
    ∃ t v, Refines n s t ∧ a.val t = some v := by
  obtain ⟨t,v,ht,hv⟩ := a.total s
  exact ⟨_,v,ht.raise n,a.stable (mixFirst _ _ _) hv⟩

def constant (n : ℕ) (a : A) : Rule n A where
  val _ := some a
  stable _ h := h
  total s := ⟨s,a,Refines.refl _ _,rfl⟩

def allEmpty : Cond := fun n => constant n []

theorem Fits.cut (h : Fits p n s) (le : m ≤ n) : Fits p m s :=
  fun _ hi => h _ (hi.trans_le le)

theorem Fits.later (h : Fits p n s) (k : Refines n s t) : Fits p n t := by
  intro i hi
  obtain ⟨w,hw,hp⟩ := h _ hi
  exact ⟨w,(p i).stable (k.cut hi.le) hw,hp.trans (k i hi)⟩

theorem Fits.step (h : Fits p n s) {w} (hw : (p n).val s = some w) (le : w <+: s n) :
    Fits p (n+1) s := by
  intro i hi
  rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | lt
  · exact ⟨w,hw,le⟩
  · exact h i lt

theorem someFits (p : Cond) (n : ℕ) : ∃ s, Fits p n s := by
  induction n with
  | zero => exact ⟨fun _ => [],fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,w,ht,hw⟩ := (p n).total s
    let u := mix n t (fun _ => w)
    have hu : Refines n t u := mixFirst _ _ _
    exact ⟨u,((hs.later ht).later hu).step ((p n).stable hu hw) (by simp [u,mix])⟩

theorem decisions (p : Cond) (m n : ℕ) (s : Grid) :
    ∃ t, Refines n s t ∧ ∀ i < m, ∃ w, (p i).val t = some w := by
  induction m with
  | zero => exact ⟨s,Refines.refl _ _,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,w,hu,hw⟩ := (p m).total t
    let v := mix m u t
    have hv : Refines m u v := mixFirst _ _ _
    refine ⟨v,ht.trans (hu.raise n),?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | lt
    · exact ⟨w,(p _).stable hv hw⟩
    obtain ⟨a,ha⟩ := h _ lt
    exact ⟨a,(p i).stable ((hu.trans hv).cut lt.le) ha⟩

theorem Stronger.refl (p : Cond) : Stronger p p := by
  intro n h _ u v hu hv
  rw [Option.some.inj (hu.symm.trans hv)]

theorem Stronger.fit (h : Stronger p q) (hs : Fits p n s) :
    ∃ t, Refines n s t ∧ Fits q n t := by
  obtain ⟨t,ht,hq⟩ := decisions q n n s
  have hp := hs.later ht
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨w,hw,hle⟩ := hp _ hi
  obtain ⟨v,hv⟩ := hq i hi
  exact ⟨v,hv,(h i t (hp.cut hi.le) _ _ hw hv).trans hle⟩

theorem Stronger.trans (h : Stronger p q) (k : Stronger q r) : Stronger p r := by
  intro n s hs u v hu hv
  obtain ⟨t,ht,hq⟩ := h.fit hs
  obtain ⟨a,w,ha,hw⟩ := (q n).total t
  have f := ht.trans ha
  exact (k n a (hq.later ha) _ _ hw ((r n).stable f hv)).trans
    (h n a (hs.later f) _ _ ((p n).stable f hu) hw)

theorem Compatible.refl (p : Cond) : Compatible p p :=
  ⟨p,Stronger.refl _,Stronger.refl _⟩

theorem Compatible.left (h : Compatible p q) (k : Stronger p r) : Compatible r q := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t,ht.trans k,hu⟩

def splice (p : Cond) (n : ℕ) (s : Grid) : Cond :=
  fun i => if i < n then constant i (s i) else p i

theorem spliceOld (p : Cond) (n : ℕ) (s : Grid) {i : ℕ} (hi : i < n) :
    (splice p n s i).val = fun _ => some (s i) := by simp [splice,hi,constant]

theorem spliceNew (p : Cond) (n : ℕ) (s : Grid) {i : ℕ} (hi : n ≤ i) :
    splice p n s i = p i := if_neg hi.not_gt

theorem Fits.fixHead (h : Fits p n s) : Stronger (OMA.S_mo_315366.splice p n s) p := by
  intro i t ht u v hu hv
  by_cases hi : i < n
  · have le : Refines i s t := by
      intro j hj
      obtain ⟨w,hw,hp⟩ := ht j hj
      rw [spliceOld _ _ _ (hj.trans hi)] at hw
      exact Option.some.inj hw ▸ hp
    obtain ⟨w,hw,hp⟩ := h i hi
    have eq := Option.some.inj (hv.symm.trans ((p i).stable le hw))
    rw [spliceOld _ _ _ hi] at hu
    rw [eq,← Option.some.inj hu]
    exact hp
  · rw [spliceNew _ _ _ (le_of_not_gt hi)] at hu
    rw [Option.some.inj (hv.symm.trans hu)]

theorem Fits.spliceRef (h : Fits (splice p n s) m t) (le : n ≤ m) : Refines n s t := by
  intro i hi
  obtain ⟨w,hw,hp⟩ := h i (hi.trans_le le)
  rw [spliceOld _ _ _ hi] at hw
  rw [Option.some.inj hw]
  exact hp

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {m n : ℕ} {s t : Grid} {A T : Type}

theorem Rule.ofRelation (R : Grid → A → Prop)
    (mono : ∀ h t a, Refines n h t → R h a → R t a)
    (uniq : ∀ h a b, R h a → R h b → a = b)
    (dense : ∀ s, ∃ t a, Refines n s t ∧ R t a) :
    ∃ f : Rule n A, ∀ h a, f.val h = some a ↔ R h a := by
  classical
  let v (h) := if e : ∃ a, R h a then some (Classical.choose e) else none
  have iff (h a) : v h = some a ↔ R h a := by
    unfold v
    split
    · rename_i e
      have h0 := Classical.choose_spec e
      exact ⟨fun h' => Option.some.inj h' ▸ h0,
        fun ha => congrArg some (uniq h _ _ h0 ha)⟩
    · rename_i e
      exact ⟨fun h => (nomatch h),fun h => (e ⟨a,h⟩).elim⟩
  have total (s) : ∃ t a, Refines n s t ∧ v t = some a := by
    obtain ⟨t,a,le,h⟩ := dense s
    exact ⟨t,a,le,(iff _ _).mpr h⟩
  exact ⟨⟨v,fun {s t a} h k => (iff _ _).mpr (mono s t a h ((iff _ _).mp k)),total⟩,iff⟩

/-- If countably many upward closed tests have dense union, a
Cohen name can select a successful test. First rule out every
smaller index by permanent incompatibility. -/
theorem chooseRule (R : ℕ → Grid → Prop)
    (mono : ∀ i s t, Refines n s t → R i s → R i t)
    (dense : ∀ s, ∃ i t, Refines n s t ∧ R i t) :
    ∃ f : Rule n ℕ, ∀ h i, f.val h = some i → R i h := by
  classical
  let possible (s : Grid) (i : ℕ) := ∃ t, Refines n s t ∧ R i t
  let P (s : Grid) (i : ℕ) := R i s ∧ ∀ j < i, ¬ possible s j
  have step (s t i) (le : Refines n s t) (h : P s i) : P t i := by
    refine ⟨mono i _ _ le h.1,?_⟩
    rintro j hj ⟨u,hu,hh⟩
    exact h.2 j hj ⟨u,le.trans hu,hh⟩
  have uniq (s i j) (h : P s i) (k : P s j) : i = j := by
    apply le_antisymm
    · exact le_of_not_gt fun lt => h.2 j lt ⟨s,Refines.refl _ _,k.1⟩
    · exact le_of_not_gt fun lt => k.2 i lt ⟨s,Refines.refl _ _,h.1⟩
  have find (s) : ∃ t i, Refines n s t ∧ P t i := by
    have ex : ∃ i, possible s i := dense s
    obtain ⟨t,ht,h⟩ := Nat.find_spec ex
    refine ⟨t,Nat.find ex,ht,h,?_⟩
    rintro j hj ⟨u,hu,hh⟩
    exact Nat.find_min ex hj ⟨u,ht.trans hu,hh⟩
  obtain ⟨f,hf⟩ := Rule.ofRelation P step uniq find
  exact ⟨f,fun s i h => ((hf _ _).mp h).1⟩

def Rule.bind (a : Rule m A) (le : m ≤ n) (f : A → Rule n T) : Rule n T where
  val h := (a.val h).bind (fun i => (f i).val h)
  stable := by
    intro s t v st h
    obtain ⟨i,hi,hv⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨i,a.stable (st.cut le) hi,(f i).stable st hv⟩
  total s := by
    obtain ⟨t,i,ht,hi⟩ := a.refine s n
    obtain ⟨u,v,hu,hv⟩ := (f i).total t
    exact ⟨u,v,ht.trans hu,Option.bind_eq_some_iff.mpr
      ⟨i,a.stable (hu.cut le) hi,hv⟩⟩

theorem Rule.bindValue (a : Rule m A) (le : m ≤ n) (f : A → Rule n T)
    {h i} (hi : a.val h = some i) :
    (a.bind le f).val h = (f i).val h := by simp [Rule.bind,hi]

/-- One countable list suffices for every finite tuple length. -/
theorem enumerateGrids :
    ∃ z : ℕ → Grid, ∀ n (s : Grid), ∃ j, Refines n s (z j) ∧ Refines n (z j) s := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (List Word)
  refine ⟨fun j i => (f j)[i]?.getD [],?_⟩
  intro n s
  obtain ⟨j,hj⟩ := hf (List.ofFn fun i : Fin n => s i.val)
  have he (i : ℕ) (hi : i < n) : (f j)[i]?.getD [] = s i := by
    rw [hj,List.getElem?_eq_getElem (by simpa)]
    simp
  exact ⟨j,fun i hi => by simp [he i hi],fun i hi => by simp [he i hi]⟩

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {p q r : Cond} {n m : ℕ} {s t : Grid}

def Same (n : ℕ) (p q : Cond) : Prop := ∀ i < n, p i = q i

theorem Same.symm (h : Same n p q) : Same n q p := fun i hi => (h i hi).symm

theorem Same.cut (h : Same n p q) (hle : m ≤ n) : Same m p q :=
  fun _ hi => h _ (hi.trans_le hle)

theorem Same.congr (h : Same n p q) (f : Fits p n t) : Fits q n t := by
  intro i hi
  rw [← h i hi]
  exact f i hi

theorem Fits.exchange (h : Fits p m t) (k : Fits q n t)
    (tail : ∀ i, n ≤ i → i < m → (p i).val t = (q i).val t) : Fits q m t := by
  intro i hi
  by_cases ha : i < n
  · exact k i ha
  rw [← tail _ (le_of_not_gt ha) hi]
  exact h i hi

theorem Fits.unsplice (h : Fits (splice p n s) m t) (le : n ≤ m) (k : Fits p n s) :
    Fits p m t :=
  h.exchange (k.later (h.spliceRef le)) fun _ hi _ => by rw [spliceNew _ _ _ hi]

theorem spliceOrder (s : Grid) (n : ℕ) (p q : Cond)
    (early : ∀ i < n, (q i).val = fun _ => some (s i))
    (late : ∀ i, n ≤ i → ∀ h, Fits (splice p n s) i h → ∀ u v,
      (p i).val h = some u → (q i).val h = some v → v <+: u) :
    Stronger (splice p n s) q := by
  intro i h hf u v hu hv
  by_cases hi : i < n
  · rw [spliceOld _ _ _ hi] at hu
    rw [early i hi] at hv
    rw [Option.some.inj (hu.symm.trans hv)]
  · rw [spliceNew _ _ _ (le_of_not_gt hi)] at hu
    exact late i (le_of_not_gt hi) h hf u v hu hv

theorem Stronger.spliced (le : Stronger p q) (h : Fits p n s) :
    Stronger (splice p n s) (splice q n s) := by
  apply spliceOrder
  · exact fun _ hi => spliceOld _ _ _ hi
  intro i hi t ht u v hu hv
  rw [spliceNew _ _ _ hi] at hv
  exact le i t (ht.unsplice hi h) _ _ hu hv

theorem tailOrder (h : Fits q n s)
    (late : ∀ i, n ≤ i → ∀ t, Refines n s t → (p i).val t = (q i).val t) :
    Stronger (splice p n s) q := by
  apply Stronger.trans (q := splice q n s) _ h.fixHead
  apply spliceOrder
  · exact fun _ hi => spliceOld _ _ _ hi
  intro i hi t ht u v hu hv
  rw [spliceNew _ _ _ hi] at hv
  rw [late i hi t (ht.spliceRef hi)] at hu
  rw [Option.some.inj (hu.symm.trans hv)]

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {p q : Cond} {D : Set Cond} {n : ℕ} {s t : Grid}

theorem findBelow (dense : Dense D) (h : Fits p n s) :
    ∃ r ∈ D, Stronger r p ∧ ∃ t, Refines n s t ∧ Fits r n t := by
  obtain ⟨r,hr,hsp⟩ := dense (splice p n s)
  obtain ⟨a,ha⟩ := someFits r n
  obtain ⟨t,ht,hfit⟩ := hsp.fit ha
  exact ⟨r,hr,hsp.trans h.fixHead,t,hfit.spliceRef le_rfl,ha.later ht⟩

/-- Read one extension from a countable list on the initial coordinates.
Outside the original cone the name may make any choice. -/
theorem selectTail (p : Cond) (n : ℕ) (dense : Dense D) :
    ∃ (c : Rule n ℕ) (r : ℕ → Cond),
      ∀ h j, Fits p n h → c.val h = some j →
      r j ∈ D ∧ Stronger (r j) p ∧ Fits (r j) n h := by
  classical
  obtain ⟨z,hz⟩ := enumerateGrids
  let ok (j : ℕ) (r : Cond) := r ∈ D ∧ Stronger r p ∧ Fits r n (z j)
  have ex (j : ℕ) : ∃ r, (∃ u, ok j u) → ok j r := by
    by_cases h : ∃ u, ok j u
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨p,fun e => (h e).elim⟩
  choose r hr using ex
  let R (j : ℕ) (h : Grid) := (ok j (r j) ∧ Refines n (z j) h) ∨
    ¬ ∃ t, Refines n h t ∧ Fits p n t
  have mono (j h t) (le : Refines n h t) (v : R j h) : R j t :=
    v.imp (fun ⟨a,b⟩ => ⟨a,b.trans le⟩) (fun no ⟨u,hu,hf⟩ => no ⟨u,le.trans hu,hf⟩)
  have total (h) : ∃ j t, Refines n h t ∧ R j t := by
    by_cases e : ∃ s, Refines n h s ∧ Fits p n s
    · obtain ⟨s,hs,hf⟩ := e
      obtain ⟨u,hu,le,t,ht,hg⟩ := findBelow dense hf
      obtain ⟨j,hj,hj'⟩ := hz n t
      exact ⟨j,t,hs.trans ht,Or.inl ⟨hr j ⟨u,hu,le,hg.later hj⟩,hj'⟩⟩
    · exact ⟨0,h,Refines.refl _ _,Or.inr e⟩
  obtain ⟨c,hc⟩ := chooseRule R mono total
  refine ⟨c,r,?_⟩
  intro h j fit choice
  obtain ⟨⟨good,le,hf⟩,hl⟩ := (hc _ _ choice).resolve_right
    (fun bad => bad ⟨h,Refines.refl _ _,fit⟩)
  exact ⟨good,le,hf.later hl⟩

def combine (p : Cond) (c : Rule n ℕ) (r : ℕ → Cond) : Cond :=
  fun i => if hi : n ≤ i then c.bind hi (fun j => r j i) else p i

theorem combineFirst (p : Cond) (c : Rule n ℕ) (r : ℕ → Cond) :
    Same n (combine p c r) p := fun _ hi => dif_neg (not_le_of_gt hi)

theorem combineAt (p : Cond) {c : Rule n ℕ} (r : ℕ → Cond) {j}
    (choice : c.val s = some j) (i) (hi : n ≤ i) :
    (combine p c r i).val s = (r j i).val s := by
  rw [combine,dif_pos hi,Rule.bindValue c hi _ choice]

theorem pureStep (p : Cond) (n : ℕ) (dense : Dense D) :
    ∃ q, Stronger q p ∧ Same n q p ∧ ∃ T ⊆ D, T.Countable ∧ CoversBelow T q := by
  obtain ⟨c,r,good⟩ := selectTail p n dense
  let q := combine p c r
  have head : Same n q p := combineFirst p c r
  refine ⟨q,?_,head,Set.range r ∩ D,Set.inter_subset_right,
    (Set.countable_range r).mono Set.inter_subset_left,?_⟩
  · intro i s fit u v hu hv
    by_cases hi : i < n
    · rw [← head i hi] at hv
      rw [Option.some.inj (hv.symm.trans hu)]
    obtain ⟨t,j,ht,hj⟩ := c.refine s i
    have ft := fit.later ht
    have le := le_of_not_gt hi
    obtain ⟨_,hjle,hfit⟩ := good t j (head.congr (ft.cut le)) hj
    have hr : Fits (r j) i t := ft.exchange hfit fun a ha _ => combineAt p r hj a ha
    have h := (q i).stable ht hu
    change (combine p c r i).val t = some u at h
    rw [combineAt p r hj i le] at h
    exact hjle i t hr _ _ h ((p i).stable ht hv)
  · intro u uq
    obtain ⟨s,hs⟩ := someFits u n
    obtain ⟨t,ht,hq⟩ := uq.fit hs
    obtain ⟨v,j,hv,hj⟩ := c.total t
    obtain ⟨hd,_,hr⟩ := good v j (head.congr (hq.later hv)) hj
    have hu := hs.later (ht.trans hv)
    refine ⟨r j,⟨Set.mem_range_self _,hd⟩,splice u n v,hu.fixHead,?_⟩
    apply (uq.spliced hu).trans
    apply tailOrder hr
    exact fun i hi _ h => combineAt p r (c.stable h hj) i hi

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {f : ℕ → Cond}

/-- Each coordinate is fixed forever at the next stage. -/
def limit (f : ℕ → Cond) : Cond := fun i => f (i+1) i

theorem descending (step : ∀ n, Stronger (f (n+1)) (f n)) {i j : ℕ} (le : i ≤ j) :
    Stronger (f j) (f i) := by
  induction j,le using Nat.le_induction with
  | base => exact Stronger.refl _
  | succ j _ ih => exact (step j).trans ih

theorem fixed (step : ∀ n, Same n (f (n+1)) (f n)) (n : ℕ) :
    Same n (limit f) (f n) := by
  intro i hi
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n h ih => exact ih.trans ((step n _ h).symm)

theorem fuses (le : ∀ n, Stronger (f (n+1)) (f n))
    (eq : ∀ n, Same n (f (n+1)) (f n)) (m : ℕ) : Stronger (limit f) (f m) := by
  intro i t h u v hu hv
  let k := max (i+1) m
  have sk := fixed eq k
  have ik : i < k := Nat.lt_of_succ_le (le_max_left (i+1) m)
  have kfit := (sk.cut ik.le).congr h
  rw [sk i ik] at hu
  exact descending le (le_max_right _ _) i t kfit _ _ hu hv

theorem countableFusion : Fusion := by
  intro p D dense
  choose next hle heq hs using fun n (q : Cond) => pureStep q n (dense n)
  let f : ℕ → Cond := Nat.rec p fun n q => next n q
  have le (n) : Stronger (f (n+1)) (f n) := hle n (f n)
  have eq (n) : Same n (f (n+1)) (f n) := heq n (f n)
  refine ⟨limit f,fuses le eq 0,?_⟩
  intro n
  obtain ⟨T,sub,hc,covers⟩ := hs n (f n)
  exact ⟨T,sub,hc,fun q h => covers q (h.trans (fuses le eq (n+1)))⟩

end OMA.S_mo_315366

namespace OMA.S_mo_315366

open Cardinal

theorem Rule.equal {A : Type} {n : ℕ} (f g : Rule n A)
    (h : ∀ s, f.val s = g.val s) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem Rule.equiv {A : Type} {n : ℕ} (f : Rule n A) {s t}
    (hs : Refines n s t) (ht : Refines n t s) : f.val s = f.val t := by
  cases h : f.val s with
  | some a => exact (f.stable hs h).symm
  | none =>
    cases k : f.val t with
    | none => rfl
    | some a => exact h.symm.trans (f.stable ht k)

theorem condSize : #Cond ≤ 𝔠 := by
  obtain ⟨z,hz⟩ := enumerateGrids
  let f (p : Cond) (n j : ℕ) := (p n).val (z j)
  have inj : Function.Injective f := by
    intro p q h
    funext n
    apply Rule.equal
    intro s
    obtain ⟨j,ht,hu⟩ := hz n s
    rw [(p n).equiv ht hu,(q n).equiv ht hu]
    exact congrFun (congrFun h n) j
  have small (A : Type) (ha : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id,mk_nat]
    exact (power_le_power_right ha).trans continuum_power_aleph0.le
  exact (mk_le_of_injective inj).trans
    (small _ (small _ (mk_le_aleph0.trans aleph0_lt_continuum.le)))

variable {I J K : Type}

theorem Onto.bound (h : Onto I J) : #J ≤ #I * 𝔠 := by
  obtain ⟨E,deter,_,onto⟩ := h
  choose p hp using fun j => onto j allEmpty
  choose i hi using fun j => (show ∃ i, E i (p j) j from (hp j).1)
  have inj : Function.Injective (fun j => (i j,p j)) := by
    intro a b h
    obtain ⟨ei,ep⟩ := Prod.mk.inj h
    have e := hi a
    rw [ei,ep] at e
    exact deter _ _ _ _ _ e (hi b) (Compatible.refl _)
  have le := mk_le_of_injective inj
  rw [mk_prod,lift_id,lift_id] at le
  exact le.trans (mul_le_mul_right condSize _)

theorem Onto.pull (h : Onto I J) {f : K → I} (hf : Function.Surjective f) : Onto K J := by
  obtain ⟨E,deter,tot,onto⟩ := h
  refine ⟨fun k => E (f k),fun _ => deter _,fun _ => tot _,?_⟩
  intro y q
  obtain ⟨p,⟨i,he⟩,le⟩ := onto y q
  obtain ⟨k,rfl⟩ := hf i
  exact ⟨p,⟨k,he⟩,le⟩

theorem Onto.finite [Finite I] (h : Onto I J) : #J ≤ #I := by
  obtain ⟨E,deter,tot,onto⟩ := h
  have cover (s : Set I) (hs : s.Finite) :
      ∃ q, ∀ i ∈ s, ∃ p x, Stronger q p ∧ E i p x := by
    induction s,hs using Set.Finite.induction_on with
    | empty => exact ⟨allEmpty,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,⟨x,hx⟩,le⟩ := tot i p
      refine ⟨q,?_⟩
      rintro j (rfl | hj)
      · exact ⟨q,x,Stronger.refl _,hx⟩
      obtain ⟨t,y,ht,hy⟩ := hp j hj
      exact ⟨t,y,le.trans ht,hy⟩
  obtain ⟨q,hq⟩ := cover _ (Set.finite_univ)
  choose p x hp hx using fun i => hq i (Set.mem_univ i)
  apply mk_le_of_surjective (f := x)
  intro y
  obtain ⟨r,⟨i,he⟩,le⟩ := onto y q
  exact ⟨i,deter _ _ _ _ _ (hx i) he ⟨r,le.trans (hp i),Stronger.refl _⟩⟩

end OMA.S_mo_315366

namespace OMA.S_mo_315366

open Cardinal
variable {I J : Type}

theorem Onto.countable (h : Onto ℕ J) : Countable J := by
  obtain ⟨E,deter,tot,onto⟩ := h
  obtain ⟨q,_,hq⟩ := countableFusion allEmpty (fun n => {p | ∃ x, E n p x}) tot
  choose T ht hc cov using hq
  have ex (n : ℕ) (p : T n) : ∃ x, E n p.val x := ht n p.property
  choose val hv using ex
  have small (n) : (Set.range (val n)).Countable := by
    let := (hc n).to_subtype
    exact Set.countable_range _
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion small).mono
  intro y _
  obtain ⟨p,⟨i,he⟩,le⟩ := onto y q
  obtain ⟨t,ht,compatible⟩ := cov i p le
  refine Set.mem_iUnion.mpr ⟨i,⟨⟨t,ht⟩,?_⟩⟩
  exact (deter _ _ _ _ _ he (hv i ⟨t,ht⟩) compatible).symm

theorem noCollapseCH (ch : (𝔠 : Cardinal.{0}) = ℵ_ 1) (I J : Type) (h : Onto I J) : #J ≤ #I := by
  rcases lt_or_ge (#I) ℵ₀ with small | big
  · let := mk_lt_aleph0_iff.mp small
    exact h.finite
  rcases lt_or_ge (#I) 𝔠 with small | large
  · rw [ch,lt_aleph_one_iff] at small
    let := mk_le_aleph0_iff.mp small
    let := aleph0_le_mk_iff.mp big
    obtain ⟨f,hf⟩ := exists_surjective_nat I
    exact (mk_le_aleph0_iff.mpr (h.pull hf).countable).trans big
  exact h.bound.trans (mul_eq_left big large aleph0_lt_continuum.ne_bot).le

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {n : ℕ} {s t : Grid} {A T : Type}

def Rule.map (r : Rule n A) (f : A → T) : Rule n T where
  val h := (r.val h).map f
  stable := by
    intro s t v st h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨u,r.stable st hu,rfl⟩
  total s := by
    obtain ⟨t,v,le,hv⟩ := r.total s
    exact ⟨t,f v,le,by simp [hv]⟩

def stamp (p : Cond) (a : Ray) : Cond :=
  fun i => (p i).map (fun w => w ++ [a i])

theorem stampStronger (p : Cond) (a : Ray) : Stronger (stamp p a) p := by
  intro n h _ u v hu hv
  simp [stamp,Rule.map,hv] at hu
  rw [← hu]
  exact List.prefix_append _ _

theorem stamped (p : Cond) {a : Ray} (h : Fits (stamp p a) (n+1) s) :
    ∃ w, (p n).val s = some w ∧ w ++ [a n] <+: s n := by
  obtain ⟨u,hu,le⟩ := h n (Nat.lt_succ_self _)
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hu
  exact ⟨w,hw,le⟩

theorem sameBit {w v : Word} {a b : Bool} (ha : w ++ [a] <+: v) (hb : w ++ [b] <+: v) :
    a = b := by
  have eq := ((ha.getElem (i := w.length) (by simp))).trans
    (hb.getElem (i := w.length) (by simp)).symm
  simpa using eq

theorem stampUnique (p : Cond) {a b : Ray}
    (ha : Fits (stamp p a) (n+1) s) (hb : Fits (stamp p b) (n+1) s) : a n = b n := by
  obtain ⟨w,hw,le⟩ := stamped p ha
  obtain ⟨u,hu,lt⟩ := stamped p hb
  obtain rfl := Option.some.inj (hw.symm.trans hu)
  exact sameBit le lt

variable {B : Type} [CompleteBooleanAlgebra B] {x : ℕ → ℕ → B}

theorem cylBit (x : ℕ → ℕ → B) (h : Grid) {i j n} (hi : i < n) (hj : j < (h i).length) :
    cylinder x n h ≤ if (h i)[j] then x i j else (x i j)ᶜ :=
  iInf_le_of_le (⟨i,hi⟩ : Fin n) (iInf_le _ (⟨j,hj⟩ : Fin (h i).length))

theorem consistent (ne : cylinder x n s ⊓ cylinder x n t ≠ ⊥)
    {i j} (hi : i < n) (hs : j < (s i).length) (ht : j < (t i).length) : (s i)[j] = (t i)[j] := by
  have le := inf_le_inf (cylBit x s hi hs) (cylBit x t hi ht)
  cases a : (s i)[j] <;> cases b : (t i)[j] <;> try rfl
  all_goals
    apply (ne _).elim
    apply le_bot_iff.mp
    simpa [a,b] using le

theorem joinable (ne : cylinder x n s ⊓ cylinder x n t ≠ ⊥) :
    ∃ u, Refines n s u ∧ Refines n t u := by
  have fork (i) (hi : i < n) : s i <+: t i ∨ t i <+: s i := by
    rcases le_total (s i).length (t i).length with h | h
    · exact Or.inl (List.prefix_iff_getElem.mpr
        ⟨h,fun _ hj => consistent ne hi hj (hj.trans_le h)⟩)
    · exact Or.inr (List.prefix_iff_getElem.mpr
        ⟨h,fun _ hj => (consistent ne hi (hj.trans_le h) hj).symm⟩)
  have ex (i) : ∃ v : Word, i < n → s i <+: v ∧ t i <+: v := by
    by_cases h : i < n
    · rcases fork _ h with st | ts
      · exact ⟨_,fun _ => ⟨st,List.prefix_refl _⟩⟩
      · exact ⟨_,fun _ => ⟨List.prefix_refl _,ts⟩⟩
    exact ⟨[],fun hi => (h hi).elim⟩
  choose u hu using ex
  exact ⟨u,fun i hi => (hu i hi).1,fun i hi => (hu i hi).2⟩

end OMA.S_mo_315366

namespace OMA.S_mo_315366
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B]

/-- Distinct stamps give disjoint Borel bodies in every Boolean model. -/
theorem disjointStamps (x : ℕ → ℕ → B) (p : Cond) (a b : Ray) (ne : a ≠ b) :
    body x (stamp p a) ⊓ body x (stamp p b) = ⊥ := by
  obtain ⟨n,hn⟩ : ∃ n, a n ≠ b n := by
    by_contra! eq
    exact ne (funext eq)
  apply le_bot_iff.mp
  apply (inf_le_inf (iInf_le _ (n+1)) (iInf_le _ (n+1))).trans
  simp only [iSup_inf_eq,inf_iSup_eq]
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  apply le_bot_iff.mpr
  by_contra nz
  obtain ⟨u,h,k⟩ := joinable nz
  exact hn (stampUnique p (ht.later h) (hs.later k))

theorem manyRays : ¬Countable Ray := by
  intro h
  obtain ⟨f,hf⟩ := exists_surjective_nat Ray
  obtain ⟨n,hn⟩ := hf (fun i => !(f i i))
  have e := congrFun hn n
  exact Bool.not_ne_self _ e.symm

theorem avoidsCCC (ccc : CCC B) (x : ℕ → ℕ → B) : Dense {p | body x p = ⊥} := by
  intro p
  by_contra no
  apply manyRays
  apply ccc Ray (fun a => body x (stamp p a)) _ (disjointStamps x p)
  exact fun a h => no ⟨stamp p a,h,stampStronger _ _⟩

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {x y : Ray} {s t : Grid} {w v : Word} {m n : ℕ}

@[simp] theorem initialLength (x : Ray) (n) : (initial x n).length = n :=
  List.length_ofFn

@[simp] theorem initialGet (x : Ray) (n i) (hi : i < (initial x n).length) :
    (initial x n)[i] = x i := List.getElem_ofFn hi

theorem initialMono (x : Ray) (le : m ≤ n) : initial x m <+: initial x n :=
  List.prefix_iff_getElem.mpr ⟨by simpa,fun _ _ => by simp⟩

def Ext (w : Word) (x : Ray) := ∀ i, ∀ hi : i < w.length, x i = w[i]

theorem Ext.toInitial (h : Ext w x) (le : w.length ≤ n) : w <+: initial x n := by
  exact List.prefix_iff_getElem.mpr ⟨by simpa,fun i hi => by simp [h i hi]⟩

theorem extInitial (x : Ray) (n) : Ext (initial x n) x := fun _ _ => (initialGet _ _ _ _).symm

def padded (w : Word) : Ray := fun i => w[i]?.getD false

theorem extPadded (w : Word) : Ext w (padded w) :=
  fun _ h => by simp [padded,List.getElem?_eq_getElem h]

theorem leftAppend (w : Word) {a b : Word} (h : a <+: b) : w ++ a <+: w ++ b := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,List.append_assoc _ _ _⟩

def row (x : Ray) (i : ℕ) : Ray := fun j => x (Nat.pair i j)

def sample (s : Grid) (x : Ray) (k : ℕ) : Grid :=
  fun i => s i ++ initial (row x i) k

theorem sampleStart (n : ℕ) (s : Grid) (x : Ray) (k : ℕ) : Refines n s (sample s x k) :=
  fun _ _ => List.prefix_append _ _

theorem sampleMore (n : ℕ) (s : Grid) (x : Ray) {k l} (le : k ≤ l) :
    Refines n (sample s x k) (sample s x l) :=
  fun i _ => leftAppend _ (initialMono (row x i) le)

theorem sampleStable {k} (hy : Ext (initial x (Nat.pair n k)) y) :
    Refines n (sample s x k) (sample s y k) := by
  intro i hi
  apply leftAppend
  apply List.prefix_iff_getElem.mpr
  refine ⟨by simp,?_⟩
  intro j hj
  have jk : j < k := by simpa using hj
  have lt := (Nat.pair_lt_pair_left j hi).trans (Nat.pair_lt_pair_right n jk)
  have h := hy _ (show Nat.pair i j < (initial x (Nat.pair n k)).length by simpa)
  simpa [row] using h.symm

/-- A further finite decision on the n-dimensional Cohen tuple can
be reached by extending the interleaved bits in a single sample. -/
theorem sampleReach (h : Refines n (sample s x w.length) t) (hx : Ext w x) :
    ∃ y k, Ext w y ∧ Refines n t (sample s y k) := by
  let v (i) := (t i).drop (s i).length
  have eq (i) (hi : i < n) : t i = s i ++ v i := by
    have hs := (sampleStart n s x w.length).trans h i hi
    unfold v
    exact ((congrArg (fun a => a ++ (t i).drop (s i).length)
      (List.prefix_iff_eq_take.mp hs)).trans (List.take_append_drop _ _)).symm
  have pre (i) (hi : i < n) : initial (row x i) w.length <+: v i := by
    obtain ⟨z,hz⟩ := h i hi
    unfold v
    rw [← hz,sample,List.append_assoc,List.drop_left]
    exact List.prefix_append _ _
  let y (a : ℕ) := if a.unpair.1 < n then padded (v a.unpair.1) a.unpair.2 else x a
  have same (i) (hi : i < n) : row y i = padded (v i) :=
    funext fun j => by simp [row,y,hi]
  have earlier (i j) (hi : i < n) (hj : j < w.length) : y (Nat.pair i j) = x (Nat.pair i j) := by
    have lt : j < (initial (row x i) w.length).length := by simpa
    have l := (pre i hi).getElem lt
    change row y i j = row x i j
    rw [same i hi,extPadded _ j (lt.trans_le (pre i hi).length_le),← l,initialGet]
  let k := (Finset.range n).sup (fun i => (v i).length)
  refine ⟨y,k,?_,?_⟩
  · intro a ha
    rw [← hx a ha]
    by_cases hi : a.unpair.1 < n
    · simpa using earlier a.unpair.1 a.unpair.2 hi ((Nat.unpair_right_le a).trans_lt ha)
    · simp [y,hi]
  · intro i hi
    rw [eq i hi,sample,same i hi]
    exact leftAppend _ ((extPadded (v i)).toInitial
      (Finset.le_sup (f := fun i => (v i).length) (Finset.mem_range.mpr hi)))

end OMA.S_mo_315366

namespace OMA.S_mo_315366

variable {X : Set Ray} {D : Set (ℕ → ℕ)} {n : ℕ}

def hit (p : Cond) (s : Grid) (n : ℕ) (w : Word) : Prop :=
  ∀ x, Ext w x → ∃ k u, (p n).val (sample s x k) = some u

theorem hitDense (p : Cond) (s : Grid) (n : ℕ) (w : Word) :
    ∃ v, w <+: v ∧ hit p s n v := by
  obtain ⟨t,u,ht,hu⟩ := (p n).total (sample s (padded w) w.length)
  obtain ⟨y,k,hy,le⟩ := sampleReach ht (extPadded w)
  let m := max w.length (Nat.pair n k)
  refine ⟨initial y m,hy.toInitial (le_max_left _ _),?_⟩
  intro x hx
  have e : Ext (initial y (Nat.pair n k)) x := by
    intro i hi
    have im := hi.trans_le (initialMono y (le_max_right w.length _)).length_le
    rw [hx i im,initialGet,initialGet]
  exact ⟨k,u,(p n).stable (le.trans (sampleStable e)) hu⟩

/-- Use one member of the nonmeagre set to hit all the dense domains.
The length of the required sample and the length of the string it
decides are both bounded by a single member of D. -/
theorem sampled (large : Nonmeagre X) (dom : Dominates D) (z : ℕ → Grid) (p : Cond) :
    ∃ x ∈ X, ∃ d ∈ D, ∀ n j, ∃ u,
      (p n).val (sample (z j) x (d (Nat.pair n j))) = some u ∧ u.length ≤ d (Nat.pair n j) := by
  let U (i : ℕ) := hit p (z i.unpair.2) i.unpair.1
  obtain ⟨x,hx,h⟩ := large U fun _ => hitDense p _ _
  have ex (i : ℕ) : ∃ k u, (p i.unpair.1).val (sample (z i.unpair.2) x k) = some u := by
    obtain ⟨m,hm⟩ := h i
    exact hm x (extInitial _ _)
  choose k u hu using ex
  obtain ⟨d,hd,le⟩ := dom fun i => max (k i) (u i).length
  refine ⟨x,hx,d,hd,?_⟩
  intro n j
  have atPair := hu (Nat.pair n j)
  have eq : (Nat.pair n j).unpair.1 = n := by simp
  rw [eq,Nat.unpair_pair] at atPair
  have hi := max_le_iff.mp (le (Nat.pair n j))
  exact ⟨_,(p n).stable (sampleMore _ _ _ hi.1) atPair,hi.2⟩

abbrev Positions := ∀ n, Rule n ℕ

def Clears (k : Positions) (p : Cond) : Prop :=
  ∀ n h i u, (k n).val h = some i → (p n).val h = some u → u.length ≤ i

theorem bySamples (z : ℕ → Grid) (hz : ∀ n (s : Grid), ∃ j, Refines n s (z j))
    (x : Ray) (d : ℕ → ℕ) (n : ℕ) :
    ∃ a : Rule n ℕ, ∀ h i, a.val h = some i →
      ∃ j, i = d (Nat.pair n j) ∧ Refines n (sample (z j) x i) h := by
  let R (j) := Refines n (sample (z j) x (d (Nat.pair n j)))
  have dense (s : Grid) : ∃ j t, Refines n s t ∧ R j t := by
    obtain ⟨j,hj⟩ := hz n s
    exact ⟨j,_,hj.trans (sampleStart n (z j) x _),Refines.refl _ _⟩
  obtain ⟨f,hf⟩ := chooseRule R (fun _ _ _ h k => k.trans h) dense
  refine ⟨f.map (fun j => d (Nat.pair n j)),?_⟩
  intro h i hi
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨j,rfl,hf _ _ hj⟩

/-- A ground family of adaptive positions works against every
sequence of names, even when their lengths have no uniform bound. -/
theorem selectors (large : Nonmeagre X) (dom : Dominates D) :
    ∃ K : (X × D) → Positions, ∀ p, ∃ a, Clears (K a) p := by
  obtain ⟨z,hz⟩ := enumerateGrids
  have hg (n) (s : Grid) : ∃ j, Refines n s (z j) := by
    obtain ⟨j,hj,_⟩ := hz n s
    exact ⟨j,hj⟩
  choose k hk using bySamples z hg
  refine ⟨fun a => k a.1.val a.2.val,?_⟩
  intro p
  obtain ⟨x,hx,d,hd,cover⟩ := sampled large dom z p
  refine ⟨(⟨x,hx⟩,⟨d,hd⟩),?_⟩
  intro n h i u hi hu
  obtain ⟨j,rfl,le⟩ := hk x d n h i hi
  obtain ⟨w,hw,lt⟩ := cover n j
  have eq := Option.some.inj (hu.symm.trans ((p n).stable le hw))
  rw [eq]
  exact lt

end OMA.S_mo_315366

namespace OMA.S_mo_315366

/-- A coherent partial name with dense range can be made total.
Give it a default value where no further decision is possible. -/
theorem completeMap {I J : Type} (d : J) (R : I → Cond → J → Prop)
    (unique : ∀ i p q x y, R i p x → R i q y → Compatible p q → x = y)
    (onto : ∀ x, Dense {p | ∃ i, R i p x}) : Onto I J := by
  let E (i p x) := ∃ q, Stronger p q ∧ R i q x
  let F (i p x) := E i p x ∨ (x = d ∧ ¬ ∃ q y, Stronger q p ∧ E i q y)
  have step (i) {p q x} (h : Stronger p q) (e : E i q x) : E i p x := by
    obtain ⟨u,le,hu⟩ := e
    exact ⟨u,h.trans le,hu⟩
  refine ⟨F,?_,?_,?_⟩
  · rintro i p q x y hp hq ⟨t,ht,hu⟩
    rcases hp with hp | ⟨rfl,hp⟩ <;> rcases hq with hq | ⟨rfl,hq⟩
    · obtain ⟨u,ut,ux⟩ := step i ht hp
      obtain ⟨v,vt,vy⟩ := step i hu hq
      exact unique _ _ _ _ _ ux vy ⟨t,ut,vt⟩
    · exact (hq ⟨t,x,hu,step i ht hp⟩).elim
    · exact (hp ⟨t,y,ht,step i hu hq⟩).elim
    · rfl
  · intro i p
    by_cases h : ∃ q y, Stronger q p ∧ E i q y
    · obtain ⟨q,y,le,e⟩ := h
      exact ⟨q,⟨y,Or.inl e⟩,le⟩
    exact ⟨p,⟨d,Or.inr ⟨rfl,h⟩⟩,Stronger.refl _⟩
  · intro x p
    obtain ⟨q,⟨i,h⟩,le⟩ := onto x p
    exact ⟨q,⟨i,Or.inl ⟨q,Stronger.refl _,h⟩⟩,le⟩

end OMA.S_mo_315366

namespace OMA.S_mo_315366

def marked (i : ℕ) (b : Bool) (w : Word) := (w ++ List.replicate (i-w.length) false) ++ [b]

theorem markExtends (i : ℕ) (b : Bool) (w : Word) : w <+: marked i b w :=
  List.prefix_append_of_prefix (List.prefix_append _ _)

theorem markBit {i : ℕ} {b : Bool} {w : Word} (h : w.length ≤ i) :
    (marked i b w)[i]? = some b := by
  let u := w ++ List.replicate (i-w.length) false
  have len : u.length = i := by simp [u]; omega
  change (u ++ [b])[i]? = some b
  rw [← len,List.getElem?_concat_length]

def writeBits (k : Positions) (p : Cond) (x : Ray) : Cond :=
  fun n => (k n).bind le_rfl (fun i => (p n).map (marked i (x n)))

theorem written {k : Positions} {p : Cond} {x : Ray} {n h u}
    (hu : (writeBits k p x n).val h = some u) :
    ∃ i w, (k n).val h = some i ∧ (p n).val h = some w ∧ marked i (x n) w = u := by
  obtain ⟨i,hi,hv⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨i,w,hi,hw,eq⟩

theorem writeStronger (k : Positions) (p : Cond) (x : Ray) : Stronger (writeBits k p x) p := by
  intro n h _ u v hu hv
  obtain ⟨i,w,_,hw,rfl⟩ := written hu
  rw [Option.some.inj (hv.symm.trans hw)]
  exact markExtends _ _ _

def ReadsAt (k : Positions) (p : Cond) (x : Ray) : Prop :=
  ∀ n h i u, (k n).val h = some i → (p n).val h = some u → u[i]? = some (x n)

theorem readsWritten {k : Positions} {p : Cond} (c : Clears k p) (x : Ray) :
    ReadsAt k (writeBits k p x) x := by
  intro n h i u hi hu
  obtain ⟨j,w,hj,hw,rfl⟩ := written hu
  rw [Option.some.inj (hi.symm.trans hj)]
  exact markBit (c n _ _ _ hj hw)

theorem readLonger {u v : Word} {i : ℕ} {b : Bool} (le : u <+: v) (h : u[i]? = some b) :
    v[i]? = some b := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem?_eq_some_iff.mpr ⟨hi.trans_le le.length_le,(le.getElem hi).symm⟩

/-- Coherence uses a single finite Cohen history deciding all four
names, below the common extension on its earlier coordinates. -/
theorem readUnique (k : Positions) (p q : Cond) (x y : Ray)
    (hp : ReadsAt k p x) (hq : ReadsAt k q y) (joint : Compatible p q) : x = y := by
  obtain ⟨r,le,lt⟩ := joint
  funext n
  obtain ⟨s,hs⟩ := someFits r n
  obtain ⟨t,i,st,hi⟩ := (k n).total s
  obtain ⟨a,u,ta,hu⟩ := (p n).total t
  obtain ⟨b,v,ab,hv⟩ := (q n).total a
  obtain ⟨d,w,bd,hw⟩ := (r n).total b
  have td := ta.trans (ab.trans bd)
  have fit := hs.later (st.trans td)
  have idx := (k n).stable td hi
  have left := (p n).stable (ab.trans bd) hu
  have right := (q n).stable bd hv
  have hx := readLonger (le n d fit w u hw left) (hp _ _ _ _ idx left)
  have hy := readLonger (lt n d fit w v hw right) (hq _ _ _ _ idx right)
  exact Option.some.inj (hx.symm.trans hy)

theorem ontoReals {X D} (large : Nonmeagre X) (dom : Dominates D) : Onto (X × D) Ray := by
  obtain ⟨K,hK⟩ := selectors large dom
  apply completeMap (fun _ => false) (fun a => ReadsAt (K a)) (fun _ => readUnique _)
  intro x p
  obtain ⟨a,ha⟩ := hK p
  exact ⟨_,⟨a,readsWritten ha x⟩,writeStronger _ _ _⟩

end OMA.S_mo_315366

open OMA.S_mo_315366
open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_315366.main := by
  exact ⟨fun _ _ hc => avoidsCCC hc,countableFusion,fun _ h => h.countable,
    fun _ _ h => h.bound,noCollapseCH,fun _ _ h k => ontoReals h k⟩
