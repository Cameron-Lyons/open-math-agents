import OMAStatements.S_mo_456231

namespace OMA.S_mo_456231

variable {M : Model} {T : Theory} {v : ℕ → M.D} {C : Context} {a : Fact}

theorem glue (M : Model) : Glue M ↔ Covers M := by
  constructor
  · intro h x hx
    by_contra no
    let f : ∀ n, PartAt M n → Prop := fun _ _ => False
    obtain ⟨_,_,unique⟩ := h Prop f (fun _ _ _ _ _ => rfl)
    have eq : (fun z : Carrier M => z.val = x) = (fun _ => False) := by
      apply (unique _ ?_).trans (unique _ (fun _ _ => rfl)).symm
      intro n z
      apply propext
      exact iff_false_intro fun e => no ⟨n,e ▸ z.property⟩
    exact (show False from Eq.mp (congrFun eq ⟨x,hx⟩) rfl)
  intro h Y f agree
  choose n hn using fun x : Carrier M => h x.val x.property
  let g := fun x => f (n x) ⟨x,hn x⟩
  refine ⟨g,fun i x => agree _ i x.val (hn _) x.property,?_⟩
  intro u hu
  exact funext fun x => hu _ ⟨x,hn x⟩

theorem higher (h : Base T M) {x : M.D} {i j : ℕ} (hi : onStage M i x) (le : i ≤ j) :
    onStage M j x := by
  induction j,le using Nat.le_induction with
  | base => exact hi
  | succ j _ ih => exact ((h j).2 _ ih).2

theorem finiteTuples (h : Base T M) (g : Glue M) : FiniteTuples M := by
  intro l
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨k,hk⟩ := (glue M).mp g a.val a.property
    refine ⟨max k n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hl
    · exact higher h hk (le_max_left _ _)
    exact higher h (hn x hl) (le_max_right _ _)

theorem guard_iff (M : Model) (v : ℕ → M.D) (n i : ℕ) :
    Holds M v (guardAt n i) ↔ (cat M (v i) → onStage M n (v i)) := by
  simp [Holds,sat,get,guardAt,cat,onStage]

theorem Realizes.prepend (h : Realizes M v C) (ha : Holds M v a) :
    Realizes M v (a::C) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  exact h b hb

theorem sound (d : Refute T C) (base : Base T M) (cover : Covers M) :
    ∀ v, ¬Realizes M v C := by
  induction d with
  | finite h _ ih =>
    obtain ⟨k,hk⟩ := h
    intro v hv
    obtain ⟨B,hB,w,hw⟩ := hk M (fun i _ => base i) v hv
    exact ih B hB w hw
  | split c _ ih =>
    intro v hv
    obtain ⟨n,hn⟩ : ∃ n, cat M (v c) → onStage M n (v c) := by
      by_cases h : cat M (v c)
      · obtain ⟨n,hn⟩ := cover _ h
        exact ⟨n,fun _ => hn⟩
      exact ⟨0,fun hc => (h hc).elim⟩
    exact ih n v (hv.prepend ((guard_iff M v n c).mpr hn))

end OMA.S_mo_456231

namespace OMA.S_mo_456231

variable {T : Theory} {C : Context}

theorem possible (h : ¬Refute T C) (k : ℕ) :
    ∃ M, Initial T M k ∧ ∃ v, Realizes M v C := by
  by_contra no
  apply h
  exact Refute.finite (L := []) ⟨k,fun M b v hv => (no ⟨M,b,v,hv⟩).elim⟩ (by simp)

theorem coverStep (h : ¬Refute T C) (c : ℕ) :
    ∃ n, ¬Refute T (guardAt n c :: C) := by
  by_contra! bad
  exact h (.split c bad)

theorem fresh (C : Context) (l : List ℕ) : ∃ k, k ∉ l ∧ ∀ a ∈ C, k ∉ a.2 := by
  obtain ⟨k,hk⟩ := (l ++ C.flatMap Prod.snd).finite_toSet.exists_notMem
  exact ⟨k,fun m => hk (List.mem_append_left _ m),fun a ha m =>
    hk (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,m⟩))⟩

def Filled (C : Context) (a : Fact) :=
  (Fm.neg (.some a.1),a.2) ∈ C ∨ ∃ k, (a.1,k :: a.2) ∈ C

theorem branch (p : Fm) (l : List ℕ) {k : ℕ} (hl : k ∉ l) (hc : ∀ a ∈ C, k ∉ a.2) :
    FiniteStep T C [[(.neg (.some p),l)] ++ C,[(p,k::l)] ++ C] := by
  refine ⟨0,?_⟩
  intro M _ v hv
  by_cases hex : ∃ x, sat M p (x :: l.map v)
  · obtain ⟨x,hx⟩ := hex
    let w := fun i => if i = k then x else v i
    have same : ∀ u : List ℕ, k ∉ u → u.map w = u.map v := by
      intro u hu
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ k := by rintro rfl; exact hu hi
      simp [w,ne]
    have hw : Realizes M w C := by
      intro a ha
      unfold Holds
      rw [same _ (hc a ha)]
      exact hv a ha
    refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,w,hw.prepend ?_⟩
    change sat M p (w k :: l.map w)
    rw [same _ hl,show w k = x by simp [w]]
    exact hx
  exact ⟨_,List.mem_cons_self,v,hv.prepend hex⟩

theorem chooseStep (h : ¬Refute T C) (a : Fact) :
    ∃ D, ¬Refute T D ∧ C ⊆ D ∧ Filled D a := by
  obtain ⟨p,l⟩ := a
  obtain ⟨k,hl,hc⟩ := fresh C l
  by_cases n : Refute T ((.neg (.some p),l) :: C)
  · refine ⟨(p,k::l)::C,?_,fun _ hi => List.mem_cons_of_mem _ hi,Or.inr ⟨k,List.mem_cons_self⟩⟩
    intro b
    apply h
    apply Refute.finite (branch p l hl hc)
    intro B hb
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact n
    exact b
  exact ⟨_,n,fun _ hi => List.mem_cons_of_mem _ hi,Or.inl List.mem_cons_self⟩

theorem schedule : ∃ e : ℕ → Fact, Function.Surjective e := by
  have ex : (Set.univ : Set Fact).Nonempty := ⟨(.eq 0 0,[]),trivial⟩
  obtain ⟨e,h⟩ := Set.countable_univ.exists_eq_range ex
  exact ⟨e,fun a => (show a ∈ Set.range e by rw [← h]; exact trivial)⟩

end OMA.S_mo_456231

namespace OMA.S_mo_456231

open Filter

variable {T : Theory} {C : Context}

structure Path (T : Theory) (C : Context) where
  list : ℕ → Context
  start : list 0 = C
  live : ∀ i, ¬Refute T (list i)
  inc : ∀ i, list i ⊆ list (i+1)
  levels : ∀ i, ∃ n, guardAt n i ∈ list (i+1)
  names : ∀ a, ∃ i, Filled (list i) a

theorem makePath (h : ¬Refute T C) : Nonempty (Path T C) := by
  obtain ⟨e,he⟩ := schedule
  let K := {D : Context // ¬Refute T D}
  have ex : ∀ i (D : K), ∃ B : K, D.val ⊆ B.val ∧
      (∃ n, guardAt n i ∈ B.val) ∧ Filled B.val (e i) := by
    intro i D
    obtain ⟨n,hn⟩ := coverStep D.property i
    obtain ⟨B,hb,sub,hf⟩ := chooseStep hn (e i)
    exact ⟨⟨B,hb⟩,fun _ ha => sub (List.mem_cons_of_mem _ ha),
      ⟨n,sub List.mem_cons_self⟩,hf⟩
  choose g sub hg hf using ex
  let a : ℕ → K := Nat.rec ⟨C,h⟩ g
  refine ⟨⟨fun n => (a n).val,rfl,fun n => (a n).property,
    fun n => sub n (a n),fun n => hg n (a n),?_⟩⟩
  intro b
  obtain ⟨i,rfl⟩ := he b
  exact ⟨i+1,hf i (a i)⟩

theorem Path.le (d : Path T C) {i j : ℕ} (h : i ≤ j) : d.list i ⊆ d.list j := by
  induction j,h using Nat.le_induction with
  | base => exact fun _ k => k
  | succ j _ ih => exact fun _ k => d.inc j (ih k)

structure Sample where
  M : ℕ → Model
  v : ∀ n, ℕ → (M n).D

noncomputable abbrev L : Ultrafilter ℕ := hyperfilter ℕ

def Coherent (s : Sample) :=
  ∀ (p : Fm) (l : List ℕ), ∃ c, ∀ᶠ n in L,
    sat (s.M n) (.some p) (l.map (s.v n)) →
      sat (s.M n) p ((c::l).map (s.v n))

def Located (s : Sample) :=
  ∀ c, ∃ k, ∀ᶠ n in L, cat (s.M n) (s.v n c) → onStage (s.M n) k (s.v n c)

theorem tailAt {p : ℕ → Prop} (i : ℕ) (h : ∀ n ≥ i, p n) : ∀ᶠ n in L, p n :=
  (eventually_atTop.mpr ⟨i,h⟩).filter_mono Nat.hyperfilter_le_atTop

theorem samples (h : ¬Refute T C) : ∃ s : Sample,
    (∀ n, Initial T (s.M n) n) ∧
    (∀ a ∈ C, ∀ᶠ n in L, Holds (s.M n) (s.v n) a) ∧ Coherent s ∧ Located s := by
  obtain ⟨d⟩ := makePath h
  choose M init v ok using fun n => possible (d.live n) n
  let s : Sample := ⟨M,v⟩
  have persist : ∀ i a, a ∈ d.list i → ∀ᶠ n in L, Holds (M n) (v n) a :=
    fun i a ha => tailAt i fun n hn => ok n a (d.le hn ha)
  refine ⟨s,init,fun a ha => persist 0 a (by rw [d.start]; exact ha),?_,?_⟩
  · intro p l
    obtain ⟨i,hi⟩ := d.names (p,l)
    rcases hi with no | ⟨c,hc⟩
    · exact ⟨0,(persist i _ no).mono (fun _ hn k => (hn k).elim)⟩
    exact ⟨c,(persist i _ hc).mono fun _ hw _ => hw⟩
  intro c
  obtain ⟨k,hk⟩ := d.levels c
  exact ⟨k,(persist (c+1) _ hk).mono (fun n ht => (guard_iff _ _ _ _).mp ht)⟩

end OMA.S_mo_456231

namespace OMA.S_mo_456231

open Filter

def namedDefault : Fact := (.eq 0 1,[0])

theorem reserve {T : Theory} {p : Fm} (h : ¬Proves T p) :
    ¬Refute T [namedDefault,(.neg p,[])] := by
  intro d
  apply h
  apply Refute.finite (L := [[namedDefault,(.neg p,[])]])
  · refine ⟨0,?_⟩
    intro M _ v hv
    refine ⟨_,List.mem_cons_self,(fun _ => M.d),?_⟩
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact rfl
    exact hv _ List.mem_cons_self
  intro b hb
  rw [List.mem_singleton.mp hb]
  exact d

def Named (s : Sample) := ∀ᶠ n in L, s.v n 0 = (s.M n).d

variable (s : Sample)

def sameName : Setoid ℕ where
  r x y := ∀ᶠ n in L, s.v n x = s.v n y
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,fun h k => (h.and k).mono fun _ e => e.1.trans e.2⟩

abbrev Domain := Quotient (sameName s)

def point (x : ℕ) : Domain s := Quotient.mk _ x

theorem pointEq (i j : ℕ) :
    point s i = point s j ↔ ∀ᶠ n in L, s.v n i = s.v n j := by
  exact ⟨Quotient.exact,fun h => Quotient.sound (s := sameName s) (a := i) (b := j) h⟩

theorem onto : Function.Surjective (point s) :=
  fun x => ⟨x.out,Quotient.out_eq x⟩

noncomputable abbrev limit : Model where
  D := Domain s
  d := point s 0
  rel r args := ∀ᶠ n in L, (s.M n).rel r (args.map (fun x => s.v n x.out))

theorem limitCountable : Countable (limit s).D := (onto s).countable

theorem compatibleArgs (l : List ℕ) :
    ∀ᶠ n in L, (l.map (point s)).map (fun x => s.v n x.out) = l.map (s.v n) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons i l ih =>
    have hi := (pointEq s (point s i).out i).mp (Quotient.out_eq (point s i))
    exact (hi.and ih).mono fun _ h => congrArg₂ List.cons h.1 h.2

theorem relAt (r : Label) (l : List ℕ) :
    (limit s).rel r (l.map (point s)) ↔ ∀ᶠ n in L, (s.M n).rel r (l.map (s.v n)) := by
  change (∀ᶠ n in L, (s.M n).rel r ((l.map (point s)).map (fun x => s.v n x.out))) ↔ _
  exact eventually_congr ((compatibleArgs s l).mono fun n h =>
    iff_of_eq (congrArg ((s.M n).rel r) h))

def atName (l : List ℕ) (i : ℕ) := l[i]?.getD 0

theorem getMap (M : Model) (f : ℕ → M.D) (h : f 0 = M.d) (l : List ℕ) (i : ℕ) :
    get M (l.map f) i = f (atName l i) := by
  simp only [get,atName,List.getElem?_map]
  cases l[i]? with
  | none => exact h.symm
  | some => rfl

theorem getLimit (l : List ℕ) (i : ℕ) :
    get (limit s) (l.map (point s)) i = point s (atName l i) :=
  getMap (limit s) (point s) rfl l i

theorem atomTransfer (named : Named s) (r : Label) (l t : List ℕ) :
    (limit s).rel r (t.map (get (limit s) (l.map (point s)))) ↔
      ∀ᶠ n in L, (s.M n).rel r (t.map (get (s.M n) (l.map (s.v n)))) := by
  have eq : t.map (get (limit s) (l.map (point s))) = (t.map (atName l)).map (point s) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => getLimit s l i
  rw [eq]
  refine (relAt s r (t.map (atName l))).trans ?_
  apply eventually_congr
  apply named.mono
  intro n hn
  have hh : (t.map (atName l)).map (s.v n) = t.map (get (s.M n) (l.map (s.v n))) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (getMap _ _ hn l i).symm
  exact iff_of_eq (congrArg ((s.M n).rel r) hh)

end OMA.S_mo_456231

namespace OMA.S_mo_456231

open Filter

variable {T : Theory} {s : Sample}

/-- The universe uses only the names. For existential quantification a
single name works on a tail whenever a witness is needed there. -/
theorem transfer (named : Named s) (coh : Coherent s) (p : Fm) (l : List ℕ) :
    sat (limit s) p (l.map (point s)) ↔
    ∀ᶠ n in L, sat (s.M n) p (l.map (s.v n)) := by
  induction p generalizing l with
  | eq i j =>
    simp only [sat]
    refine Iff.trans (b := point s (atName l i) = point s (atName l j))
      ⟨fun e => (getLimit s l i).symm.trans (e.trans (getLimit s l j)),
       fun e => (getLimit s l i).trans (e.trans (getLimit s l j).symm)⟩ ?_
    refine (pointEq s (atName l i) (atName l j)).trans ?_
    apply eventually_congr
    apply named.mono
    intro n hn
    rw [getMap _ _ hn l i,getMap _ _ hn l j]
  | atom r t => exact atomTransfer s named r l t
  | neg p ih => simp only [sat,ih,Ultrafilter.eventually_not]
  | both p q ih ik => simp only [sat,ih,ik,eventually_and]
  | some p ih =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,rfl⟩ := onto s x
      exact ((ih (i::l)).mp hx).mono fun n hn => ⟨s.v n i,hn⟩
    intro h
    obtain ⟨c,hc⟩ := coh p l
    exact ⟨point s c,(ih (c::l)).mpr ((hc.and h).mono fun _ k => k.1 k.2)⟩

theorem catPoint (s : Sample) (i : ℕ) :
    cat (limit s) (point s i) ↔ ∀ᶠ n in L, cat (s.M n) (s.v n i) :=
  relAt s .cat [i]

theorem stagePoint (s : Sample) (k i : ℕ) :
    onStage (limit s) k (point s i) ↔ ∀ᶠ n in L, onStage (s.M n) k (s.v n i) :=
  relAt s (.stage k) [i]

theorem fullBase (named : Named s) (coh : Coherent s) (init : ∀ n, Initial T (s.M n) n) :
    Base T (limit s) := by
  intro i
  have hi : ∀ᶠ n in L, sat (s.M n) (T i) [] ∧ Ladder (s.M n) i :=
    tailAt (i+1) (fun n hn => init n i hn)
  refine ⟨(transfer named coh (T i) []).mpr (hi.mono fun _ k => k.1),?_⟩
  intro x
  obtain ⟨c,rfl⟩ := onto s x
  intro hx
  have h := (hi.and ((stagePoint s i c).mp hx)).mono (fun _ k => k.1.2 _ k.2)
  exact ⟨(catPoint s c).mpr (h.mono fun _ v => v.1),
    (stagePoint s (i+1) c).mpr (h.mono fun _ v => v.2)⟩

theorem fullCover (loc : Located s) : Covers (limit s) := by
  intro x
  obtain ⟨c,rfl⟩ := onto s x
  intro hx
  obtain ⟨k,hk⟩ := loc c
  exact ⟨k,(stagePoint s k c).mpr
    ((hk.and ((catPoint s c).mp hx)).mono fun _ h => h.1 h.2)⟩

theorem counter {p : Fm} (h : ¬Proves T p) :
    ∃ M, Countable M.D ∧ Base T M ∧ Glue M ∧ ¬sat M p [] := by
  obtain ⟨s,init,hc,coh,loc⟩ := samples (reserve h)
  have named : Named s := hc namedDefault List.mem_cons_self
  have no : ∀ᶠ n in L, sat (s.M n) (.neg p) [] :=
    hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨limit s,limitCountable s,fullBase named coh init,(glue _).mpr (fullCover loc),
    (transfer named coh (.neg p) []).mpr no⟩

theorem exactTheory (T : Theory) (p : Fm) : Common T p ↔ Proves T p := by
  constructor
  · intro h
    by_contra no
    obtain ⟨M,_,base,g,k⟩ := counter no
    exact k (h M base g)
  intro h M base g
  by_contra no
  apply sound h base ((glue _).mp g) (fun _ => M.d)
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact no

end OMA.S_mo_456231

namespace OMA.S_mo_456231

variable {M : Model} {T : Theory}

theorem includeList {n : ℕ} (l : List (Carrier M)) (h : ∀ x ∈ l, onStage M n x.val) :
    ∃ u : List (PartAt M n), u.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨u,rfl⟩ := ih (fun _ k => h _ (List.mem_cons_of_mem _ k))
    exact ⟨⟨x,h _ List.mem_cons_self⟩::u,rfl⟩

theorem colimit (base : Base T M) : Glue M ↔ Colimit M := by
  constructor
  · intro h Y R f k
    obtain ⟨g,hg,unique⟩ := h Y f k.1
    refine ⟨g,⟨hg,?_⟩,fun u hu => unique u hu.1⟩
    intro r l hr
    obtain ⟨n,hn⟩ := finiteTuples base h l
    obtain ⟨u,rfl⟩ := includeList l hn
    have eq : (u.map Subtype.val).map g = u.map (f n) := by
      rw [List.map_map]
      exact List.map_congr_left (fun x _ => hg n x)
    rw [eq]
    apply k.2
    rw [List.map_map] at hr
    exact hr
  intro h Y f k
  obtain ⟨g,hg,unique⟩ := h Y (fun _ _ => True) f ⟨k,fun _ _ _ _ => trivial⟩
  exact ⟨g,hg.1,fun u hu => unique u ⟨hu,fun _ _ _ => trivial⟩⟩

theorem readPoint (h : cat M M.d) (l : List (Carrier M)) (i : ℕ) :
    get M (l.map Subtype.val) i = (pick M ⟨M.d,h⟩ l i).val := by
  simp only [get,pick,List.getElem?_map]
  cases l[i]? <;> rfl

theorem relativize (h : cat M M.d) (p : CatFm) (l : List (Carrier M)) :
    sat M (restrictToCat p) (l.map Subtype.val) ↔ inUnion M ⟨M.d,h⟩ p l := by
  induction p generalizing l with
  | eq i j =>
    simp only [restrictToCat,sat,inUnion,readPoint h]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | rel r args =>
    simp only [restrictToCat,sat,inUnion]
    exact iff_of_eq (congrArg (M.rel (.graph r))
      (List.map_congr_left fun i _ => readPoint h l i))
  | neg p ih => exact not_congr (ih l)
  | both p q ih ik => exact and_congr (ih l) (ik l)
  | some p ih =>
    constructor
    · rintro ⟨x,hx,t⟩
      exact ⟨⟨x,hx⟩,(ih (⟨x,hx⟩::l)).mp t⟩
    rintro ⟨x,t⟩
    exact ⟨x.val,x.property,(ih (x::l)).mpr t⟩

theorem categoryTheory (T : Theory) (p : CatFm) : UnionTheory T p ↔ Proves T (translate p) := by
  rw [← exactTheory]
  constructor
  · intro h M base g
    rintro ⟨hd,no⟩
    exact no ((relativize hd p []).mpr (h M base g hd))
  intro h M base g hd
  apply (relativize hd p []).mp
  by_contra no
  exact h M base g ⟨hd,no⟩

theorem live_iff (T : Theory) (C : Context) :
    ¬Refute T C ↔ ∃ F, C ∈ F ∧ Live T F := by
  constructor
  · intro h
    refine ⟨{B | ¬Refute T B},h,?_⟩
    intro B hb
    refine ⟨?_,coverStep hb⟩
    intro L step
    by_contra no
    apply hb
    apply Refute.finite step
    intro D hd
    by_contra k
    exact no ⟨D,hd,k⟩
  rintro ⟨F,hc,hf⟩ bad
  induction bad with
  | finite h _ ih =>
    obtain ⟨B,hB,k⟩ := (hf _ hc).1 _ h
    exact ih B hB k
  | split c _ ih =>
    obtain ⟨n,k⟩ := (hf _ hc).2 c
    exact ih n k

end OMA.S_mo_456231

open OMA.S_mo_456231

theorem OMA.solution : type_of% @OMA.S_mo_456231.main := by
  exact ⟨glue,fun _ _ h => finiteTuples h,exactTheory,fun _ _ h => colimit h,
    categoryTheory,live_iff,fun _ _ h => counter h⟩
