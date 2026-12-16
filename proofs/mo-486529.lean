import OMAStatements.S_mo_486529

namespace OMA.S_mo_486529

open Cardinal

variable {W : World} {I A : Type} {k : Cardinal}

theorem unionSize (inf : ℵ₀ ≤ k) {S T : Set A} (h : #S ≤ k) (g : #T ≤ k) :
    #(S ∪ T : Set A) ≤ k :=
  (mk_union_le _ _).trans ((add_le_add h g).trans (add_eq_self inf).le)

theorem insertSize (inf : ℵ₀ ≤ k) {S : Set A} (h : #S ≤ k) (x : A) :
    #(insert x S : Set A) ≤ k :=
  mk_insert_le.trans ((add_le_add h (one_le_aleph0.trans inf)).trans (add_eq_self inf).le)

theorem manySize [Nonempty I] (inf : ℵ₀ ≤ k) (hi : #I ≤ k)
    (f : I → Set A) (h : ∀ i, #(f i) ≤ k) : #(⋃ i, f i) ≤ k :=
  (mk_iUnion_le f).trans ((mul_le_mul' hi (ciSup_le h)).trans (mul_eq_self inf).le)

theorem prodSize (inf : ℵ₀ ≤ k) (hi : #I ≤ k) (ha : #A ≤ k) : #(I × A) ≤ k := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hi ha).trans (mul_eq_self inf).le

theorem space (W : World) : ∃ B : Set W.U, #B = W.k :=
  (Cardinal.le_mk_iff_exists_set (α := W.U) (c := W.k)).mp
    ((Order.le_succ W.k).trans W.large.le)

theorem fitList {l : List A} {S : Set A} (h : ∀ x ∈ l, x ∈ S) :
    ∃ v : List S, v.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨w,rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨⟨x,h x List.mem_cons_self⟩::w,rfl⟩

theorem gather [Nonempty I] (f : I → Set A)
    (dir : ∀ i j, ∃ k, f i ⊆ f k ∧ f j ⊆ f k)
    (l : List A) (h : ∀ x ∈ l, x ∈ ⋃ i, f i) : ∃ i, ∀ x ∈ l, x ∈ f i := by
  induction l with
  | nil =>
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨i,by simp⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h x List.mem_cons_self)
    obtain ⟨j,hj⟩ := ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy))
    obtain ⟨k,ik,jk⟩ := dir i j
    refine ⟨k,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hl
    · exact ik hi
    exact jk (hj y hl)

theorem elementaryUnion [Nonempty I] (f : I → Set W.U) (h : ∀ i, f i ∈ X W)
    (hi : #I ≤ W.k) (dir : ∀ i j, ∃ k, f i ⊆ f k ∧ f j ⊆ f k) : (⋃ i, f i) ∈ X W := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  refine ⟨le_antisymm (manySize W.inf hi f (fun j => (h j).1.le))
    ((h i).1.ge.trans (mk_le_mk_of_subset (Set.subset_iUnion f i))),?_⟩
  intro q l hl ex
  obtain ⟨j,hj⟩ := gather f dir l hl
  obtain ⟨y,hy,ey⟩ := (h j).2 q l hj ex
  exact ⟨y,Set.mem_iUnion.mpr ⟨j,hy⟩,ey⟩

/-- One pass through all tests on the current finite tuples. -/
theorem addWitnesses (S : Set W.U) (hs : #S ≤ W.k) :
    ∃ T : Set W.U, S ⊆ T ∧ #T ≤ W.k ∧
      ∀ q l, (∀ x ∈ l, x ∈ S) → (∃ x, Test W q l x) → ∃ x ∈ T, Test W q l x := by
  classical
  let pick := fun p : Query × List S =>
    if h : ∃ x, Test W p.1 (p.2.map Subtype.val) x then h.choose else W.pack ∅
  have hr : #(Set.range pick) ≤ W.k :=
    mk_range_le.trans (prodSize W.inf (mk_le_aleph0.trans W.inf)
      ((mk_list_le_max S).trans (max_le W.inf hs)))
  refine ⟨S ∪ Set.range pick,Set.subset_union_left,unionSize W.inf hs hr,?_⟩
  intro q l hl ex
  obtain ⟨v,rfl⟩ := fitList hl
  refine ⟨pick (q,v),Or.inr (Set.mem_range_self _),?_⟩
  simpa only [pick,dif_pos ex] using ex.choose_spec

/-- Downward Löwenheim–Skolem including any prescribed small set. -/
theorem extend (S : Set W.U) (hs : #S ≤ W.k) : ∃ M ∈ X W, S ⊆ M := by
  obtain ⟨B,hb⟩ := space W
  let T := {A : Set W.U // #A ≤ W.k}
  have ex : ∀ a : T, ∃ b : T, a.val ⊆ b.val ∧
      ∀ q l, (∀ x ∈ l, x ∈ a.val) → (∃ x, Test W q l x) → ∃ x ∈ b.val, Test W q l x := by
    intro a
    obtain ⟨b,hb,h,k⟩ := addWitnesses a.val a.property
    exact ⟨⟨b,h⟩,hb,k⟩
  choose g hg hk using ex
  let start : T := ⟨B ∪ S,unionSize W.inf hb.le hs⟩
  let F : ℕ → T := Nat.rec start (fun _ => g)
  let f := fun n => (F n).val
  have inc : Monotone f := monotone_nat_of_le_succ fun n => hg (F n)
  have h0 : B ∪ S ⊆ ⋃ n, f n := Set.subset_iUnion f 0
  refine ⟨⋃ n, f n,⟨le_antisymm
    (manySize W.inf (mk_le_aleph0.trans W.inf) f (fun n => (F n).property))
    (hb.ge.trans (mk_le_mk_of_subset (Set.subset_union_left.trans h0))),?_⟩,
    Set.subset_union_right.trans h0⟩
  intro q l hl e
  obtain ⟨n,hn⟩ := gather f
    (fun i j => ⟨max i j,inc (le_max_left _ _),inc (le_max_right _ _)⟩) l hl
  obtain ⟨x,hx,t⟩ := hk (F n) q l hn e
  exact ⟨x,Set.mem_iUnion.mpr ⟨n+1,hx⟩,t⟩

end OMA.S_mo_486529

namespace OMA.S_mo_486529

open Cardinal

variable {W : World} {M N A B : Set W.U} {x y : W.U}

theorem oneSmall (W : World) (x : W.U) : #({x} : Set W.U) ≤ W.k :=
  (mk_singleton _).le.trans (one_le_aleph0.trans W.inf)

theorem zeroSmall (W : World) : #(∅ : Set W.U) ≤ W.k :=
  mk_le_aleph0.trans W.inf

theorem modelsCover (W : World) (x : W.U) : ∃ M ∈ X W, x ∈ M := by
  obtain ⟨M,hm,h⟩ := extend (W := W) {x} (oneSmall W x)
  exact ⟨M,hm,h rfl⟩

theorem Elem.zero (h : Elem W M) : W.pack ∅ ∈ M := by
  obtain ⟨x,hx,e⟩ := h .empty [] (by simp) ⟨_,W.sets ∅ (zeroSmall W)⟩
  rw [show W.pack ∅ = x from W.ext ((W.sets _ (zeroSmall W)).trans (Eq.symm e))]
  exact hx

theorem Elem.adjoin (h : Elem W M) (hx : x ∈ M) (ha : W.pack A ∈ M) (sa : #A ≤ W.k) :
    W.pack (insert x A) ∈ M := by
  have key : W.el (W.pack (insert x A)) = insert x (W.el (W.pack A)) := by
    rw [W.sets _ sa,W.sets _ (insertSize W.inf sa x)]
  obtain ⟨b,hb,e⟩ := h .add [x,W.pack A] (by simp [hx,ha]) ⟨_,key⟩
  rw [show W.pack (insert x A) = b from W.ext (key.trans (Eq.symm e))]
  exact hb

theorem Elem.singleton (h : Elem W M) (hx : x ∈ M) : W.pack {x} ∈ M :=
  by simpa using h.adjoin hx h.zero (zeroSmall W)

theorem Elem.pair (h : Elem W M) (hx : x ∈ M) (hy : y ∈ M) : W.pair (x,y) ∈ M := by
  obtain ⟨v,hv,e⟩ := h .pair [x,y] (by simp [hx,hy]) ⟨_,rfl⟩
  exact (show v = W.pair (x,y) from e) ▸ hv

theorem Elem.left (h : Elem W M) (hxy : W.pair (x,y) ∈ M) : x ∈ M := by
  obtain ⟨v,hv,t,e⟩ := h .left [W.pair (x,y)] (by simp [hxy]) ⟨x,y,rfl⟩
  have eq : x = v := congrArg Prod.fst (W.pair.injective e)
  exact eq.symm ▸ hv

theorem Elem.right (h : Elem W M) (hxy : W.pair (x,y) ∈ M) : y ∈ M := by
  obtain ⟨v,hv,t,e⟩ := h .right [W.pair (x,y)] (by simp [hxy]) ⟨y,x,rfl⟩
  have eq : y = v := congrArg Prod.snd (W.pair.injective e)
  exact eq.symm ▸ hv

/-- The missing ordered pair prevents an elementary union of two
incomparable submodels. -/
theorem comparable (m : Elem W M) (n : Elem W N) (u : Elem W (M ∪ N)) :
    M ⊆ N ∨ N ⊆ M := by
  by_cases h : M ⊆ N
  · exact Or.inl h
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
  right
  intro y hy
  rcases u.pair (x := x) (y := y) (Or.inl hx) (Or.inr hy) with left | right
  · exact m.right left
  exact (hn (n.left right)).elim

theorem Elem.firstHistory (m : Elem W M) (h : W.pack A ∈ M) : one2 W A ∈ M :=
  m.singleton (m.pair m.zero h)

theorem existsMap (sb : #B = W.k) (sa : #A ≤ W.k) :
    ∃ g, Maps W g (W.pack B) (W.pack A) := by
  obtain ⟨e⟩ := (le_def A B).mp (sa.trans sb.ge)
  let F := fun i : A => W.pair ((e i).val,i.val)
  let G := Set.range F
  have sg : #G ≤ W.k := mk_range_le.trans sa
  refine ⟨W.pack G,?_⟩
  unfold Maps
  rw [W.sets _ sg,W.sets _ sb.le,W.sets _ sa]
  constructor
  · intro x hx
    exact ⟨_,(e ⟨x,hx⟩).property,⟨⟨x,hx⟩,rfl⟩⟩
  rintro y x z ⟨i,hi⟩ ⟨j,hj⟩
  have ax : (e i).val = y ∧ i.val = x := Prod.mk.inj (W.pair.injective hi)
  have az : (e j).val = y ∧ j.val = z := Prod.mk.inj (W.pair.injective hj)
  have eq : i = j := e.injective (Subtype.ext (ax.1.trans az.1.symm))
  exact ax.2.symm.trans ((congrArg Subtype.val eq).trans az.2)

/-- When B and all its elements belong to M, every small set in M
is a subset of M. The covering function itself is found in M. -/
theorem spread (m : Elem W M) (sb : #B = W.k) (hb : W.pack B ∈ M)
    (inc : B ⊆ M) (sa : #A ≤ W.k) (ha : W.pack A ∈ M) : A ⊆ M := by
  obtain ⟨g,hg,cov,funct⟩ := m .cover [W.pack B,W.pack A] (by simp [hb,ha])
    (existsMap (W := W) sb sa)
  intro x hx
  obtain ⟨y,hy,hxy⟩ := cov x (by rw [W.sets _ sa]; exact hx)
  have yin : y ∈ M := inc (by rw [W.sets _ sb.le] at hy; exact hy)
  obtain ⟨z,hz,t⟩ := m .lookup [g,y] (by simp [hg,yin]) ⟨x,hxy⟩
  exact (funct y z x t hxy) ▸ hz

end OMA.S_mo_486529

namespace OMA.S_mo_486529

open Cardinal

variable {W : World} {Z : Set (Set W.U)} {A B M : Set W.U}

theorem numerals (m : Elem W M) (n : ℕ) :
    num W n ∈ M ∧ #(W.el (num W n)) ≤ W.k := by
  induction n with
  | zero =>
    refine ⟨m.zero,?_⟩
    rw [num,W.sets _ (zeroSmall W)]
    exact zeroSmall W
  | succ n ih =>
    have he : W.pack (W.el (num W n)) = num W n := W.ext (W.sets _ ih.2)
    rw [num]
    exact ⟨m.adjoin ih.1 (by rw [he]; exact ih.1) ih.2,by
      rw [W.sets _ (insertSize W.inf ih.2 _)]
      exact insertSize W.inf ih.2 _⟩

theorem boundImage (W : World) (g : ℕ → W.U) (n : ℕ) : #(g '' Set.Iio n) ≤ W.k :=
  mk_image_le.trans ((mk_subtype_le _).trans (mk_le_aleph0.trans W.inf))

theorem finiteHistory (m : Elem W M) (f : ℕ → Set W.U) (n : ℕ)
    (h : ∀ i < n, W.pack (f i) ∈ M) : past W f n ∈ M := by
  induction n with
  | zero =>
    have hn : Set.Iio (0 : ℕ) = ∅ := by ext; simp
    rw [past,hn,Set.image_empty]
    exact m.zero
  | succ n ih =>
    have he : Set.Iio (n+1) = insert n (Set.Iio n) := by
      ext i
      simp only [Set.mem_Iio,Set.mem_insert_iff,Nat.lt_succ_iff]
      exact ⟨fun t => t.eq_or_lt,fun t => t.elim le_of_eq le_of_lt⟩
    rw [past,he,Set.image_insert_eq]
    exact m.adjoin (m.pair (numerals m n).1 (h _ (Nat.lt_succ_self _)))
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (boundImage W _ n)

/-- Element-cofinality is weaker than inclusion-cofinality. Derive the
inclusions needed for finite histories from the length-two case alone. -/
theorem inside (sub : Z ⊆ X W) (closed : ThreeLengths W Z)
    (ha : A ∈ Z) (hb : B ∈ Z) (mem : W.pack A ∈ B) : A ⊆ B := by
  have h := closed.1 A ha B hb ((sub hb).2.firstHistory mem)
  rcases comparable (sub ha).2 (sub hb).2 (sub h).2 with inc | inc
  · exact inc
  have bad : W.pack A ∈ W.el (W.pack A) := by
    rw [W.sets _ (sub ha).1.le]
    exact inc mem
  exact (W.wf.irrefl.irrefl _ bad).elim

theorem runFrom (sub : Z ⊆ X W) (cof : Cofinal W Z) (closed : ThreeLengths W Z)
    (a : Z) : ∃ f : ℕ → Set W.U, f 0 = a.val ∧ (∀ i, f i ∈ Z) ∧ FiniteSteps W f := by
  have ex : ∀ x : Z, ∃ y : Z, W.pack x.val ∈ y.val := by
    intro x
    obtain ⟨b,hb,le⟩ := cof _ (sub x.property)
    exact ⟨⟨b,hb⟩,le⟩
  choose g hg using ex
  let F : ℕ → Z := Nat.rec a (fun _ => g)
  let f := fun n => (F n).val
  have step : ∀ n, W.pack (f n) ∈ f (n+1) := fun n => hg (F n)
  have ok : ∀ n, f n ∈ Z := fun n => (F n).property
  have inc : Monotone f :=
    monotone_nat_of_le_succ fun n => inside sub closed (ok n) (ok (n+1)) (step n)
  refine ⟨f,rfl,ok,?_⟩
  intro n
  exact finiteHistory (sub (ok (n+1))).2 f _ fun i hi =>
    inc (Nat.succ_le_of_lt hi) (step i)

def Limits (W : World) (Z : Set (Set W.U)) :=
  {A | ∃ f : ℕ → Set W.U, (∀ n, f n ∈ Z) ∧ FiniteSteps W f ∧ A = ⋃ n, f n}

theorem limitSub (closed : ThreeLengths W Z) : Limits W Z ⊆ Z := by
  rintro _ ⟨f,h,k,rfl⟩
  exact (closed.2 f h k).1

theorem limitCofinal (sub : Z ⊆ X W) (cof : Cofinal W Z) (closed : ThreeLengths W Z) :
    Cofinal W (Limits W Z) := by
  intro M hm
  obtain ⟨a,ha,ma⟩ := cof M hm
  obtain ⟨f,hf,h,k⟩ := runFrom sub cof closed ⟨a,ha⟩
  exact ⟨⋃ n, f n,⟨f,h,k,rfl⟩,Set.mem_iUnion.mpr ⟨0,by rw [hf]; exact ma⟩⟩

/-- Since the index omega has no immediate predecessor, the term at
omega can be any other limit. This forces all the limits into a chain. -/
theorem limitChain (sub : Z ⊆ X W) (closed : ThreeLengths W Z)
    (ha : A ∈ Limits W Z) (hb : B ∈ Limits W Z) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨f,h,k,rfl⟩ := ha
  have b := limitSub closed hb
  exact comparable (sub (closed.2 f h k).1).2 (sub b).2 (sub ((closed.2 f h k).2 B b)).2

end OMA.S_mo_486529

namespace OMA.S_mo_486529

open Cardinal

variable {W : World} {Z : Set (Set W.U)}

theorem manyModels (W : World) : Order.succ W.k < #(X W) := by
  obtain ⟨M,hm,_⟩ := modelsCover W (W.pack ∅)
  let : Nonempty (X W) := ⟨⟨M,hm⟩⟩
  have he : (⋃ a : X W, a.val) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨N,hn,hx⟩ := modelsCover W x
    exact Set.mem_iUnion.mpr ⟨⟨N,hn⟩,hx⟩
  by_contra! bad
  have le := manySize (W.inf.trans (Order.le_succ _)) bad (fun a : X W => a.val)
    (fun a => a.property.1.le.trans (Order.le_succ _))
  rw [he,mk_univ] at le
  exact (not_le.mpr W.large) le

theorem modelInjection (W : World) : Function.Injective (fun a : X W => W.pack a.val) := by
  intro a b h
  apply Subtype.ext
  have k : W.el (W.pack a.val) = W.el (W.pack b.val) := congrArg W.el h
  rw [W.sets _ a.property.1.le,W.sets _ b.property.1.le] at k
  exact k

/-- Cover kappa-plus many model codes by members of the chain. Use
one more code outside their union. Its covering member has to contain
all of the first kappa-plus codes, impossible at size kappa. -/
theorem noChain (sub : Z ⊆ X W) (cof : Cofinal W Z)
    (lin : ∀ A ∈ Z, ∀ B ∈ Z, A ⊆ B ∨ B ⊆ A) : False := by
  obtain ⟨S,hs⟩ := (le_mk_iff_exists_set (α := X W)).mp (manyModels W).le
  let f := fun a : X W => W.pack a.val
  have inj : Function.Injective f := modelInjection W
  choose cover hc hn using fun a : X W => cof _ a.property
  let U := fun i : S => cover i.val
  let : Nonempty S := by
    by_contra! no
    have z : #S = 0 := mk_eq_zero_iff.mpr no
    exact (succ_pos W.k).ne' (hs.symm.trans z)
  have small := manySize (W.inf.trans (Order.le_succ _)) hs.le U
    (fun i => (sub (hc i.val)).1.le.trans (Order.le_succ _))
  obtain ⟨a,ha⟩ : ∃ a, f a ∉ ⋃ i, U i := by
    by_contra! bad
    have le := mk_le_mk_of_subset (Set.range_subset_iff.mpr bad)
    rw [mk_range_eq f inj] at le
    exact (not_le.mpr (manyModels W)) (le.trans small)
  have all : Set.range (fun i : S => f i.val) ⊆ cover a := by
    rintro _ ⟨i,rfl⟩
    rcases lin _ (hc i.val) _ (hc a) with h | h
    · exact h (hn _)
    exact (ha (Set.mem_iUnion.mpr ⟨i,h (hn _)⟩)).elim
  have le := mk_le_mk_of_subset all
  rw [mk_range_eq _ (show Function.Injective (fun i : S => f i.val) from
    fun _ _ eq => Subtype.ext (inj eq)),hs,(sub (hc a)).1] at le
  exact (not_le.mpr (Order.lt_succ W.k)) le

theorem impossible (W : World) : ¬∃ Z ⊆ X W, Cofinal W Z ∧ ThreeLengths W Z := by
  rintro ⟨Z,sub,cof,closed⟩
  exact noChain ((limitSub closed).trans sub) (limitCofinal sub cof closed)
    (fun _ ha _ hb => limitChain sub closed ha hb)

end OMA.S_mo_486529

namespace OMA.S_mo_486529

open Cardinal

variable {W : World} {I : Type} [LinearOrder I]

theorem hasNext [WellFoundedLT I] [NoMaxOrder I] (i : I) :
    ∃ j, i < j ∧ Pred j := by
  obtain ⟨j,hj,h⟩ := wellFounded_lt.has_min (Set.Ioi i) (exists_gt i)
  exact ⟨j,hj,i,hj,fun k hk => le_of_not_gt fun ik => h k ik hk⟩

def Rich (W : World) (B : Set W.U) :=
  {M ∈ X W | W.pack B ∈ M ∧ B ⊆ M}

theorem richCofinal {B : Set W.U} (sb : #B = W.k) : Cofinal W (Rich W B) := by
  intro M _
  have small := insertSize W.inf (insertSize W.inf sb.le (W.pack B)) (W.pack M)
  obtain ⟨N,hn,h⟩ := extend _ small
  exact ⟨N,⟨hn,h (Or.inr (Or.inl rfl)),fun _ hx => h (Or.inr (Or.inr hx))⟩,h (Or.inl rfl)⟩

theorem prior {B : Set W.U} (sb : #B = W.k) (si : #I ≤ W.k)
    {nu : I → W.U} {f : I → Set W.U} (ok : ∀ i, f i ∈ Rich W B)
    (run : Run W nu f) {j : I} (hj : Pred j) :
    ∀ i < j, f i ⊆ f j := by
  let a := fun i => W.pair (nu i,W.pack (f i))
  have sz : #(a '' Set.Iio j) ≤ W.k := mk_image_le.trans ((mk_subtype_le _).trans si)
  obtain ⟨⟨_,m⟩,hb,inc⟩ := ok j
  have sub := spread m sb hb inc sz (run j hj)
  intro i hi
  have pair : W.pair (nu i,W.pack (f i)) ∈ f j := sub (Set.mem_image_of_mem a hi)
  exact spread m sb hb inc (ok i).1.1.le (m.right pair)

/-- There is a later successor above any two indices in a nonzero
limit domain. Its history puts both earlier models inside it as subsets. -/
theorem richClosed {B : Set W.U} (sb : #B = W.k) : LimitClosed W (Rich W B) := by
  intro J _ _ _ _ sj nu f ok run
  have dir : ∀ i j, ∃ k, f i ⊆ f k ∧ f j ⊆ f k := by
    intro i j
    obtain ⟨k,hk,pk⟩ := hasNext (max i j)
    have h := prior sb sj ok run pk
    exact ⟨k,h i (lt_of_le_of_lt (le_max_left _ _) hk),
      h j (lt_of_le_of_lt (le_max_right _ _) hk)⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty J)
  exact ⟨elementaryUnion f (fun j => (ok j).1) sj dir,
    Set.mem_iUnion.mpr ⟨i,(ok i).2.1⟩,(ok i).2.2.trans (Set.subset_iUnion f i)⟩

theorem positive (W : World) : ∃ Z ⊆ X W, Cofinal W Z ∧ LimitClosed W Z := by
  obtain ⟨B,hb⟩ := space W
  exact ⟨Rich W B,fun _ h => h.1,richCofinal hb,richClosed hb⟩

end OMA.S_mo_486529

namespace OMA.S_mo_486529

variable {W : World} {J : Type} [LinearOrder J] [WellFoundedLT J]

/-- Build an eligible long sequence taking any prescribed value at
every index without an immediate predecessor. -/
theorem fillLimits (nu : J → W.U) {A : Set W.U} (ha : A ∈ X W) :
    ∃ f, (∀ i, f i ∈ X W) ∧ Run W nu f ∧ ∀ i, ¬Pred i → f i = A := by
  classical
  choose pick ok inc using modelsCover W
  let g := fun (i : J) (r : ∀ j, j < i → Set W.U) =>
    if Pred i then pick (history W nu (fun j => if h : j < i then r j h else A) i) else A
  let f : J → Set W.U := wellFounded_lt.fix (C := fun _ => Set W.U) g
  have eq : ∀ i, f i = if Pred i then pick (history W nu f i) else A := by
    intro i
    have e : f i = g i (fun j _ => f j) :=
      wellFounded_lt.fix_eq (C := fun _ => Set W.U) g i
    have he : history W nu (fun j => if _ : j < i then f j else A) i = history W nu f i := by
      unfold history
      congr 1
      apply Set.image_congr
      intro j hj
      simp [show j < i from hj]
    exact e.trans (by simp only [g,he])
  refine ⟨f,?_,?_,?_⟩
  · intro i
    rw [eq]
    split
    · exact ok _
    · exact ha
  · intro i h
    rw [eq i,if_pos h]
    exact inc _
  intro i h
  rw [eq i,if_neg h]

theorem clubLimit [Nonempty J] (reg : ∀ f : ℕ → J, ∃ b, ∀ n, f n ≤ b)
    {C : Set J} (hc : Club C) : ∃ i ∈ C, ¬Pred i := by
  obtain ⟨z⟩ := (inferInstance : Nonempty J)
  choose g hg up using hc.1
  let f : ℕ → J := Nat.rec (g z) (fun _ => g)
  have inc : StrictMono f := strictMono_nat_of_lt_succ fun n => up (f n)
  have ok : ∀ n, f n ∈ C
    | 0 => hg z
    | n+1 => hg (f n)
  obtain ⟨b,hb⟩ := reg f
  obtain ⟨a,ha,mi⟩ := wellFounded_lt.has_min {x | ∀ n, f n ≤ x} ⟨b,hb⟩
  have lt : ∀ n, f n < a := fun n =>
    lt_of_lt_of_le (inc (Nat.lt_succ_self n)) (ha n.succ)
  have co : ∀ j < a, ∃ n, j < f n := by
    intro j hj
    by_contra! bad
    exact mi j bad hj
  refine ⟨a,hc.2 a ⟨_,lt 0⟩ ?_,?_⟩
  · intro j hj
    obtain ⟨n,hn⟩ := co j hj
    exact ⟨_,ok n,hn,lt n⟩
  rintro ⟨j,hj,h⟩
  obtain ⟨n,hn⟩ := co j hj
  exact (not_lt.mpr (h _ (lt n))) hn

theorem whole [Nonempty J] (reg : ∀ f : ℕ → J, ∃ b, ∀ n, f n ≤ b)
    {nu : J → W.U} {Y : Set (Set W.U)} (sub : Y ⊆ X W) (h : Long W nu Y) :
    Y = X W := by
  apply Set.Subset.antisymm sub
  intro A ha
  obtain ⟨f,hf,run,fixed⟩ := fillLimits nu ha
  obtain ⟨C,hc,hY⟩ := h f hf run
  obtain ⟨i,hi,k⟩ := clubLimit reg hc
  rw [← fixed i k]
  exact hY i hi

omit [WellFoundedLT J] in
theorem allLong [NoMaxOrder J] (W : World) (nu : J → W.U) : Long W nu (X W) := by
  intro f ok _
  refine ⟨Set.univ,⟨?_,fun _ _ _ => trivial⟩,fun i _ => ok i⟩
  intro i
  obtain ⟨j,hj⟩ := exists_gt i
  exact ⟨j,trivial,hj⟩

end OMA.S_mo_486529

open OMA.S_mo_486529

theorem OMA.solution : type_of% @OMA.S_mo_486529.main := by
  intro W
  refine ⟨impossible W,?_⟩
  intro J _ _ _ _ _ _ reg nu
  refine ⟨allLong W nu,?_⟩
  intro Y sub h
  have eq := whole reg sub h
  exact ⟨eq,by rw [eq]; exact positive W⟩
