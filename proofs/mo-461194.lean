import OMAStatements.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set

theorem sizeW : #W = ℵ₁ := mk_ord_toType _
theorem sizeBig : #Big = succ (2 ^ ℵ₁) := mk_ord_toType _
theorem large : ℵ₁ < #Big := sizeBig.symm ▸ ((cantor ℵ₁).trans (lt_succ _))

theorem regular {c : Cardinal.{0}} (h : c.IsRegular) : IsRegularCardinalOrder c.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, h.cof_ord]⟩

scoped instance : IsRegularCardinalOrder W := regular isRegular_aleph_one
scoped instance : IsRegularCardinalOrder Big :=
  regular (isRegular_succ (aleph0_lt_aleph_one.trans (cantor _)).le)

theorem ne_ord {A : Type} (h : ℵ₀ < #A) : Nonempty A :=
  Cardinal.mk_ne_zero_iff.mp (aleph0_pos.trans h).ne'

scoped instance : Nonempty W := ne_ord (sizeW.symm ▸ aleph0_lt_aleph_one)
scoped instance : Nonempty Big := ne_ord (aleph0_lt_aleph_one.trans large)

theorem no_last {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    (h : ℵ₀ < #A) : NoMaxOrder A := by
  constructor
  intro a
  by_contra! last
  have eq := (cof_eq_one_iff (α := A)).mpr ⟨a, last⟩
  rw [cof_eq_cardinalMk] at eq
  exact (one_lt_aleph0.trans h).ne eq.symm

scoped instance : NoMaxOrder W := no_last (sizeW.symm ▸ aleph0_lt_aleph_one)
scoped instance : NoMaxOrder Big := no_last (aleph0_lt_aleph_one.trans large)

theorem count_past (i : W) : (Iio i).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  exact (mk_Iio_lt i ord_cardinalMk).trans_eq sizeW

theorem earlier (i : Big) : #(Iio i) ≤ 2 ^ ℵ₁ := by
  rw [← lt_succ_iff]
  exact (mk_Iio_lt i ord_cardinalMk).trans_eq sizeBig

theorem bound {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    {s : Set A} (h : #s < #A) : ∃ a, ∀ x ∈ s, x < a :=
  not_isCofinal_iff.mp fun hc => h.not_ge (cof_eq_cardinalMk.symm.trans_le (cof_le hc))

theorem bound_fn {A I : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    (h : #I < #A) (f : I → A) : ∃ a, ∀ i, f i < a := by
  obtain ⟨a,ha⟩ := bound (s := range f) (mk_range_le.trans_lt h)
  exact ⟨a,fun i => ha _ ⟨i,rfl⟩⟩

theorem bounded {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
    {s : Set A} (h : #s < #A) : BddAbove s := by
  obtain ⟨a,ha⟩ := bound h
  exact ⟨a,fun _ hx => (ha _ hx).le⟩

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


theorem closure_club {A : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]
    [NoMaxOrder A] [IsRegularCardinalOrder A]
    (unc : ℵ₀ < #A) (f : A → A) (base : A) :
    IsClub {d | base < d ∧ IsSuccLimit d ∧ ∀ x < d, f x < d} := by
  refine ⟨?_, ?_⟩
  · intro s sub ne _ d lub
    by_cases h : d ∈ s
    · exact sub h
    obtain ⟨b, hb⟩ := ne
    refine ⟨(sub hb).1.trans_le (lub.1 hb), lub.isSuccLimit_of_notMem ⟨_,hb⟩ h, ?_⟩
    intro x hx
    obtain ⟨a, ha, lt, le⟩ := lub.exists_between hx
    exact ((sub ha).2.2 x lt).trans_le le
  intro p
  have upward (a : A) : ∃ b : A, a < b ∧ ∀ x ≤ a, f x < b := by
    obtain ⟨t,ht⟩ := exists_gt a
    obtain ⟨m,hm⟩ := bound (s := f '' Iio t)
      (mk_image_le.trans_lt (mk_Iio_lt t ord_cardinalMk))
    exact ⟨max t m, ht.trans_le (le_max_left ..), fun x hx =>
      (hm _ ⟨x,hx.trans_lt ht,rfl⟩).trans_le (le_max_right ..)⟩
  choose step inc jumps using upward
  let a : ℕ → A := Nat.rec (max p base) fun _ x => step x
  have lt (n : ℕ) : a n < a (n+1) := inc (a n)
  let _ := WellFoundedLT.toOrderBot A
  let _ := WellFoundedLT.conditionallyCompleteLinearOrderBot A
  have lub := isLUB_ciSup (f := a) (bounded (mk_range_le.trans_lt (mk_le_aleph0.trans_lt unc)))
  have strict (n : ℕ) : a n < ⨆ i, a i := (lt n).trans_le (lub.1 ⟨n+1,rfl⟩)
  have limit := lub.isSuccLimit_of_notMem (range_nonempty _)
    (by rintro ⟨n,hn⟩; exact (strict n).ne hn)
  refine ⟨_, ⟨(le_max_right p base).trans_lt (strict 0), limit, ?_⟩,
    (le_max_left p base).trans (strict 0).le⟩
  intro x hx
  obtain ⟨_,⟨n,rfl⟩,ltx,_⟩ := lub.exists_between hx
  exact (jumps _ x ltx.le).trans (strict (n+1))

theorem into_Big : Nonempty (W <i Big) := by
  change Ordinal.type (α := W) LT.lt < Ordinal.type (α := Big) LT.lt
  rw [← ord_cardinalMk, ← ord_cardinalMk, ord_lt_ord, sizeW]
  exact large

def Ladder (d : Big) (c : W → Big) :=
  IsNormal c ∧ (∀ i, c i < d) ∧ ∀ x < d, ∃ i, x < c i

/-- Stationarity tested against closure points of a single arbitrary function. -/
def Rich (s : Set Big) :=
  ∀ f : Big → Big, ∃ d ∈ s, (Iio d).Nonempty ∧ ∀ x < d, f x < d

theorem ladders : Rich {d | ∃ c, Ladder d c} := by
  intro f
  obtain ⟨p⟩ := into_Big
  obtain ⟨base⟩ := (inferInstance : Nonempty Big)
  let S := {d | base < d ∧ IsSuccLimit d ∧ ∀ x < d, f x < d}
  have clu : IsClub S := closure_club (aleph0_lt_aleph_one.trans large) f base
  let c : W → Big := (Subtype.val ∘ enum S clu.isCofinal) ∘ p
  have norm : IsNormal c := clu.isNormal_enum.comp p.isNormal
  let _ := WellFoundedLT.toOrderBot Big
  let _ := WellFoundedLT.conditionallyCompleteLinearOrderBot Big
  have lub := isLUB_ciSup (f := c) (bounded (mk_range_le.trans_lt (sizeW.trans_lt large)))
  have upper (i : W) : c i < ⨆ j, c j := by
    obtain ⟨j, hj⟩ := exists_gt i
    exact (norm.strictMono hj).trans_le (lub.1 ⟨_,rfl⟩)
  have ok := clu.isLUB_mem (by rintro _ ⟨i,rfl⟩; exact (enum S clu.isCofinal (p i)).property)
    (range_nonempty _) lub
  refine ⟨_, ⟨c,norm,upper,?_⟩,ok.2.1.nonempty_Iio, ok.2.2⟩
  intro x hx
  obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := lub.exists_between hx
  exact ⟨i,hi⟩

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


variable {T : Set Big}

/-- Avoid a small family of nonstationary sets simultaneously. -/
theorem Rich.avoid (ht : Rich T) {I : Type} (small : #I < #Big) (f : I → Set Big)
    (bad : ∀ i, ¬ Rich (f i)) (b : Big) : ∃ d ∈ T, b < d ∧ ∀ i, d ∉ f i := by
  have miss (i : I) : ∃ g : Big → Big, ∀ d ∈ f i, (Iio d).Nonempty →
      ¬ ∀ x < d, g x < d := by
    by_contra! h
    exact bad i h
  choose g hg using miss
  choose u hu using fun x : Big => bound_fn small (fun i => g i x)
  obtain ⟨d,hd,ne,closed⟩ := ht (fun x => max b (u x))
  obtain ⟨a, ha⟩ := ne
  refine ⟨d,hd,(le_max_left ..).trans_lt (closed a ha), ?_⟩
  intro i hi
  exact hg i d hi ⟨_,ha⟩ fun x hx =>
    (hu x i).trans ((le_max_right ..).trans_lt (closed x hx))

theorem thin (ht : Rich T) {I : Type} (small : #I < #Big) (g : Big → I) :
    ∃ b, Rich {d ∈ T | g d = b} := by
  by_contra! bad
  obtain ⟨base⟩ := (inferInstance : Nonempty Big)
  obtain ⟨d,hd,_,miss⟩ := ht.avoid small (fun i => {d ∈ T | g d = i}) bad base
  exact miss (g d) ⟨hd,rfl⟩

theorem diagonal (g : Big → Big → Big) (y : Big) :
    ∃ a, ∀ t ≤ y, ∀ x ≤ y, g t x < a := by
  obtain ⟨z,hz⟩ := exists_gt y
  have small := mk_Iio_lt z ord_cardinalMk
  have pair : #(Iio z × Iio z) < #Big := by
    rw [mk_prod, lift_id]
    exact mul_lt_of_lt (aleph0_lt_aleph_one.trans large).le small small
  obtain ⟨a,ha⟩ := bound_fn pair (fun p => g p.1 p.2)
  exact ⟨a, fun t ht x hx => ha (⟨t,ht.trans_lt hz⟩, ⟨x,hx.trans_lt hz⟩)⟩

theorem pressing (ht : Rich T) (g : Big → Big) (reg : ∀ d ∈ T, g d < d) :
    ∃ b, Rich {d ∈ T | g d = b} := by
  by_contra! bad
  have miss (i : Big) : ∃ f : Big → Big, ∀ d ∈ T, g d = i → (Iio d).Nonempty →
      ¬ ∀ x < d, f x < d := by
    by_contra! h
    apply bad i
    intro f
    obtain ⟨d,hd,hi,p⟩ := h f
    exact ⟨d,⟨hd,hi⟩,p⟩
  choose f hf using miss
  choose u hu using diagonal f
  obtain ⟨d,hd,ne,closed⟩ := ht u
  apply hf (g d) d hd rfl ne
  intro x hx
  exact (hu _ _ (le_max_left ..) x (le_max_right ..)).trans (closed _ (max_lt (reg d hd) hx))

theorem split_rows {c : Big → W → Big} (ht : Rich T) (hc : ∀ d ∈ T, Ladder d (c d)) :
    ∃ i a b, a ≠ b ∧ Rich {d ∈ T | c d i = a} ∧ Rich {d ∈ T | c d i = b} := by
  by_contra! no
  choose v hv using fun i : W => pressing ht (fun d => c d i) (fun d hd => (hc d hd).2.1 i)
  have bad (i) : ¬ Rich {d ∈ T | c d i ≠ v i} := by
    intro hr
    obtain ⟨b,hb⟩ := pressing hr (fun d => c d i) (fun d hd => (hc d hd.1).2.1 i)
    have ne : v i ≠ b := by
      obtain ⟨d,⟨⟨_,hne⟩,he⟩,_⟩ := hb id
      exact fun e => hne (he.trans e.symm)
    exact no i _ _ ne (hv i) (fun f => by
      obtain ⟨d,⟨⟨hd,_⟩,eq⟩,p⟩ := hb f
      exact ⟨d,⟨hd,eq⟩,p⟩)
  have all (base : Big) : ∃ d ∈ T, base < d ∧ ∀ i, c d i = v i := by
    obtain ⟨d,hd,lt,avoid⟩ := ht.avoid (sizeW.trans_lt large)
      (fun i => {d ∈ T | c d i ≠ v i}) bad base
    exact ⟨d,hd,lt,fun i => by_contra fun h => avoid i ⟨hd,h⟩⟩
  obtain ⟨base⟩ := (inferInstance : Nonempty Big)
  obtain ⟨d,hd,_,ed⟩ := all base
  obtain ⟨e,he,lt,ee⟩ := all d
  obtain ⟨i,hi⟩ := (hc e he).2.2 _ lt
  rw [ee, ← ed] at hi
  exact hi.not_ge ((hc d hd).2.1 i).le

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


variable {e : Big → Big → Set W} {d : Big} {c : W → Big} {A : Set (Set W)}


def Labels (e : Big → Big → Set W) := ∀ b, InjOn (e b) (Iio b)

theorem labeling : ∃ e, Labels e := by
  classical
  have small (b : Big) : Nonempty (Iio b ↪ Set W) := by
    rw [← le_def, mk_set, sizeW]
    exact earlier b
  let m := fun b => (small b).some
  refine ⟨fun b x => if h : x ∈ Iio b then m b ⟨x,h⟩ else ∅, ?_⟩
  intro b x hx y hy same
  simp only [dif_pos hx, dif_pos hy] at same
  exact congrArg Subtype.val ((m b).injective same)

/-- The ordinals below b selected by the pool A of labels. -/
def selected (e : Big → Big → Set W) (A : Set (Set W)) (b : Big) :=
  {x | x < b ∧ e b x ∈ A}

theorem selected_small (he : Labels e) (small : #A ≤ ℵ₁) (b : Big) :
    #(selected e A b) ≤ ℵ₁ := by
  have sub : selected e A b ⊆ Iio b := fun _ h => h.1
  have image : e b '' selected e A b ⊆ A := by rintro _ ⟨_,h,rfl⟩; exact h.2
  rw [← mk_image_eq_of_injOn (e b) _ ((he b).mono sub)]
  exact (mk_le_mk_of_subset image).trans small

theorem small_family {I X : Type} (ci : #I ≤ ℵ₁) {g : I → Set X} (h : ∀ i, #(g i) ≤ ℵ₁) :
    #(⋃ i, g i) ≤ ℵ₁ :=
  (mk_iUnion_le _).trans (mul_le_of_le aleph0_lt_aleph_one.le ci (ciSup_le' h))

theorem small_pair {X : Type} {s t : Set X} (h : #s ≤ ℵ₁) (k : #t ≤ ℵ₁) :
    #↥(s ∪ t) ≤ ℵ₁ :=
  (mk_union_le _ _).trans (add_le_of_le aleph0_lt_aleph_one.le h k)

/-- Include the translations of all currently selected labels in both directions. -/
def expand (e : Big → Big → Set W) (d : Big) (c : W → Big) (A : Set (Set W)) :=
  A ∪ ⋃ i, (e (c i) '' selected e A d ∪ e d '' selected e A (c i))

theorem expand_small (he : Labels e) (small : #A ≤ ℵ₁) (d : Big) (c : W → Big) :
    #(expand e d c A) ≤ ℵ₁ :=
  small_pair small (small_family sizeW.le fun i =>
    small_pair (mk_image_le.trans (selected_small he small d))
      (mk_image_le.trans (selected_small he small (c i))))

def Fits (e : Big → Big → Set W) (A : Set (Set W)) (d : Big) (c : W → Big) :=
  ∀ i, c i ∈ selected e A d ∧ selected e A (c i) = selected e A d ∩ Iio (c i)

theorem pool (he : Labels e) (hc : Ladder d c) :
    ∃ A : Set (Set W), #A ≤ ℵ₁ ∧ A.Nonempty ∧ Fits e A d c := by
  let P : ℕ → Set (Set W) := Nat.rec (range (e d ∘ c)) fun _ => expand e d c
  have sm (n : ℕ) : #↥(P n) ≤ ℵ₁ := by
    induction n with
    | zero => exact mk_range_le.trans sizeW.le
    | succ n ih => exact expand_small he ih _ _
  let B := ⋃ n, P n
  have start (i : W) : e d (c i) ∈ B := mem_iUnion.mpr ⟨0,show _ ∈ range (e d ∘ c) from ⟨i,rfl⟩⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty W)
  refine ⟨B,small_family (mk_le_aleph0.trans aleph0_lt_aleph_one.le) sm, ⟨_,start i₀⟩, ?_⟩
  intro i
  refine ⟨⟨hc.2.1 i, start i⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨lt,h⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    refine ⟨⟨lt.trans (hc.2.1 i), mem_iUnion.mpr ⟨n+1,?_⟩⟩,lt⟩
    exact Or.inr (mem_iUnion.mpr ⟨i, Or.inr ⟨x,⟨lt,hn⟩,rfl⟩⟩)
  · rintro ⟨⟨xd,h⟩,lt⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    refine ⟨lt,mem_iUnion.mpr ⟨n+1,?_⟩⟩
    exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨x,⟨xd,hn⟩,rfl⟩⟩)

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


variable {e : Big → Big → Set W} {d : Big} {c : W → Big} {A : Set (Set W)}


theorem list_pool (sm : #A ≤ ℵ₁) (ne : A.Nonempty) : ∃ f : W → Set W, range f = A := by
  let _ := ne.to_subtype
  obtain ⟨p⟩ := (le_def A W).mp (sm.trans_eq sizeW.symm)
  refine ⟨fun i => (Function.invFun p i).val, ?_⟩
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact (Function.invFun p i).property
  · intro ha
    refine ⟨p ⟨a,ha⟩, ?_⟩
    change (Function.invFun p (p ⟨a,ha⟩)).val = a
    rw [Function.leftInverse_invFun p.injective _]

abbrev Digit : Type := (2 ^ ℵ₁ : Cardinal.{0}).ord.ToType

theorem few_lists : #(W → Set W) < #Big := by
  rw [← power_def, mk_set, sizeW, ← power_mul, mul_eq_self aleph0_lt_aleph_one.le, sizeBig]
  exact lt_succ _

theorem few_patterns : #(W → Digit) < #Big := by
  rw [← power_def, mk_ord_toType, sizeW, ← power_mul, mul_eq_self aleph0_lt_aleph_one.le, sizeBig]
  exact lt_succ _

noncomputable def otp (S : Set Big) : Ordinal.{0} := Ordinal.type (α := S) LT.lt

theorem encode_rank (he : Labels e) (sm : #A ≤ ℵ₁) :
    ∃ r : Big → Digit, ∀ a b, r a = r b → otp (selected e A a) = otp (selected e A b) := by
  have lt (a : Big) : otp (selected e A a) < Ordinal.type (α := Digit) LT.lt := by
    rw [Ordinal.type_toType, lt_ord, otp, Ordinal.card_type]
    exact (selected_small he sm a).trans_lt (cantor _)
  refine ⟨fun a => Ordinal.enum (α := Digit) LT.lt ⟨otp (selected e A a),lt a⟩, ?_⟩
  intro a b eq
  exact congrArg Subtype.val ((Ordinal.enum (α := Digit) LT.lt).injective eq)

theorem initial_lt (S : Set Big) {x y : Big} (hx : x ∈ S) (hxy : x < y) :
    otp (S ∩ Iio x) < otp (S ∩ Iio y) := by
  let q : (↥(S ∩ Iio x)) ↪ (↥(S ∩ Iio y)) :=
    ⟨fun a => ⟨a, a.property.1, lt_trans a.property.2 hxy⟩,
     fun _ _ eq => Subtype.ext (congrArg (fun z : ↥(S ∩ Iio y) => z.val) eq)⟩
  let m : ↥(S ∩ Iio y) := ⟨x,hx,hxy⟩
  change Nonempty ((↥(S ∩ Iio x)) <i (↥(S ∩ Iio y)))
  refine ⟨⟨⟨q, Iff.rfl⟩, m, ?_⟩⟩
  intro b
  constructor
  · rintro ⟨a,rfl⟩
    exact a.property.2
  · intro hb
    exact ⟨⟨b, b.property.1,hb⟩,rfl⟩

theorem initial_eq (S : Set Big) {x y : Big} (hx : x ∈ S) (hy : y ∈ S)
    (eq : otp (S ∩ Iio x) = otp (S ∩ Iio y)) : x = y :=
  le_antisymm (le_of_not_gt fun h => (initial_lt S hy h).ne eq.symm)
    (le_of_not_gt fun h => (initial_lt S hx h).ne eq)

theorem earlier_slice (hc : Ladder d c) (fits : Fits e A d c) {i j : W} (h : i < j) :
    c i ∈ selected e A (c j) ∧
    selected e A (c i) = selected e A (c j) ∩ Iio (c i) := by
  have lt := hc.1.strictMono h
  rw [(fits j).2]
  refine ⟨⟨(fits i).1, lt⟩, ?_⟩
  rw [(fits i).2]
  ext x
  exact ⟨fun h => ⟨⟨h.1, lt_trans h.2 lt⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


def Coherent (T : Set Big) (c : Big → W → Big) :=
  (∀ d ∈ T, Ladder d (c d)) ∧
  ∀ d ∈ T, ∀ b ∈ T, ∀ i j, c d i = c b j →
    i = j ∧ ∀ k < i, c d k = c b k

theorem by_ranks {T : Set Big} {c : Big → W → Big}
    {e : Big → Big → Set W} {A : Set (Set W)}
    (hc : ∀ d ∈ T, Ladder d (c d))
    (fits : ∀ d ∈ T, Fits e A d (c d))
    (same : ∀ d ∈ T, ∀ b ∈ T, ∀ k,
      otp (selected e A (c d k)) = otp (selected e A (c b k))) :
    Coherent T c := by
  refine ⟨hc, ?_⟩
  intro d hd b hb i j eq
  have ij : i = j := by
    have h := same d hd b hb j
    rw [← eq, (fits d hd j).2, (fits d hd i).2] at h
    exact (hc d hd).1.strictMono.injective
      (initial_eq _ (fits d hd i).1 (fits d hd j).1 h.symm)
  subst j
  refine ⟨rfl, ?_⟩
  intro k hk
  obtain ⟨x,hx⟩ := earlier_slice (hc d hd) (fits d hd) hk
  obtain ⟨y,hy⟩ := earlier_slice (hc b hb) (fits b hb) hk
  rw [← eq] at y hy
  have h := same d hd b hb k
  rw [hx,hy] at h
  exact initial_eq _ x y h

theorem common_pool {T : Set Big} {c : Big → W → Big}
    {e : Big → Big → Set W} (he : Labels e) (ht : Rich T)
    (hc : ∀ d ∈ T, Ladder d (c d)) :
    ∃ S, Rich S ∧ (∀ d ∈ S, Ladder d (c d)) ∧
      ∃ A : Set (Set W), #A ≤ ℵ₁ ∧ ∀ d ∈ S, Fits e A d (c d) := by
  have choose_pool (d) (hd : d ∈ T) : ∃ f : W → Set W, Fits e (range f) d (c d) := by
    obtain ⟨A,sm,ne,ok⟩ := pool he (hc d hd)
    obtain ⟨f,rfl⟩ := list_pool sm ne
    exact ⟨f,ok⟩
  choose! F h using choose_pool
  obtain ⟨f,hf⟩ := thin ht few_lists F
  refine ⟨_,hf,fun d hd => hc d hd.1, range f, mk_range_le.trans sizeW.le, ?_⟩
  intro d hd
  rw [← hd.2]
  exact h d hd.1

/-- A stationary family of continuous cofinal sequences that agree up to
and including any point they have in common. -/
theorem square_family : ∃ T c, Rich T ∧ Coherent T c := by
  obtain ⟨e,he⟩ := labeling
  have pick (d : Big) (hd : d ∈ {d | ∃ c, Ladder d c}) : ∃ c, Ladder d c := hd
  choose! c hc using pick
  obtain ⟨S,hs,hsq,A,sm,fit⟩ := common_pool he ladders hc
  obtain ⟨r,hr⟩ := encode_rank he sm
  obtain ⟨p,hp⟩ := thin hs few_patterns (fun d => r ∘ c d)
  refine ⟨_,c,hp,by_ranks (fun d h => hsq d h.1) (fun d h => fit d h.1) ?_⟩
  intro d hd b hb k
  exact hr _ _ (congrFun (hd.2.trans hb.2.symm) k)

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


variable {T : Set Big} {c : Big → W → Big} {d : Big} {H : Type}
  {inc : Big ↪ H} {code : Set H → H} {C : Set (Set H)} {M : Big → Set H}


def past (T : Set Big) (c : Big → W → Big) (a : Big) :=
  {x | ∃ b ∈ T, ∃ j, c b j = a ∧ ∃ k < j, c b k = x}

theorem past_lt (hc : Coherent T c) (a : Big) (x : Big) (hx : x ∈ past T c a) : x < a := by
  obtain ⟨b,hb,j,rfl,k,hk,rfl⟩ := hx
  exact (hc.1 b hb).1.strictMono hk

theorem past_at (hc : Coherent T c) (hd : d ∈ T) (i : W) :
    past T c (c d i) = c d '' Iio i := by
  ext x
  constructor
  · rintro ⟨b,hb,j,e,k,hk,rfl⟩
    obtain ⟨rfl,h⟩ := hc.2 _ hb _ hd _ _ e
    exact ⟨k,hk,(h k hk).symm⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨d,hd,i,rfl,k,hk,rfl⟩

theorem past_small (hc : Coherent T c) (a : Big) : (past T c a).Countable := by
  rcases (past T c a).eq_empty_or_nonempty with e|⟨_,d,hd,i,rfl,_⟩
  · rw [e]
    exact countable_empty
  · rw [past_at hc hd]
    exact (count_past _).image _

def prior (P : Big → Set Big) (M : Big → Set H) (a : Big) := ⋃ x : P a, M x

def Grows (inc : Big ↪ H) (code : Set H → H) (P : Big → Set Big)
    (M : Big → Set H) (a : Big) :=
  inc a ∈ M a ∧ code (prior P M a) ∈ M a ∧ prior P M a ⊆ M a

/-- One member of the given club per ordinal. The recursion records the
union over the earlier points of the branch as an element at this point. -/
theorem decorate (hc : Coherent T c) (inc : Big ↪ H) (code : Set H → H) (cl : Club C) :
    ∃ M : Big → Set H, ∀ a, M a ∈ C ∧ Grows inc code (past T c) M a := by
  choose! more hm hs using cl.2.1
  let P := past T c
  let step (a : Big) (f : ∀ x : Big, x < a → Set H) :=
    let R := ⋃ x : P a, f x (past_lt hc a x x.property)
    more (insert (inc a) (insert (code R) R))
  let M : Big → Set H := wellFounded_lt.fix step
  have recM (a : Big) : M a = more (insert (inc a)
      (insert (code (prior P M a)) (prior P M a))) :=
    wellFounded_lt.fix_eq (C := fun _ => Set H) step a
  refine ⟨M, fun a => ?_⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let _ : Countable (P a) := (past_small hc a).to_subtype
    have count : (prior P M a).Countable :=
      countable_iUnion fun x => cl.1 _ (ih _ (past_lt hc a _ x.property)).1
    have h := (count.insert (code (prior P M a))).insert (inc a)
    have inC := hm _ h
    have contain := hs _ h
    rw [← recM] at inC contain
    exact ⟨inC,contain (Or.inl rfl),contain (Or.inr (Or.inl rfl)),
      fun _ hx => contain (Or.inr (Or.inr hx))⟩

def before (M : Big → Set H) (f : W → Big) (i : W) := ⋃ j : Iio i, M (f j)

theorem prior_before (hc : Coherent T c) (hd : d ∈ T) (M : Big → Set H) (i : W) :
    prior (past T c) M (c d i) = before M (c d) i := by
  unfold prior before
  rw [past_at hc hd]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨_,j,hj,rfl⟩,h⟩
    exact ⟨⟨j,hj⟩,h⟩
  · rintro ⟨j,hj⟩
    exact ⟨⟨_,j,j.property,rfl⟩,hj⟩

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


variable {T : Set Big} {c : Big → W → Big} {d : Big} {H : Type}
  {inc : Big ↪ H} {code : Set H → H} {C : Set (Set H)} {M : Big → Set H}


theorem bounded_traces (inc : Big ↪ H) (cl : Club C) (mc : ∀ a, M a ∈ C) :
    ∃ g : Big → Big, ∀ a z, inc z ∈ M a → z < g a := by
  have ex (a : Big) : ∃ b, ∀ z, inc z ∈ M a → z < b :=
    bound (s := inc ⁻¹' M a)
      ((le_aleph0_iff_set_countable.mpr ((cl.1 _ (mc a)).preimage inc.injective)).trans_lt
        (aleph0_lt_aleph_one.trans large))
  choose g hg using ex
  exact ⟨g,hg⟩

/-- At a closure point d, take a club of limit indices beyond the
distinguishing coordinate. Every earlier trace lies below that cut. -/
theorem cuts {g : Big → Big} {f : W → Big} (hf : Ladder d f)
    (closed : ∀ x < d, g x < d) (base : W) :
    ∃ k : W → W, IsNormal k ∧
    ∀ i, base < k i ∧ IsSuccLimit (k i) ∧ ∀ j < k i, g (f j) < f (k i) := by
  choose u hu using fun j => hf.2.2 _ (closed _ (hf.2.1 j))
  have club := closure_club (aleph0_lt_aleph_one.trans_eq sizeW.symm) u base
  refine ⟨_,club.isNormal_enum,?_⟩
  intro i
  have h := (enum _ club.isCofinal i).property
  exact ⟨h.1,h.2.1,fun j hj => (hu j).trans (hf.1.strictMono (h.2.2 j hj))⟩

theorem trace_lub {g : Big → Big} {f : W → Big} (hf : Ladder d f)
    (upper : ∀ a z, inc z ∈ M a → z < g a) (has : ∀ a, inc a ∈ M a)
    {i : W} (limit : IsSuccLimit i) (good : ∀ j < i, g (f j) < f i) :
    IsLUB (inc ⁻¹' before M f i) (f i) := by
  constructor
  · intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show inc z ∈ before M f i from hz)
    exact ((upper _ _ hj).trans (good _ j.property)).le
  · intro a ha
    exact (hf.1.le_iff_forall_le limit).mpr fun j hj =>
      ha (show inc (f j) ∈ before M f i from mem_iUnion.mpr ⟨⟨j,hj⟩,has _⟩)

theorem before_continuous (M : Big → Set H) (f : W → Big) {k : W → W}
    (normal : IsNormal k) {i : W} (hi : IsSuccLimit i) :
    before M f (k i) = ⋃ j : Iio i, before M f (k j) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj,lt⟩ := (normal.lt_iff_exists_lt hi).mp a.property
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,mem_iUnion.mpr ⟨⟨a,lt⟩,ha⟩⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨a,lt_trans a.property (normal.strictMono j.property)⟩,ha⟩

theorem along_branch (hc : Coherent T c) (hd : d ∈ T)
    (growth : ∀ a, Grows inc code (past T c) M a) (i : W) :
    code (before M (c d) i) ∈ M (c d i) ∧ before M (c d) i ⊆ M (c d i) := by
  rw [← prior_before hc hd]
  exact (growth _).2

theorem before_club (hc : Coherent T c) (hd : d ∈ T)
    (cl : Club C) (mc : ∀ a, M a ∈ C)
    (growth : ∀ a, Grows inc code (past T c) M a) {i : W} (limit : IsSuccLimit i) :
    before M (c d) i ∈ C := by
  let _ := limit.nonempty_Iio.to_subtype
  let _ := (count_past i).to_subtype
  apply cl.2.2 (Iio i) (fun j => M (c d j)) _ (fun _ => mc _)
  intro a b h
  rcases h.eq_or_lt with rfl|lt
  · exact Subset.rfl
  exact (subset_iUnion (fun j : Iio b.val => M (c d j)) ⟨a,lt⟩).trans
    (along_branch hc hd growth b.val).2

end OMA.S_mo_461194

namespace OMA.S_mo_461194

open Cardinal Order Set


variable {T : Set Big} {c : Big → W → Big} {d : Big} {H : Type}
  {inc : Big ↪ H} {code : Set H → H} {C : Set (Set H)} {M : Big → Set H}


/-- Countable sets with supremum on an indicated tail of a ladder. -/
def side (T : Set Big) (c : Big → W → Big) (base : W) (a : Big) :=
  {x : Set Big | x.Countable ∧ ∃ d ∈ T, c d base = a ∧ ∃ i, base < i ∧ IsLUB x (c d i)}

theorem separate (hc : Coherent T c) (base : W) {a b : Big} (ne : a ≠ b) :
    Disjoint (side T c base a) (side T c base b) := by
  apply disjoint_left.mpr
  rintro x ⟨_,d,hd,ea,i,hi,xi⟩ ⟨_,e,he,eb,j,_,xj⟩
  exact ne (ea.symm.trans (((hc.2 d hd e he i j (xi.unique xj)).2 base hi).trans eb))

theorem fat_side (hc : Coherent T c) (base : W) (a : Big)
    (rich : Rich {d ∈ T | c d base = a}) : VeryFat (side T c base a) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro H inc code C cl
  obtain ⟨M,hM⟩ := decorate hc inc code cl
  have mc := fun x => (hM x).1
  have growth := fun x => (hM x).2
  obtain ⟨g,upper⟩ := bounded_traces inc cl mc
  obtain ⟨d,⟨hd,ea⟩,_,closed⟩ := rich g
  obtain ⟨k,norm,cut⟩ := cuts (hc.1 _ hd) closed base
  refine ⟨fun i => before M (c d) (k i), ?_, ?_, fun _ hi => before_continuous _ _ norm hi⟩
  · intro i
    obtain ⟨above,limit,good⟩ := cut i
    have mem := before_club hc hd cl mc growth limit
    exact ⟨mem,(cl.1 _ mem).preimage inc.injective,d,hd,ea,_,above,
      trace_lub (hc.1 _ hd) upper (fun b => (growth b).1) limit good⟩
  · intro i j lt
    obtain ⟨inside,sub⟩ := along_branch hc hd growth (k i)
    have step : M (c d (k i)) ⊆ before M (c d) (k j) :=
      subset_iUnion (fun b : Iio (k j) => M (c d b)) ⟨k i,norm.strictMono lt⟩
    exact ⟨sub.trans step,step inside⟩

theorem excludes {A B : Set (Set Big)} (hf : VeryFat B) (hd : Disjoint A B) : NoClub A := by
  intro C cl sub
  obtain ⟨b⟩ := (inferInstance : Nonempty Big)
  obtain ⟨N,hN,_⟩ := hf.2 Big (Function.Embedding.refl Big) (fun _ => b) C cl
  obtain ⟨i⟩ := (inferInstance : Nonempty W)
  exact disjoint_left.mp hd (sub (hN i).1) (hN i).2

theorem obstruction : SingularObstruction := by
  intro k unc reg H el B sm miss
  refine ⟨{x : Set H | #x < k ∧ B ⊆ x}, ⟨fun _ h => h.1, ?_, ?_⟩, ?_⟩
  · intro x hx
    have small := (le_aleph0_iff_set_countable.mpr sm).trans_lt unc
    exact ⟨x ∪ B, ⟨(mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le hx small),
      subset_union_right⟩, subset_union_left⟩
  · intro I _ _ _ hi f _ hf
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨(card_iUnion_lt_iff_forall_of_isRegular reg hi).mpr (fun j => (hf j).1),
      (hf i).2.trans (subset_iUnion f i)⟩
  · rintro _ hx y rfl
    exact miss y hx.2

end OMA.S_mo_461194

open OMA.S_mo_461194
open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_461194.main := by
  obtain ⟨T,c,ht,hc⟩ := square_family
  obtain ⟨i,a,b,ne,ha,hb⟩ := split_rows ht hc.1
  have fa := fat_side hc i a ha
  have fb := fat_side hc i b hb
  have dis := separate hc i ne
  exact ⟨obstruction,large,_,_,fa,fb,dis,excludes fb dis,excludes fa dis.symm⟩
