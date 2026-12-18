import OMAStatements.S_mo_189215
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Set.Card

/-!
The automorphism argument is adapted to the full Levy collapse from
the Melles–Shelah tree method and its product version in E. Glazer,
Ordinal-definable families in Cohen, random, and collapse extensions,
https://hexagonmath.org/2609.00141v1 (small index at singular strong
limits, CC BY 4.0). Here the factor sizes are unbounded. We visit nodes
in a well ordering by levels, keeping a separate domain history for the
row map on each path. At the inaccessible width the history of every
visit is short. A translated enumeration and a fresh independent copy
then give invariant member names directly.
-/

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

@[simp] theorem mul_at (f g : Aut B) (x : B) : (f * g) x = f (g x) := rfl
@[simp] theorem one_at (x : B) : (1 : Aut B) x = x := rfl
@[simp] theorem inv_at (f : Aut B) (x : B) : f⁻¹ (f x) = x := f.symm_apply_apply x
@[simp] theorem at_inv (f : Aut B) (x : B) : f (f⁻¹ x) = x := f.apply_symm_apply x

theorem mapped (f : Aut B) {x : B} (hx : x ≠ ⊥) : f x ≠ ⊥ := by
  intro e
  exact hx (f.injective (e.trans f.map_bot.symm))

theorem test_le {x y : B} : x ⊓ yᶜ = ⊥ ↔ x ≤ y := by
  rw [← disjoint_iff, ← le_compl_iff_disjoint_right, compl_compl]

theorem greater {a b : B} (h : a ≤ b) (ha : a ≠ ⊥) : b ≠ ⊥ :=
  fun e => ha (bot_unique (e ▸ h))

theorem meets {x y d : B} (h : d ≤ x) (k : d ≤ y) (hd : d ≠ ⊥) :
    x ⊓ y ≠ ⊥ := greater (le_inf h k) hd

theorem order_test {x y : B}
    (h : ∀ b, b ≠ ⊥ → b ≤ x → b ⊓ y ≠ ⊥) : x ≤ y := by
  apply test_le.mp
  by_contra ne
  exact h _ ne inf_le_left (by rw [inf_assoc,compl_inf_eq_bot,inf_bot_eq])

/-- Extend an incompatibility correspondence between dense subsets. -/
def liftDense (R : B → B → Prop) (b : B) :=
  sSup {v | ∃ u, R u v ∧ u ≤ b}

def Hits (R : B → B → Prop) : Prop :=
  ∀ b, b ≠ ⊥ → ∃ x y, R x y ∧ x ≠ ⊥ ∧ x ≤ b

def Respects (R : B → B → Prop) : Prop :=
  ∀ ⦃u v x y⦄, R u v → R x y → (u ⊓ x = ⊥ ↔ v ⊓ y = ⊥)

theorem lift_test {R : B → B → Prop} (d : Hits R) (k : Respects R)
    {x y : B} (e : R x y) (b : B) : y ⊓ liftDense R b = ⊥ ↔ x ⊓ b = ⊥ := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨u,v,t,hu,le⟩ := d _ ne
    have hv : v ≤ liftDense R b := le_sSup ⟨u,t,le.trans inf_le_right⟩
    have eq : x ⊓ u = ⊥ := (k e t).mpr (bot_unique ((inf_le_inf_left _ hv).trans h.le))
    exact (meets (le.trans inf_le_left) le_rfl hu) eq
  · intro h
    unfold liftDense
    rw [inf_sSup_eq]
    apply bot_unique
    refine iSup_le fun v => iSup_le fun hv => ?_
    obtain ⟨u,t,le⟩ := hv
    exact ((k e t).mp (bot_unique ((inf_le_inf_left _ le).trans h.le))).le

theorem eq_test {R : B → B → Prop} (d : Hits R) {a b : B}
    (h : ∀ x y, R x y → (x ⊓ a = ⊥ ↔ x ⊓ b = ⊥)) : a = b := by
  apply le_antisymm
  · refine order_test fun p hp le ne => ?_
    obtain ⟨x,y,t,hx,lt⟩ := d _ hp
    exact (meets le_rfl (lt.trans le) hx)
      ((h x y t).mpr (bot_unique ((inf_le_inf_right _ lt).trans ne.le)))
  · refine order_test fun p hp le ne => ?_
    obtain ⟨x,y,t,hx,lt⟩ := d _ hp
    exact (meets le_rfl (lt.trans le) hx)
      ((h x y t).mp (bot_unique ((inf_le_inf_right _ lt).trans ne.le)))

theorem lift_mono (R : B → B → Prop) : Monotone (liftDense R) := by
  intro x y h
  exact sSup_le_sSup fun v ⟨u,r,l⟩ => ⟨u,r,l.trans h⟩

theorem extendDense {R : B → B → Prop} (d : Hits R) (r : Hits (flip R)) (k : Respects R) :
    ∃ f : Aut B, ∀ x y, R x y → f x = y := by
  have k' : Respects (flip R) := fun _ _ _ _ h g => (k h g).symm
  have l : Function.LeftInverse (liftDense (flip R)) (liftDense R) := by
    exact fun a => eq_test d fun x y h =>
      (lift_test r k' (x := y) (y := x) h _).trans (lift_test d k h a)
  have q : Function.LeftInverse (liftDense R) (liftDense (flip R)) := by
    exact fun a => eq_test r fun y x h =>
      (lift_test d k (x := x) (y := y) h _).trans (lift_test r k' h a)
  let f : Aut B :=
    { toEquiv := ⟨_,_,l,q⟩
      map_rel_iff' := by
        intro a b
        change liftDense R a ≤ liftDense R b ↔ a ≤ b
        exact ⟨fun h => (l a) ▸ (l b) ▸ (lift_mono (flip R) h),fun h => lift_mono R h⟩ }
  refine ⟨f, fun x y t => eq_test r fun v u w => ?_⟩
  exact (lift_test d k (x := u) (y := v) w x).trans (k w t)

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal

variable (I B : Type) [LinearOrder I] [CompleteBooleanAlgebra B]

structure Product where
  inac : IsInaccessible (#I)
  initial : ∀ i : I, #(Iio i) < #I
  C : Set I → Set B
  mono : Monotone C
  empty : ∀ x ∈ C ∅, x = ⊥ ∨ x = ⊤
  full : ∀ x, x ∈ C univ
  top : ∀ S, ⊤ ∈ C S
  infC : ∀ {S x y}, x ∈ C S → y ∈ C S → x ⊓ y ∈ C S
  complC : ∀ {S x}, x ∈ C S → xᶜ ∈ C S
  supC : ∀ {S A}, A ⊆ C S → sSup A ∈ C S
  size : ∀ {S : Set I}, #S < #I → #(C S) < #I
  support : ∀ b, ∃ S : Set I, #S < #I ∧ b ∈ C S
  cc : ∀ f : I → B, (∀ i, f i ≠ ⊥) → ∃ i j, i ≠ j ∧ f i ⊓ f j ≠ ⊥
  cylinders : ∀ {S b}, b ∈ C S → b ≠ ⊥ →
    ∃ F : Set I, F.Finite ∧ F ⊆ S ∧ ∃ a ∈ C F, a ≠ ⊥ ∧ a ≤ b
  rectangles : ∀ {S T b}, Disjoint S T → b ∈ C (S ∪ T) → b ≠ ⊥ →
    ∃ x ∈ C S, ∃ y ∈ C T, x ≠ ⊥ ∧ y ≠ ⊥ ∧ x ⊓ y ≤ b
  independent : ∀ {S T x y}, Disjoint S T → x ∈ C S → y ∈ C T →
    x ≠ ⊥ → y ≠ ⊥ → x ⊓ y ≠ ⊥
  clone : ∀ S R : Set I, #S < #I → #R < #I →
    ∃ T : Set I, #T < #I ∧ Disjoint T (S ∪ R) ∧
      ∃ g : Aut B, g '' C S = C T ∧ ∀ b ∈ C (S ∪ T)ᶜ, g b = b


end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

def Keep (P : Product I B) (S : Set I) (f : Aut B) : Prop :=
  ∀ b : B, f b ∈ P.C S ↔ b ∈ P.C S

def Agree (P : Product I B) (S : Set I) (f g : Aut B) : Prop :=
  ∀ b ∈ P.C S, f b = g b

def Fix (P : Product I B) (S : Set I) (f : Aut B) : Prop :=
  ∀ b ∈ P.C S, f b = b

theorem keep_one (P : Product I B) (S : Set I) : P.Keep S 1 := fun _ => Iff.rfl

theorem Keep.atC (H : P.Keep S f) (hx : x ∈ P.C S) : f x ∈ P.C S := (H _).mpr hx

theorem Keep.inv (H : P.Keep S f) : P.Keep S f⁻¹ := by
  intro a
  simpa only [at_inv] using (H (f⁻¹ a)).symm

theorem Keep.mul (H : P.Keep S f) (J : P.Keep S g) : P.Keep S (f * g) :=
  fun b => (H (g b)).trans (J b)

theorem kept (H : ∀ x ∈ P.C S, f x ∈ P.C S) (J : ∀ x ∈ P.C S, f⁻¹ x ∈ P.C S) :
    P.Keep S f := by
  intro b
  exact ⟨fun e => by simpa using J (f b) e,H b⟩

theorem Fix.inv (H : P.Fix S f) : P.Fix S f⁻¹ :=
  fun b hb => by rw [← H b hb,inv_at]; exact (H b hb).symm

theorem Fix.keep (H : P.Fix S f) : P.Keep S f :=
  kept (fun b hb => (H b hb).symm ▸ hb) (fun b hb => (H.inv b hb).symm ▸ hb)

theorem Fix.sub (H : P.Fix S f) (e : T ⊆ S) : P.Fix T f :=
  fun b hb => H b (P.mono e hb)

theorem Fix.mul (H : P.Fix S f) (J : P.Fix S g) : P.Fix S (f*g) :=
  fun b hb => by rw [mul_at,J b hb,H b hb]

theorem Agree.sub (H : P.Agree S f g) (e : T ⊆ S) : P.Agree T f g :=
  fun b hb => H b (P.mono e hb)

theorem Agree.symm (H : P.Agree S f g) : P.Agree S g f :=
  fun b hb => (H b hb).symm

theorem Agree.trans (H : P.Agree S f g) (J : P.Agree S g h) : P.Agree S f h :=
  fun b hb => (H b hb).trans (J b hb)

theorem Agree.inv (H : P.Agree S f g) (K : P.Keep S g) : P.Agree S f⁻¹ g⁻¹ := by
  intro b hb
  apply f.injective
  rw [at_inv,H _ (K.inv.atC hb),at_inv]

theorem Agree.keep (H : P.Agree S f g) (K : P.Keep S g) : P.Keep S f :=
  kept (fun b hb => by rw [H b hb]; exact K.atC hb)
    (fun b hb => by rw [H.inv K b hb]; exact K.inv.atC hb)

theorem Agree.mul (H : P.Agree S f g) (J : P.Agree S h k) (K : P.Keep S k) :
    P.Agree S (f*h) (g*k) :=
  fun b hb => by rw [mul_at,mul_at,J b hb,H _ (K.atC hb)]

theorem agree_self (P : Product I B) (S : Set I) (f : Aut B) : P.Agree S f f :=
  fun _ _ => rfl

theorem span (hx : x ∈ P.C S) {D : Set B} (sub : D ⊆ P.C S)
    (d : ∀ a ∈ P.C S, a ≠ ⊥ → ∃ b ∈ D, b ≠ ⊥ ∧ b ≤ a) :
    sSup {a | a ∈ D ∧ a ≤ x} = x := by
  apply le_antisymm (sSup_le fun a ha => ha.2)
  apply test_le.mp
  by_contra ne
  have hu : sSup {a | a ∈ D ∧ a ≤ x} ∈ P.C S :=
    P.supC fun _ h => sub h.1
  obtain ⟨b,hb,nb,lb⟩ := d _ (P.infC hx (P.complC hu)) ne
  have le : b ≤ sSup {a | a ∈ D ∧ a ≤ x} :=
    le_sSup ⟨hb,lb.trans inf_le_left⟩
  exact (meets le (lb.trans inf_le_right) nb) inf_compl_eq_bot

theorem map_set (g : Aut B) (A : Set B) : g (sSup A) = sSup (g '' A) := by
  rw [g.map_sSup]
  exact le_antisymm (iSup_le fun b => iSup_le fun hb => le_sSup (mem_image_of_mem _ hb))
    (sSup_le fun _ ⟨b,hb,e⟩ => e ▸ le_iSup_of_le b (le_iSup_of_le hb le_rfl))

theorem map_span {D : Set B} (sub : D ⊆ P.C S)
    (d : ∀ a ∈ P.C S, a ≠ ⊥ → ∃ b ∈ D, b ≠ ⊥ ∧ b ≤ a)
    (m : ∀ b ∈ D, f b ∈ P.C T) (hx : x ∈ P.C S) : f x ∈ P.C T := by
  rw [← span hx sub d,map_set]
  exact P.supC fun _ ⟨b,hb,e⟩ => e ▸ m b hb.1

theorem agree_span {D : Set B} (sub : D ⊆ P.C S)
    (d : ∀ a ∈ P.C S, a ≠ ⊥ → ∃ b ∈ D, b ≠ ⊥ ∧ b ≤ a)
    (m : ∀ b ∈ D, f b = g b) : P.Agree S f g := by
  intro b hb
  rw [← span hb sub d, f.map_sSup, g.map_sSup]
  exact iSup_congr fun a => iSup_congr fun ha => m a ha.1

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

theorem box_zero {a b c d : B} (e : Disjoint S T)
    (ha : a ∈ P.C S) (hb : b ∈ P.C T) (hc : c ∈ P.C S) (hd : d ∈ P.C T) :
    (a ⊓ b) ⊓ (c ⊓ d) = ⊥ ↔ a ⊓ c = ⊥ ∨ b ⊓ d = ⊥ := by
  rw [inf_inf_inf_comm]
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun na => by
      by_contra nb
      exact P.independent e (P.infC ha hc) (P.infC hb hd) na nb h
  · rintro (h|h) <;> simp [h]

theorem whole_box (P : Product I B) (S : Set I) (ha : x ≠ ⊥) :
    ∃ a ∈ P.C S, ∃ b ∈ P.C Sᶜ, a ≠ ⊥ ∧ b ≠ ⊥ ∧ a ⊓ b ≤ x :=
  P.rectangles disjoint_compl_right (by rw [union_compl_self]; exact P.full _) ha

variable {J : Type} [LinearOrder J] {D : J → Set I}

theorem finite_stage {α : Type} {E : J → Set α} [Nonempty J] (m : Monotone E) (F : Set α) (hF : F.Finite)
    (e : F ⊆ ⋃ j, E j) : ∃ j, F ⊆ E j := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨Classical.arbitrary J,empty_subset _⟩
  | @insert a s ha hs ih =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp (e (mem_insert _ _))
    obtain ⟨j,hj⟩ := ih ((subset_insert _ _).trans e)
    exact ⟨max i j,insert_subset (m (le_max_left _ _) hi) (hj.trans (m (le_max_right _ _)))⟩

theorem chain_dense [Nonempty J] (m : Monotone D)
    (hx : x ∈ P.C (⋃ j, D j)) (nx : x ≠ ⊥) :
    ∃ b ∈ ⋃ j, P.C (D j), b ≠ ⊥ ∧ b ≤ x := by
  obtain ⟨F,hF,s,b,hb,n,l⟩ := P.cylinders hx nx
  obtain ⟨i,hi⟩ := finite_stage m F hF s
  exact ⟨b,mem_iUnion.mpr ⟨i,P.mono hi hb⟩,n,l⟩

theorem chain_sub {K : Type} (P : Product I B) (D : K → Set I) :
    (⋃ j, P.C (D j)) ⊆ P.C (⋃ j, D j) :=
  iUnion_subset fun j => P.mono (subset_iUnion D j)

theorem Agree.union (m : Monotone D) (H : ∀ j, P.Agree (D j) f g) :
    P.Agree (⋃ j, D j) f g := by
  cases isEmpty_or_nonempty J with
  | inl e =>
    rw [iUnion_of_empty]
    intro b hb
    rcases P.empty b hb with rfl|rfl <;> simp
  | inr e =>
    apply agree_span (P.chain_sub D) (fun _ => chain_dense m)
    intro b hb
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact H j _ hj

theorem Keep.union (m : Monotone D) (H : ∀ j, P.Keep (D j) f) :
    P.Keep (⋃ j, D j) f := by
  cases isEmpty_or_nonempty J with
  | inl e =>
    rw [iUnion_of_empty]
    apply kept <;> intro b hb <;> rcases P.empty b hb with rfl|rfl <;> simpa using hb
  | inr e =>
    have aux : ∀ u : Aut B, (∀ j, P.Keep (D j) u) →
        ∀ b ∈ P.C (⋃ j, D j), u b ∈ P.C (⋃ j, D j) := by
      intro u h b hb
      refine map_span (P.chain_sub D) (fun _ => chain_dense m) ?_ hb
      intro a ha
      obtain ⟨j,hj⟩ := mem_iUnion.mp ha
      exact P.mono (subset_iUnion D j) ((h j).atC hj)
    exact kept (aux _ H) (aux _ fun j => (H j).inv)

/-- Coherent maps on complete factors extend at limits. We also
arrange that unused factors are fixed pointwise. -/
theorem glue (m : Monotone D) (u : J → Aut B)
    (keep : ∀ j, P.Keep (D j) (u j))
    (coh : ∀ i j, i ≤ j → P.Agree (D i) (u j) (u i)) :
    ∃ g : Aut B, P.Keep (⋃ j, D j) g ∧ P.Fix (⋃ j, D j)ᶜ g ∧
      ∀ i, P.Agree (D i) g (u i) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨1, P.keep_one _, fun _ _ => rfl, fun i => isEmptyElim i⟩
  | inr h =>
    let W := ⋃ j, D j
    let R : B → B → Prop := fun x y =>
      ∃ j, ∃ a ∈ P.C (D j), ∃ b ∈ P.C Wᶜ, x = a ⊓ b ∧ y = u j a ⊓ b
    have aux : ∀ c : B, c ≠ ⊥ → ∃ j, ∃ a ∈ P.C (D j),
        ∃ b ∈ P.C Wᶜ, a ⊓ b ≠ ⊥ ∧ a ⊓ b ≤ c := by
      intro c hc
      obtain ⟨x,hx,b,hb,nx,nb,l⟩ := P.whole_box W hc
      obtain ⟨a,ha,na,l'⟩ := chain_dense m hx nx
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      exact ⟨i,a,hi,b,hb,P.independent disjoint_compl_right (P.chain_sub D ha) hb na nb,
        (inf_le_inf_right _ l').trans l⟩
    have d : Hits R := by
      intro c hc
      obtain ⟨i,a,ha,b,hb,n,l⟩ := aux c hc
      exact ⟨_,_,⟨i,a,ha,b,hb,rfl,rfl⟩,n,l⟩
    have r : Hits (flip R) := by
      intro c hc
      obtain ⟨i,a,ha,b,hb,n,l⟩ := aux c hc
      exact ⟨_,_,⟨i,(u i)⁻¹ a,(keep i).inv.atC ha,b,hb,rfl,by rw [at_inv]⟩,n,l⟩
    have k : Respects R := by
      rintro _ _ _ _ ⟨i,a,ha,b,hb,rfl,rfl⟩ ⟨j,c,hc,d',hd,rfl,rfl⟩
      let t := max i j
      have e : Disjoint (D t) Wᶜ := Disjoint.mono_left (subset_iUnion D t) disjoint_compl_right
      have l : i ≤ t := le_max_left _ _
      have l' : j ≤ t := le_max_right _ _
      have ha' := P.mono (m l) ha
      have hc' := P.mono (m l') hc
      rw [← coh i t l a ha,← coh j t l' c hc,
        box_zero e ha' hb hc' hd,box_zero e ((keep t).atC ha') hb ((keep t).atC hc') hd,
        ← (u t).map_inf]
      exact or_congr ((u t).injective.eq_iff' (u t).map_bot).symm Iff.rfl
    obtain ⟨g,hg⟩ := extendDense d r k
    have le : ∀ i, P.Agree (D i) g (u i) := by
      intro i b hb
      simpa using hg _ _ ⟨i,b,hb,⊤,P.top _,rfl,rfl⟩
    refine ⟨g,Keep.union m (fun i => (le i).keep (keep i)),?_,le⟩
    intro b hb
    let i := Classical.arbitrary J
    simpa using hg _ _ ⟨i,⊤,P.top _,b,hb,rfl,rfl⟩

theorem separate (K : P.Keep S f) :
    ∃ g : Aut B, P.Agree S g f ∧ P.Fix Sᶜ g := by
  obtain ⟨g,_,h,l⟩ := glue (D := fun _ : Unit => S) (fun _ _ _ => Subset.rfl)
    (fun _ => f) (fun _ => K) (fun _ _ _ => P.agree_self S f)
  exact ⟨g,l (),by rw [iUnion_const] at h; exact h⟩

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

def Boxes (P : Product I B) (S T : Set I) :=
  {b | ∃ x ∈ P.C S, ∃ y ∈ P.C T, b = x ⊓ y}

theorem boxes_sub (P : Product I B) (S T : Set I) : P.Boxes S T ⊆ P.C (S ∪ T) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact P.infC (P.mono subset_union_left hx) (P.mono subset_union_right hy)

theorem boxes_dense (P : Product I B) (d : Disjoint S T) (a : B)
    (ha : a ∈ P.C (S ∪ T)) (na : a ≠ ⊥) : ∃ b ∈ P.Boxes S T, b ≠ ⊥ ∧ b ≤ a := by
  obtain ⟨u,hu,v,hv,nu,nv,l⟩ := P.rectangles d ha na
  exact ⟨_,⟨u,hu,v,hv,rfl⟩,P.independent d hu hv nu nv,l⟩

theorem map_join (d : Disjoint S T) (e : ∀ b ∈ P.C S, f b ∈ P.C U)
    (l : ∀ b ∈ P.C T, f b ∈ P.C U) : ∀ b ∈ P.C (S ∪ T), f b ∈ P.C U := by
  intro b hb
  refine map_span (P.boxes_sub S T) (P.boxes_dense d) ?_ hb
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [f.map_inf]
  exact P.infC (e x hx) (l y hy)

theorem Keep.join (d : Disjoint S T) (h : P.Keep S f) (k : P.Keep T f) :
    P.Keep (S ∪ T) f :=
  kept (map_join d (fun _ hx => P.mono subset_union_left (h.atC hx))
      (fun _ hx => P.mono subset_union_right (k.atC hx)))
    (map_join d (fun _ hx => P.mono subset_union_left (h.inv.atC hx))
      (fun _ hx => P.mono subset_union_right (k.inv.atC hx)))

theorem Fix.join (d : Disjoint S T) (h : P.Fix S f) (k : P.Fix T f) :
    P.Fix (S ∪ T) f := by
  change P.Agree (S ∪ T) f 1
  apply agree_span (P.boxes_sub S T) (P.boxes_dense d)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [f.map_inf,h x hx,k y hy,one_at]

theorem Fix.away (e : P.Fix Tᶜ f) (d : Disjoint S T) : P.Fix S f :=
  e.sub (subset_compl_iff_disjoint_right.mpr d)

theorem fix_eq (e : P.Agree S f g) : P.Fix S (g⁻¹*f) :=
  fun x hx => by rw [mul_at,e x hx,inv_at]

theorem amalgamate (st : S ⊆ T) (du : Disjoint U T)
    (kf : P.Keep T f) (sf : P.Keep S f)
    (kg : P.Keep (S ∪ U) g) (e : P.Agree S g f) :
    ∃ a, P.Agree T a f ∧ P.Agree (S ∪ U) a g := by
  obtain ⟨v,vf,vr⟩ := separate kf
  have dsu := (du.mono_right st).symm
  have vs : P.Agree S v f := vf.sub st
  have vk := Keep.join dsu (vs.keep sf) (vr.away du).keep
  obtain ⟨w,we,wr⟩ := separate (vk.inv.mul kg)
  have ws : P.Fix S w := by
    intro x hx
    rw [we x (P.mono subset_union_left hx)]
    exact fix_eq (e.trans vs.symm) x hx
  have wt : P.Fix T w := by
    have d : Disjoint (T \ S) (S ∪ U) :=
      disjoint_union_right.mpr ⟨disjoint_sdiff_left,du.symm.mono_left sdiff_subset⟩
    simpa only [union_sdiff_cancel st] using Fix.join disjoint_sdiff_right ws (wr.away d)
  exact ⟨v*w,fun x hx => by rw [mul_at,wt x hx,vf x hx],
    fun x hx => by rw [mul_at,we x hx,mul_at,at_inv]⟩

theorem on_image {R : Set I} (e : f '' P.C S = P.C R) (x : B) :
    f x ∈ P.C R ↔ x ∈ P.C S := by
  rw [← e,f.injective.mem_set_image]

theorem un_image {R : Set I} (e : f '' P.C S = P.C R) (x : B) :
    f⁻¹ x ∈ P.C S ↔ x ∈ P.C R := by
  simpa using (on_image e (f⁻¹ x)).symm

theorem image_union {R : Set I} (kf : P.Keep S f) (e : f '' P.C T = P.C R)
    (d : Disjoint S T) (d' : Disjoint S R) : f '' P.C (S ∪ T) = P.C (S ∪ R) := by
  apply Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact map_join d (fun _ hx => P.mono subset_union_left (kf.atC hx))
      (fun b hx => P.mono subset_union_right ((on_image e b).mpr hx)) a ha
  · intro a ha
    refine ⟨f⁻¹ a,?_,at_inv f a⟩
    exact map_join d' (fun _ hx => P.mono subset_union_left (kf.inv.atC hx))
      (fun b hx => P.mono subset_union_right ((un_image e b).mpr hx)) a ha

theorem move (st : S ⊆ T) (small : #T < #I) (kf : P.Keep S f) :
    ∃ (U : Set I) (g : Aut B), Disjoint U T ∧
      P.Agree S g f ∧ g '' P.C (S ∪ U) = P.C T := by
  obtain ⟨U,_,d,r,e,fix⟩ :=
    P.clone (T \ S) T ((mk_le_mk_of_subset sdiff_subset).trans_lt small) small
  have du := (disjoint_union_right.mp d).2
  have ds : Disjoint S U := (du.mono_right st).symm
  have rs : P.Fix S r := (show P.Fix ((T \ S) ∪ U)ᶜ r from fix).away
    (disjoint_union_right.mpr ⟨disjoint_sdiff_right,ds⟩)
  obtain ⟨v,ev,hv⟩ := separate kf
  have m : (v*r⁻¹) '' P.C U = P.C (T \ S) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mul_at,(hv.away disjoint_sdiff_left) _ ((un_image e y).mpr hy)]
      exact (un_image e y).mpr hy
    · intro hx
      exact ⟨r x,(on_image e x).mpr hx,by rw [mul_at,inv_at,(hv.away disjoint_sdiff_left) x hx]⟩
  have l : P.Agree S (v*r⁻¹) f :=
    fun b hb => by rw [mul_at,rs.inv b hb,ev b hb]
  refine ⟨U,_,du,l,?_⟩
  simpa only [union_sdiff_cancel st] using image_union (l.keep kf) m ds disjoint_sdiff_right

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

/-- In a row, x,u belong to the row index and y,v to the column.
The constraint is v = word h g x u y. -/
def word (h g x u y : Aut B) := h * g * y * x⁻¹ * g⁻¹ * u

theorem word_congr {a b c d e a' b' c' d' e' : Aut B}
    (p : P.Agree S a a') (q : P.Agree S b b') (r : P.Agree S c c')
    (s : P.Agree S d d') (t : P.Agree S e e')
    (kb : P.Keep S b') (kc : P.Keep S c') (kd : P.Keep S d') (ke : P.Keep S e') :
    P.Agree S (word a b c d e) (word a' b' c' d' e') :=
  ((((p.mul q kb).mul t ke).mul (r.inv kc) kc.inv).mul (q.inv kb) kb.inv).mul s kd

theorem word_diag (g x u : Aut B) : word 1 g x u x = u := by
  unfold word
  group

theorem word_old {a b c d e v : Aut B}
    (p : P.Agree S (word a b c d e) v)
    (kb : P.Keep S b) (kc : P.Keep S c) (kd : P.Keep S d) (kv : P.Keep S v) :
    P.Agree S (b⁻¹ * a⁻¹ * v * d⁻¹ * b * c) e := by
  have l := ((((P.agree_self S (b⁻¹ * a⁻¹)).mul p.symm
    (show P.Keep S (word a b c d e) from by
      exact p.keep kv)).mul
      (P.agree_self S d⁻¹) kd.inv).mul (P.agree_self S b) kb).mul (P.agree_self S c) kc
  have w : b⁻¹ * a⁻¹ * word a b c d e * d⁻¹ * b * c = e := by
    unfold word
    group
  rw [w] at l
  exact l

theorem row {J : Type} (i : J) (m l q : J → Aut B)
    (qi : q i = 1) (st : S ⊆ T) (small : #T < #I)
    (kg : P.Keep S g)
    (ms : ∀ j, P.Keep S (m j)) (ls : ∀ j, P.Keep S (l j))
    (mt : ∀ j, P.Keep T (m j)) (lt : ∀ j, P.Keep T (l j)) (qt : ∀ j, P.Keep T (q j))
    (old : ∀ j, P.Agree S (word (q j) g (m i) (l i) (m j)) (l j)) :
    ∃ (r : Aut B) (m' l' : J → Aut B),
      P.Agree S r g ∧ (∀ j, P.Agree T (m' j) (m j)) ∧ (∀ j, P.Agree T (l' j) (l j)) ∧
      ∀ j, word (q j) r (m' i) (l' i) (m' j) = l' j := by
  classical
  obtain ⟨U,r,du,er,eu⟩ := move st small kg
  obtain ⟨a,am,af⟩ := separate (mt i)
  let v (j : J) := r⁻¹ * (q j)⁻¹ * l j * (l i)⁻¹ * r * a
  have ka : P.Keep (S ∪ U) a :=
    Keep.join (du.mono_right st).symm ((am.sub st).keep (ms i)) (af.away du).keep
  have va : ∀ j, P.Keep (S ∪ U) (v j) := by
    intro j b
    unfold v
    simp only [mul_at,un_image eu,(qt j).inv _,lt j _,(lt i).inv _,on_image eu,ka _]
  have ve : ∀ j, P.Agree S (v j) (m j) := by
    intro j
    have t := (word_congr (P.agree_self S (q j)) er (am.sub st)
      (P.agree_self S (l i)) (P.agree_self S (m j)) kg (ms i) (ls i) (ms j)).trans (old j)
    exact word_old t (er.keep kg) ((am.sub st).keep (ms i)) (ls i) (ls j)
  have lift : ∀ j, ∃ z, P.Agree T z (m j) ∧ P.Agree (S ∪ U) z (v j) ∧ (j = i → z = a) := by
    intro j
    by_cases e : j = i
    · subst j
      have vi : v i = a := by
        unfold v
        rw [qi]
        group
      exact ⟨a,am,by rw [vi]; exact P.agree_self _ _,fun _ => rfl⟩
    obtain ⟨z,hz,kz⟩ := amalgamate st du (mt j) (ms j) (va j) (ve j)
    exact ⟨z,hz,kz,fun eq => (e eq).elim⟩
  choose m' me mv mi using lift
  let l' (j : J) := word (q j) r a (l i) (m' j)
  have li : l' i = l i := by
    unfold l'
    rw [qi,mi i rfl,word_diag]
  refine ⟨r,m',l',er,me,?_,fun j => by rw [mi i rfl,li]⟩
  intro j b hb
  have la := (lt i).atC hb
  have ra := (un_image eu _).mpr la
  have h := mv j _ (ka.inv.atC ra)
  change word (q j) r a (l i) (m' j) b = l j b
  have eq : word (q j) r a (l i) (v j) = l j := by
    unfold word v
    group
  exact (show word (q j) r a (l i) (m' j) b = word (q j) r a (l i) (v j) b from by
    unfold word
    simp only [mul_at]
    rw [h]).trans (by rw [eq])

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

theorem short_join (P : Product I B) {α : Type} {s t : Set α} (p : #s < #I) (q : #t < #I) :
    #↥(s ∪ t) < #I :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt P.inac.aleph0_lt.le p q)

theorem short_insert (P : Product I B) {α : Type} (a : α) {s : Set α} (p : #s < #I) :
    #↥(insert a s) < #I :=
  mk_insert_le.trans_lt (add_lt_of_lt P.inac.aleph0_lt.le p (one_lt_aleph0.trans P.inac.aleph0_lt))

theorem short_many (P : Product I B) {α J : Type} {D : J → Set α}
    (c : #J < #I) (d : ∀ j, #(D j) < #I) : #(⋃ j, D j) < #I :=
  (card_iUnion_lt_iff_forall_of_isRegular P.inac.isRegular c).mpr d

theorem short_closed (P : Product I B) (i : I) : #(Iic i) < #I := by
  have e : Iic i = insert i (Iio i) := by
    ext x
    exact le_iff_eq_or_lt
  rw [e]
  exact P.short_insert _ (P.initial i)

theorem short_bound (P : Product I B) (s : #S < #I) : ∃ i, S ⊆ Iio i := by
  by_contra h
  have e : (⋃ j : S, Iic j.val) = Set.univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hi
    apply h
    refine ⟨i,fun a ha => ?_⟩
    exact lt_of_not_ge fun l => hi (mem_iUnion.mpr ⟨⟨a,ha⟩,l⟩)
  have r := P.short_many (D := fun j : S => Iic j.val) s fun j => P.short_closed _
  rw [e,mk_univ] at r
  exact lt_irrefl _ r

theorem common_support (P : Product I B) {J : Type} (s : #J < #I) (a : J → B) :
    ∃ S : Set I, #S < #I ∧ ∀ j, a j ∈ P.C S := by
  choose F u v using fun j => P.support (a j)
  exact ⟨_,P.short_many s u,fun j => P.mono (subset_iUnion F j) (v j)⟩

theorem omega_small (P : Product I B) : #ℕ < #I := by
  rw [mk_nat]
  exact P.inac.aleph0_lt

theorem sequence_bound (P : Product I B) : #(ℕ → B) ≤ #I := by
  let D (i : I) := {a : ℕ → B | ∀ j, a j ∈ P.C (Iio i)}
  have full : (⋃ i, D i) = Set.univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨S,s,t⟩ := P.common_support P.omega_small a
    obtain ⟨i,h⟩ := P.short_bound s
    exact mem_iUnion.mpr ⟨i,fun j => P.mono h (t j)⟩
  have size : ∀ i, #(D i) < #I := by
    intro i
    let code : D i → (ℕ → P.C (Iio i)) := fun a j => ⟨a.val j,a.property j⟩
    have inj : Function.Injective code := fun a b e => Subtype.ext (funext fun j =>
      congrArg Subtype.val (congrFun e j))
    refine (mk_le_of_injective inj).trans_lt ?_
    rw [← power_def]
    have s := P.size (P.initial i)
    apply lt_of_le_of_lt (power_le_power_right (cantor _).le)
    rw [← power_mul]
    exact P.inac.isStrongLimit.isStrongPrelimit
      (mul_lt_of_lt P.inac.aleph0_lt.le s P.omega_small)
  have l := mk_iUnion_le D
  rw [full,mk_univ] at l
  have u : (⨆ i, #(D i)) ≤ #I := ciSup_le' fun i => (size i).le
  calc
    _ ≤ _ := l
    _ ≤ #I * #I := mul_le_mul_right u _
    _ = _ := mul_eq_self P.inac.aleph0_lt.le

theorem invariant (P : Product I B) {E : Set (Aut B)}
    (s : #S < #I) (z : #E < #I) :
    ∃ T : Set I, #T < #I ∧ S ⊆ T ∧ ∀ g ∈ E, P.Keep T g := by
  choose A small cover using P.support
  let next (D : Set I) := D ∪ ⋃ g : E, ⋃ b : P.C D,
    (A (g.val b.val) ∪ A (g.val⁻¹ b.val))
  let D : ℕ → Set I := Nat.rec S (fun _ d => next d)
  have m : Monotone D := monotone_nat_of_le_succ fun _ => subset_union_left
  have d : ∀ n, #↥(D n) < #I := by
    intro n
    induction n with
    | zero => exact s
    | succ n ih =>
      change #↥(next (D n)) < #I
      exact P.short_join ih (P.short_many z fun _ => P.short_many (P.size ih) fun _ =>
        P.short_join (small _) (small _))
  let T := ⋃ n, D n
  refine ⟨T,P.short_many P.omega_small d,subset_iUnion D 0,?_⟩
  intro f hf
  have h : ∀ g : Aut B, (g = f ∨ g = f⁻¹) → ∀ b ∈ P.C T, g b ∈ P.C T := by
    intro g e b hb
    refine map_span (P.chain_sub D) (fun _ => chain_dense m) ?_ hb
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    apply P.mono (subset_iUnion D (n+1))
    refine P.mono ?_ (cover (g x))
    intro i hi
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨⟨f,hf⟩,mem_iUnion.mpr ⟨⟨x,hn⟩,?_⟩⟩
    rcases e with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr hi
  exact kept (h f (.inl rfl)) (h f⁻¹ (.inr rfl))

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {a b c d : I → Bool} {i j : I}

abbrev Lab (i : I) := Iio i → Bool
abbrev Slot (i : I) := (#(Lab i)).ord.ToType
abbrev Node (I : Type) [LinearOrder I] := Σₗ i : I, Slot i

noncomputable def num (i : I) : Lab i ≃ Slot i :=
  Classical.choice (Cardinal.eq.mp (mk_ord_toType _).symm)

def seg (a : I → Bool) (i : I) : Lab i := fun j => a j.val
def readLab (u : Lab i) (k : I) := if h : k < i then u ⟨k,h⟩ else false
noncomputable def node (a : I → Bool) (i : I) : Node I := ⟨i,num i (seg a i)⟩
noncomputable def path (t : Node I) := readLab ((num t.1).symm t.2)

theorem seg_read (u : Lab i) : seg (readLab u) i = u := by
  funext k
  exact dif_pos k.property

theorem path_at (t : Node I) : node (path t) t.1 = t := by
  obtain ⟨i,u⟩ := t
  change (⟨i,num i (seg (readLab ((num i).symm u)) i)⟩ : Node I) = ⟨i,u⟩
  rw [seg_read,Equiv.apply_symm_apply]

theorem seg_eq : seg a i = seg b i ↔ EqOn a b (Iio i) :=
  ⟨fun e _ hj => congrFun e ⟨_,hj⟩,fun e => funext fun j => e j.property⟩

theorem node_eq : node a i = node b i ↔ EqOn a b (Iio i) := by
  constructor
  · intro e
    apply seg_eq.mp
    exact (num i).injective (eq_of_heq (Sigma.mk.inj e).2)
  · intro e
    unfold node
    rw [seg_eq.mpr e]

theorem level_le {r t : Node I} (e : r ≤ t) : r.1 ≤ t.1 := by
  rcases Sigma.Lex.le_def.mp e with h|⟨h,_⟩
  · exact h.le
  · exact h.le

theorem earlier {r t : Node I} (e : r.1 < t.1) : r < t := Sigma.Lex.lt_def.mpr (.inl e)

theorem node_lt (a : I → Bool) (e : i < j) : node a i < node a j := earlier e

theorem node_strict (a : I → Bool) : StrictMono (node a) := fun _ _ e => node_lt a e

theorem label_small (P : Product I B) (i : I) : #(Lab i) < #I := by
  change #(Iio i → Bool) < #I
  rw [← power_def]
  simpa using (P.inac.isStrongLimit.isStrongPrelimit (P.initial i))

theorem few_nodes (P : Product I B) (t : Node I) : #(Iio t) < #I := by
  let f : Iio t → Σ i : Iic t.1, Slot i.val :=
    fun r => ⟨⟨r.val.1,level_le (le_of_lt r.property)⟩,r.val.2⟩
  let g : (Σ i : Iic t.1, Slot i.val) → Node I := fun j => ⟨j.1.val,j.2⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (congrArg g e)
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_sigma]
  refine sum_lt_of_isRegular P.inac.isRegular (P.short_closed _) fun i => ?_
  unfold Slot
  rw [mk_ord_toType]
  exact P.label_small i.val

theorem nodes_wf [WellFoundedLT I] : WellFounded ((· < ·) : Node I → Node I → Prop) := by
  have aux : ∀ i : I, ∀ u : Slot i, Acc ((· < ·) : Node I → Node I → Prop) ⟨i,u⟩ := by
    intro i
    induction i using (wellFounded_lt (α := I)).induction with
    | h i ih =>
      intro u
      induction u using (wellFounded_lt (α := Slot i)).induction with
      | h u hu =>
        constructor
        rintro ⟨j,v⟩ hv
        rcases Sigma.Lex.lt_def.mp hv with l|⟨l,k⟩
        · exact ih _ l v
        · change j = i at l
          subst j
          exact hu v k
  exact ⟨fun ⟨i,u⟩ => aux i u⟩

structure Split (a b : I → Bool) (i : I) : Prop where
  same : EqOn a b (Iio i)
  diff : a i ≠ b i

theorem Split.symm (h : Split a b i) : Split b a i := ⟨h.same.symm,h.diff.symm⟩

theorem Split.unique (h : Split a b i) (k : Split a b j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (h.diff (k.same l)).elim
  · exact l
  · exact (k.diff (h.same l)).elim

theorem Split.restrict (e : Split a b i) (h : i < j)
    (u : EqOn a c (Iio j)) (v : EqOn b d (Iio j)) : Split c d i :=
  ⟨fun _ k => (u (lt_trans k h)).symm.trans ((e.same k).trans (v (lt_trans k h))),
    fun l => e.diff ((u h).trans (l.trans (v h).symm))⟩

theorem split_or_same [WellFoundedLT I] (a b : I → Bool) (i : I) :
    (∃ j : Iio i, Split a b j.val) ∨ EqOn a b (Iio i) := by
  classical
  by_cases h : EqOn a b (Iio i)
  · exact Or.inr h
  let D := {j | j < i ∧ a j ≠ b j}
  have ne : D.Nonempty := by
    by_contra l
    exact h fun j hj => Classical.byContradiction fun e => l ⟨j,hj,e⟩
  let w := wellFounded_lt (α := I)
  obtain ⟨l,k⟩ := (show w.min D ne < i ∧ a (w.min D ne) ≠ b (w.min D ne) from w.min_mem D ne)
  refine Or.inl ⟨⟨_,l⟩,?_,k⟩
  exact fun j hj => Classical.byContradiction fun e => w.not_lt_min D ⟨lt_trans hj l,e⟩ hj

def edge (a : I → Bool) (i : I) (g : Aut B) := if a i then (1 : Aut B) else g

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {a b c d : I → Bool} {i j : I}

structure Stage (I B : Type) [CompleteBooleanAlgebra B] where
  S : Set I
  h : Aut B
  g : Aut B
  m : (I → Bool) → Aut B
  l : (I → Bool) → Aut B

variable {H : Aut B → Prop} {r s t : Node I} {Y Z : Stage I B}

structure Valid (P : Product I B) (H : Aut B → Prop) (t : Node I) (Y : Stage I B) : Prop where
  size : #Y.S < #I
  index : t.1 ∈ Y.S
  outside : ¬ H Y.h
  fixes : P.Fix Y.S Y.h
  kg : P.Keep Y.S Y.g
  km : ∀ a, P.Keep Y.S (Y.m a)
  kl : ∀ a, P.Keep Y.S (Y.l a)
  cm : ∀ a b, EqOn a b (Iio t.1) → Y.m a = Y.m b
  cl : ∀ a b, EqOn a b (Iio t.1) → Y.l a = Y.l b

structure Link (P : Product I B) (s t : Node I) (Y Z : Stage I B) : Prop where
  grows : Y.S ⊆ Z.S
  km : P.Keep Z.S Y.h
  em : ∀ a, P.Agree Y.S (Z.m a) (Y.m a)
  el : ∀ a, P.Agree Y.S (Z.l a) (Y.l a)
  eg : ∀ a, node a s.1 = s → node a t.1 = t → P.Agree Y.S Z.g Y.g
  rule : ∀ a b, node a s.1 = s → node a t.1 = t → Split a b s.1 →
    P.Agree Z.S (word (edge a s.1 Y.h) Z.g (Z.m a) (Z.l a) (Z.m b)) (Z.l b)

def Coherent (P : Product I B) (H : Aut B → Prop) (A : Node I → Stage I B)
    (t : Node I) :=
  Valid P H t (A t) ∧ ∀ s, s < t → Link P s t (A s) (A t)

structure Past (P : Product I B) (H : Aut B → Prop) (A : Node I → Stage I B)
    (t : Node I) : Prop where
  ok : ∀ s, s < t → Valid P H s (A s)
  steps : ∀ r s, r < s → s < t → Link P r s (A r) (A s)

def before (A : Node I → Stage I B) (t : Node I) :=
  ⋃ j : Iio t, (A j.val).S

noncomputable def trunk (A : Node I → Stage I B) (a : I → Bool) (i : I) :=
  ⋃ j : Iio i, (A (node a j.val)).S

variable {A : Node I → Stage I B}

theorem Past.inc (D : Past P H A t) (l : r ≤ s) (u : s < t) : (A r).S ⊆ (A s).S := by
  rcases l.eq_or_lt with e|e
  · exact e ▸ Subset.rfl
  · exact (D.steps _ _ e u).grows

theorem Past.kept (D : Past P H A t) (p : r < t) (u : s < t) :
    P.Keep (A s).S (A r).h := by
  rcases lt_or_ge r s with l|l
  · exact (D.steps _ _ l u).km
  · exact ((D.ok _ p).fixes.sub (D.inc l p)).keep

theorem prior (A : Node I → Stage I B) (u : r < t) : (A r).S ⊆ before A t :=
  subset_iUnion (fun j : Iio t => (A j.val).S) ⟨_,u⟩

theorem below (A : Node I → Stage I B) (a : I → Bool) (l : j < t.1) :
    (A (node a j)).S ⊆ trunk A a t.1 :=
  subset_iUnion (fun k : Iio t.1 => (A (node a k.val)).S) ⟨j,l⟩

theorem trunk_sub (A : Node I → Stage I B) (a : I → Bool) (t : Node I) :
    trunk A a t.1 ⊆ before A t :=
  iUnion_subset fun j => prior A (earlier (r := node a j.val) j.property)

theorem Past.spine (D : Past P H A t) (a : I → Bool) :
    Monotone (fun j : Iio t.1 => (A (node a j.val)).S) :=
  fun _ j l => D.inc ((node_strict a).monotone l) (earlier (r := node a j.val) j.property)

theorem Past.short (D : Past P H A t) : #↥(before A t) < #I :=
  P.short_many (P.few_nodes t) fun j => (D.ok _ j.property).size

theorem Past.patch (D : Past P H A t)
    (u : Stage I B → (I → Bool) → Aut B)
    (k : ∀ z Y, Valid P H z Y → ∀ a, P.Keep Y.S (u Y a))
    (c : ∀ z w Y Z, Link P z w Y Z → ∀ a, P.Agree Y.S (u Z a) (u Y a)) :
    ∃ v : (I → Bool) → Aut B, ∀ a s, s < t → P.Agree (A s).S (v a) (u (A s) a) := by
  have m : Monotone (fun i : Iio t => (A i.val).S) := fun _ j l => D.inc l j.property
  refine Classical.axiomOfChoice (β := fun _ : I → Bool => Aut B)
    (r := fun a v => ∀ s, s < t → P.Agree (A s).S v (u (A s) a)) ?_
  intro a
  have l : ∀ i j : Iio t, i ≤ j → P.Agree (A i.val).S (u (A j.val) a) (u (A i.val) a) := by
    intro i j p
    rcases p.eq_or_lt with rfl|r
    · exact P.agree_self _ _
    · exact c _ _ _ _ (D.steps _ _ r j.property) a
  obtain ⟨v,_,_,h⟩ := glue m (fun i => u (A i.val) a)
    (fun i => k _ _ (D.ok _ i.property) a) l
  exact ⟨v, fun s p => h ⟨s,p⟩⟩

theorem Past.axis (D : Past P H A t) (a : I → Bool) :
    ∃ g, P.Keep (trunk A a t.1) g ∧
    ∀ j, j < t.1 → P.Agree (A (node a j)).S g (A (node a j)).g := by
  let u := fun i : Iio t.1 => (A (node a i.val)).g
  have l : ∀ i j : Iio t.1, i ≤ j → P.Agree (A (node a i.val)).S (u j) (u i) := by
    intro i j p
    rcases p.eq_or_lt with rfl|r
    · exact P.agree_self _ _
    · exact (D.steps _ _ (node_lt a r) (earlier j.property)).eg a rfl rfl
  obtain ⟨v,k,_,h⟩ := glue (D.spine a) u
    (fun i => (D.ok (node a i.val) (earlier i.property)).kg) l
  exact ⟨v,k,fun j p => h ⟨j,p⟩⟩

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {a b c d : I → Bool} {i j : I}

variable {H : Aut B → Prop} {r s t : Node I} {Y Z : Stage I B}
variable {A : Node I → Stage I B} {m l : (I → Bool) → Aut B}

structure Ready (P : Product I B) (H : Aut B → Prop) (A : Node I → Stage I B)
    (t : Node I) (a : I → Bool) (m l : (I → Bool) → Aut B) (g : Aut B) : Prop where
  past : Past P H A t
  kg : P.Keep (trunk A a t.1) g
  eg : ∀ j, j < t.1 → P.Agree (A (node a j)).S g (A (node a j)).g
  em : ∀ b s, s < t → P.Agree (A s).S (m b) ((A s).m b)
  el : ∀ b s, s < t → P.Agree (A s).S (l b) ((A s).l b)

theorem Past.prepare (D : Past P H A t) (a : I → Bool) :
    ∃ m l g, Ready P H A t a m l g := by
  obtain ⟨m,em⟩ := D.patch Stage.m (fun _ _ v => v.km) (fun _ _ _ _ v => v.em)
  obtain ⟨l,el⟩ := D.patch Stage.l (fun _ _ v => v.kl) (fun _ _ _ _ v => v.el)
  obtain ⟨g,kg,eg⟩ := D.axis a
  exact ⟨m,l,g,D,kg,eg,em,el⟩


theorem Ready.km (R : Ready P H A t a m l g) (b : I → Bool) : P.Keep (trunk A a t.1) (m b) :=
  Keep.union (R.past.spine a) fun i =>
    (R.em b _ (earlier (r := node a i.val) i.property)).keep ((R.past.ok _ (earlier (r := node a i.val) i.property)).km b)

theorem Ready.kl (R : Ready P H A t a m l g) (b : I → Bool) : P.Keep (trunk A a t.1) (l b) :=
  Keep.union (R.past.spine a) fun i =>
    (R.el b _ (earlier (r := node a i.val) i.property)).keep ((R.past.ok _ (earlier (r := node a i.val) i.property)).kl b)

theorem mark_fixed (a : I → Bool) (i : I) (h : P.Fix S f) :
    P.Agree S (edge a i f) 1 := by
  unfold edge
  split
  · exact P.agree_self _ _
  · exact h

theorem mark_kept (a : I → Bool) (i : I) (h : P.Keep S f) :
    P.Keep S (edge a i f) := by
  unfold edge
  split
  · exact P.keep_one _
  · exact h

theorem inactive (v : Valid P H s Y) (e : EqOn a b (Iio s.1)) (fix : P.Agree Y.S h 1) :
    P.Agree Y.S (word h Y.g (Y.m a) (Y.l a) (Y.m b)) (Y.l b) := by
  rw [v.cm a b e,v.cl a b e]
  have w := word_congr fix (P.agree_self _ Y.g) (P.agree_self _ (Y.m b))
    (P.agree_self _ (Y.l b)) (P.agree_self _ (Y.m b)) v.kg (v.km b) (v.kl b) (v.km b)
  rw [word_diag] at w
  exact w

theorem Ready.restrict (R : Ready P H A t a m l g)
    (u : j < t.1) (b : I → Bool) (h : Aut B)
    (eq : P.Agree (A (node a j)).S
      (word h (A (node a j)).g ((A (node a j)).m a) ((A (node a j)).l a)
        ((A (node a j)).m b)) ((A (node a j)).l b)) :
    P.Agree (A (node a j)).S (word h g (m a) (l a) (m b)) (l b) := by
  have s : node a j < t := earlier u
  have v := R.past.ok _ s
  have w := word_congr (P.agree_self _ h) (R.eg j u) (R.em a _ s)
    (R.el a _ s) (R.em b _ s) v.kg (v.km a) (v.kl a) (v.km b)
  exact w.trans (eq.trans (R.el b _ s).symm)

theorem Ready.same (R : Ready P H A t a m l g) (e : EqOn a b (Iio t.1)) :
    P.Agree (trunk A a t.1) (word 1 g (m a) (l a) (m b)) (l b) := by
  apply Agree.union (R.past.spine a)
  intro j
  apply R.restrict j.property
  exact inactive (R.past.ok _ (earlier j.property))
    (e.mono (Iio_subset_Iio j.property.le)) (P.agree_self _ _)

theorem Ready.different (R : Ready P H A t a m l g)
    (p : i < t.1) (e : Split a b i) :
    P.Agree (trunk A a t.1)
      (word (edge a i (A (node a i)).h) g (m a) (l a) (m b)) (l b) := by
  apply Agree.union (R.past.spine a)
  intro j
  apply R.restrict j.property
  have s : node a j.val < t := earlier j.property
  rcases lt_or_ge i j.val with u|u
  · exact (R.past.steps _ _ (node_lt a u) s).rule a b rfl rfl e
  · have h : node a i < t := earlier p
    exact inactive (R.past.ok _ s) (e.same.mono (Iio_subset_Iio u))
      (mark_fixed _ _ ((R.past.ok _ h).fixes.sub (R.past.inc ((node_strict a).monotone u) h)))

/-- Choose the multiplier from the first split. -/
theorem Ready.pick [WellFoundedLT I] (R : Ready P H A t a m l g)
    (keep : ∀ s, s < t → P.Keep T (A s).h) (b : I → Bool) :
    ∃ q, P.Keep T q ∧ P.Agree (trunk A a t.1) (word q g (m a) (l a) (m b)) (l b) ∧
      (EqOn a b (Iio t.1) → q = 1) ∧
      ∀ i, i < t.1 → Split a b i → q = edge a i (A (node a i)).h := by
  rcases split_or_same a b t.1 with ⟨j,e⟩|e
  · refine ⟨_,mark_kept a j.val (keep (node a j.val) (earlier j.property)),
      R.different j.property e,fun k => (e.diff (k j.property)).elim,?_⟩
    intro i _ u
    rw [u.unique e]
  · exact ⟨1,P.keep_one _,R.same e,fun _ => rfl,fun _ p u => (u.diff (e p)).elim⟩

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {a b c d : I → Bool} {i j : I}

variable {H : Aut B → Prop} {r s t : Node I} {Y Z : Stage I B}
variable {A : Node I → Stage I B} {m l : (I → Bool) → Aut B}

theorem Past.capture (_D : Past P H A t) (m l : Lab t.1 → Aut B) (g : Aut B)
    (s : #S < #I) :
    ∃ T : Set I, #T < #I ∧ S ⊆ T ∧ P.Keep T g ∧
      (∀ j, P.Keep T (m j)) ∧ (∀ j, P.Keep T (l j)) ∧
      (∀ r, r < t → P.Keep T (A r).h) := by
  let h := fun r : Iio t => (A r.val).h
  have sh := (mk_range_le (f := h)).trans_lt (P.few_nodes t)
  have sm := (mk_range_le (f := m)).trans_lt (P.label_small _)
  have sl := (mk_range_le (f := l)).trans_lt (P.label_small _)
  have e := P.short_insert g (P.short_join sh (P.short_join sm sl))
  obtain ⟨T,u,v,k⟩ := P.invariant s e
  refine ⟨T,u,v,k g (Or.inl rfl),?_,?_,?_⟩
  · exact fun j => k (m j) (.inr (.inr (.inl (mem_range_self j))))
  · exact fun j => k (l j) (.inr (.inr (.inr (mem_range_self j))))
  · exact fun r p => k _ (.inr (.inl ⟨⟨r,p⟩,rfl⟩))

/-- One visit per node suffices. The column maps grow on the entire
lexicographic history. The row map need only grow on its own path. -/
structure Visit (P : Product I B) (A : Node I → Stage I B) (t : Node I)
    (r : Aut B) (M L : Lab t.1 → Aut B) : Prop where
  cm : ∀ b s, s < t → P.Agree (A s).S (M (seg b t.1)) ((A s).m b)
  cl : ∀ b s, s < t → P.Agree (A s).S (L (seg b t.1)) ((A s).l b)
  cg : ∀ s, s < t → ∀ a, node a s.1 = s → node a t.1 = t → P.Agree (A s).S r (A s).g
  rule : ∀ s, s < t → ∀ a b, node a s.1 = s → node a t.1 = t → Split a b s.1 →
    word (edge a s.1 (A s).h) r (M (seg a t.1)) (L (seg a t.1)) (M (seg b t.1)) =
      L (seg b t.1)

theorem ancestor (u : s < t) (v : node a s.1 = s) (w : node a t.1 = t) : s.1 < t.1 := by
  refine lt_of_le_of_ne (level_le u.le) fun e => u.ne ?_
  exact v.symm.trans ((congrArg (node a) e).trans w)

theorem seen (b : I → Bool) (i : I) : EqOn b (readLab (seg b i)) (Iio i) :=
  seg_eq.mp (seg_read _).symm

set_option maxHeartbeats 650000 in
theorem Past.visit [WellFoundedLT I] (D : Past P H A t) :
    ∃ r M L, Visit P A t r M L := by
  let η := (num t.1).symm t.2
  let a := readLab η
  have atn : node a t.1 = t := path_at t
  obtain ⟨m,l,g,R⟩ := D.prepare a
  let m0 := fun j : Lab t.1 => m (readLab j)
  let l0 := fun j : Lab t.1 => l (readLab j)
  obtain ⟨T,small,bt,_,mt,lt,keep⟩ := D.capture m0 l0 g D.short
  choose q qt old ident atSplit using fun j : Lab t.1 => R.pick keep (readLab j)
  have qi : q η = 1 := ident η (eqOn_refl _ _)
  obtain ⟨r,M,L,rg,me,le,w⟩ :=
    row η m0 l0 q qi ((trunk_sub A a t).trans bt) small R.kg
      (fun j => R.km (readLab j)) (fun j => R.kl (readLab j)) mt lt qt old
  have ca : ∀ b, node b t.1 = t → EqOn b a (Iio t.1) :=
    fun b y => node_eq.mp (y.trans atn.symm)
  have ha : ∀ b, node b t.1 = t → seg b t.1 = η :=
    fun b y => (seg_eq.mpr (ca b y)).trans (seg_read η)
  have cb : ∀ s, s < t → ∀ b, node b s.1 = s → node b t.1 = t → node a s.1 = s := by
    intro s u b v y
    exact (node_eq.mpr ((ca _ y).symm.mono (Iio_subset_Iio (level_le u.le)))).trans v
  refine ⟨r,M,L,?_,?_,?_,?_⟩
  · intro b s u
    have z := (me (seg b t.1)).sub ((prior A u).trans bt)
    have e := (D.ok s u).cm (readLab (seg b t.1)) b
      ((seen b _).symm.mono (Iio_subset_Iio (level_le u.le)))
    exact z.trans (by rw [← e]; exact R.em _ _ u)
  · intro b s u
    have z := (le (seg b t.1)).sub ((prior A u).trans bt)
    have e := (D.ok s u).cl (readLab (seg b t.1)) b
      ((seen b _).symm.mono (Iio_subset_Iio (level_le u.le)))
    exact z.trans (by rw [← e]; exact R.el _ _ u)
  · intro s u b v y
    have p := ancestor u v y
    have eq := (rg.sub (below (t := t) A a p)).trans (R.eg _ p)
    rw [cb s u b v y] at eq
    exact eq
  · intro s u b c v y e
    have p := ancestor u v y
    have d := e.restrict p (ca b y) (seen c t.1)
    have z := atSplit (seg c t.1) s.1 p d
    rw [cb s u b v y] at z
    have h : edge a s.1 (A s).h = edge b s.1 (A s).h := by
      unfold edge
      rw [ca _ y p]
    rw [h] at z
    rw [ha b y,← z]
    exact w _

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {a b c d : I → Bool} {i j : I}

variable {H : Aut B → Prop} {r s t : Node I} {Y Z : Stage I B}
variable {A : Node I → Stage I B} {m l : (I → Bool) → Aut B}

/-- Recursion with validity at a point and compatibility on pairs. -/
theorem system {J Z : Type} [LT J] [Nonempty Z] (wf : WellFounded ((· < ·) : J → J → Prop))
    (V : J → Z → Prop) (L : J → J → Z → Z → Prop)
    (step : ∀ t (A : J → Z), (∀ s, s < t → V s (A s) ∧ ∀ r, r < s → L r s (A r) (A s)) →
      ∃ y, V t y ∧ ∀ s, s < t → L s t (A s) y)
    [IsTrans J (· < ·)] :
    ∃ A : J → Z, ∀ t, V t (A t) ∧ ∀ s, s < t → L s t (A s) (A t) := by
  classical
  let R (t : J) (A : J → Z) (y : Z) := V t y ∧ ∀ s, s < t → L s t (A s) y
  let next (t : J) (f : ∀ s, s < t → Z) :=
    let A := fun s => if e : s < t then f s e else Classical.arbitrary Z
    if h : ∃ y, R t A y then Classical.choose h else Classical.arbitrary Z
  let A := wf.fix (C := fun _ => Z) next
  refine ⟨A,?_⟩
  intro t
  induction t using wf.induction with
  | h t ih =>
    let U := fun s => if _e : s < t then A s else Classical.arbitrary Z
    have same : ∀ s, s < t → U s = A s := fun _ h => dif_pos h
    have ex : ∃ y, R t U y := by
      apply step
      intro s hs
      rw [same s hs]
      exact ⟨(ih s hs).1,fun r hr => by
        rw [same r (_root_.trans hr hs)]
        exact (ih s hs).2 r hr⟩
    have e : A t = Classical.choose ex := by
      change wf.fix next t = _
      rw [WellFounded.fix_eq]
      exact dif_pos ex
    rw [e]
    have v := Classical.choose_spec ex
    exact ⟨v.1,fun s p => by rw [← same s p]; exact v.2 s p⟩

def Escapes (P : Product I B) (H : Aut B → Prop) :=
  ∀ S : Set I, #S < #I → ∃ h, P.Fix S h ∧ ¬ H h

theorem tree [WellFoundedLT I] (e : P.Escapes H) : ∃ A, ∀ t, Coherent P H A t := by
  have : Nonempty (Stage I B) := ⟨⟨∅,1,1,fun _ => 1,fun _ => 1⟩⟩
  apply system nodes_wf (Valid P H) (Link P)
  intro t A w
  have D : Past P H A t := ⟨fun s u => (w s u).1, fun r s l u => (w s u).2 r l⟩
  obtain ⟨r,M,L,V⟩ := D.visit
  obtain ⟨T,small,bt,kg,km,kl,kh⟩ := D.capture M L r (P.short_insert t.1 D.short)
  obtain ⟨h,hf,bad⟩ := e T small
  let Y : Stage I B := ⟨T,h,r,fun a => M (seg a t.1),fun a => L (seg a t.1)⟩
  refine ⟨Y,⟨small,bt (mem_insert _ _),bad,hf,kg,fun a => km _,fun a => kl _,
    fun a b p => congrArg M (seg_eq.mpr p),fun a b p => congrArg L (seg_eq.mpr p)⟩,?_⟩
  intro s u
  refine ⟨(prior A u).trans ((subset_insert _ _).trans bt),kh s u,
    fun b => V.cm b s u,fun b => V.cl b s u,V.cg s u,?_⟩
  intro a b ha y d x _
  exact DFunLike.congr_fun (V.rule s u a b ha y d) x

structure Whole (P : Product I B) (H : Aut B → Prop) (A : Node I → Stage I B) : Prop where
  ok : ∀ t, Valid P H t (A t)
  link : ∀ s t, s < t → Link P s t (A s) (A t)

theorem Whole.maps (D : Whole P H A)
    (u : Stage I B → (I → Bool) → Aut B)
    (k : ∀ z Y, Valid P H z Y → ∀ a, P.Keep Y.S (u Y a))
    (c : ∀ z w Y Z, Link P z w Y Z → ∀ a, P.Agree Y.S (u Z a) (u Y a))
    (a : I → Bool) : ∃ v, ∀ t, P.Agree (A t).S v (u (A t) a) := by
  have m : Monotone (fun i => (A i).S) := by
    intro i j p
    rcases p.eq_or_lt with rfl|p
    · exact Subset.rfl
    · exact (D.link i j p).grows
  have l : ∀ i j, i ≤ j → P.Agree (A i).S (u (A j) a) (u (A i) a) := by
    intro i j p
    rcases p.eq_or_lt with rfl|r
    · exact P.agree_self _ _
    · exact c _ _ _ _ (D.link i j r) a
  obtain ⟨v,_,_,h⟩ := glue m (fun i => u (A i) a) (fun i => k _ _ (D.ok _) a) l
  exact ⟨v,h⟩

theorem Whole.branch (D : Whole P H A) (a : I → Bool) :
    ∃ v, ∀ i, P.Agree (A (node a i)).S v (A (node a i)).g := by
  have m : Monotone (fun i => (A (node a i)).S) := by
    intro i j p
    rcases p.eq_or_lt with rfl|p
    · exact Subset.rfl
    · exact (D.link _ _ (node_lt a p)).grows
  have l : ∀ i j, i ≤ j →
      P.Agree (A (node a i)).S (A (node a j)).g (A (node a i)).g := by
    intro i j p
    rcases p.eq_or_lt with rfl|r
    · exact P.agree_self _ _
    · exact (D.link _ _ (node_lt a r)).eg a rfl rfl
  obtain ⟨v,_,_,h⟩ := glue m (fun i => (A (node a i)).g) (fun i => (D.ok _).kg) l
  exact ⟨v,h⟩

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {a b c d : I → Bool} {i j : I}

variable {H : Aut B → Prop} {r s t : Node I} {Y Z : Stage I B}
variable {A : Node I → Stage I B} {m l : (I → Bool) → Aut B}

theorem Whole.large (D : Whole P H A) (a : I → Bool) (i : I) (x : B) :
    ∃ j, i < j ∧ x ∈ P.C (A (node a j)).S := by
  obtain ⟨S,s,hx⟩ := P.support x
  obtain ⟨j,p⟩ := P.short_bound (P.short_insert i s)
  refine ⟨j,p (mem_insert _ _),P.mono ?_ hx⟩
  intro k hk
  have u : k < j := p (mem_insert_of_mem i hk)
  exact (D.link _ _ (node_lt a u)).grows (D.ok (node a k)).index

theorem Whole.equations (D : Whole P H A) :
    ∃ (G M L : (I → Bool) → Aut B), ∀ a b i, Split a b i →
      word (edge a i (A (node a i)).h) (G a) (M a) (L a) (M b) = L b := by
  choose G eg using D.branch
  choose M em using D.maps Stage.m (fun _ _ v => v.km) (fun _ _ _ _ v => v.em)
  choose L el using D.maps Stage.l (fun _ _ v => v.kl) (fun _ _ _ _ v => v.el)
  refine ⟨G,M,L,?_⟩
  intro a b i e
  apply OrderIso.ext
  funext x
  obtain ⟨j,u,hx⟩ := D.large a i x
  let t := node a j
  have v := D.ok t
  have k := (D.link _ _ (node_lt a u)).rule a b rfl rfl e
  have w := word_congr (P.agree_self _ (edge a i (A (node a i)).h)) (eg a j)
    (em a t) (el a t) (em b t) v.kg (v.km a) (v.kl a) (v.km b)
  exact (w.trans (k.trans (el b t).symm)) x hx

theorem commutator {p q u v : Aut B}
    (hw : word h g p u q = v) (kw : word 1 f q v p = u) :
    h = (u * v⁻¹)⁻¹ * (g * f⁻¹) * (u * v⁻¹) * (g * f⁻¹)⁻¹ := by
  unfold word at *
  have e : q * p⁻¹ = f⁻¹ * v * u⁻¹ * f := by
    rw [← kw]
    group
  calc
    h = v * u⁻¹ * g * (q * p⁻¹)⁻¹ * g⁻¹ := by rw [← hw]; group
    _ = _ := by rw [e]; group

theorem first_split [WellFoundedLT I] (e : a ≠ b) : ∃ i, Split a b i := by
  let D := {j | a j ≠ b j}
  have ne : D.Nonempty := by
    by_contra p
    exact e (funext fun j => Classical.byContradiction fun k => p ⟨j,k⟩)
  let w := wellFounded_lt (α := I)
  exact ⟨w.min D ne,fun j hj => Classical.byContradiction fun u => w.not_lt_min D u hj,w.min_mem D ne⟩

theorem branches_repeat [WellFoundedLT I] (P : Product I B) {Y : Type}
    (c : #Y ≤ #I) (k : (I → Bool) → Y × Y) :
    ∃ a b i, Split a b i ∧ a i = false ∧ b i = true ∧ k a = k b := by
  have n : ¬ Function.Injective k := by
    intro inj
    have e := mk_le_of_injective inj
    rw [← power_def,mk_prod,lift_id] at e
    have e' : #Y * #Y ≤ #I :=
      (mul_le_mul_left c _).trans ((mul_le_mul_right c _).trans_eq
        (mul_eq_self P.inac.aleph0_lt.le))
    exact (cantor (#I)).not_ge (by simpa using e.trans e')
  obtain ⟨a,b,eq,ne⟩ : ∃ a b, k a = k b ∧ a ≠ b := by
    by_contra e
    exact n fun a b h => Classical.byContradiction fun t => e ⟨a,b,h,t⟩
  obtain ⟨i,d⟩ := first_split ne
  cases ha : a i <;> cases hb : b i
  · exact (d.diff (ha.trans hb.symm)).elim
  · exact ⟨a,b,i,d,ha,hb,eq⟩
  · exact ⟨b,a,i,d.symm,hb,ha,eq.symm⟩
  · exact (d.diff (ha.trans hb.symm)).elim

/-- The subgroup need not be closed. A color is a right coset, or
any refinement of such a coloring still using at most k colors. -/
theorem small_index [WellFoundedLT I] (P : Product I B) {Y : Type} (c : #Y ≤ #I)
    (k : Aut B → Y) (colored : ∀ u v, k u = k v → H (u * v⁻¹))
    (inv : ∀ u, H u → H u⁻¹) (mul : ∀ u v, H u → H v → H (u*v)) :
    ∃ S : Set I, #S < #I ∧ ∀ u, P.Fix S u → H u := by
  classical
  by_contra n
  have e : P.Escapes H := by
    intro S s
    by_contra l
    exact n ⟨S,s,fun u f => Classical.byContradiction fun bad => l ⟨u,f,bad⟩⟩
  obtain ⟨A,t⟩ := tree e
  have D : Whole P H A := ⟨fun i => (t i).1,fun r s h => (t s).2 r h⟩
  obtain ⟨G,M,L,w⟩ := D.equations
  obtain ⟨a,b,i,d,ha,hb,z⟩ := P.branches_repeat c fun a => (k (G a),k (L a))
  have u := w a b i d
  have v := w b a i d.symm
  simp only [edge,ha,hb,Bool.false_eq_true,if_false,if_true] at u v
  apply (D.ok (node a i)).outside
  rw [commutator u v]
  have p := colored _ _ (congrArg Prod.fst z)
  have q := colored _ _ (congrArg Prod.snd z)
  exact mul _ _ (mul _ _ (mul _ _ (inv _ q) p) q) (inv _ p)

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {X : Type} {A : Family B X} {z w : X} {a b c : B}

theorem pass {u v w : X} (r : b ≤ A.eqv u v) (s : b ≤ A.eqv v w) : b ≤ A.eqv u w :=
  (le_inf r s).trans (A.trans _ _ _)

theorem names_bound (P : Product I B) (A : Family B X) : #X ≤ #I := by
  obtain ⟨e,l⟩ := A.count
  let f := fun x n => A.eqv x (e n)
  have inj : Function.Injective f := by
    intro x y h
    apply A.sep
    apply top_unique
    rw [← l x]
    apply iSup_le
    intro i
    apply pass (v := e i) le_rfl
    rw [A.symm (e i) y]
    exact (congrFun h i).le
  exact (mk_le_of_injective inj).trans P.sequence_bound

def Supported (P : Product I B) (A : Family B X) (S : Set I) (z : X) :=
  ∀ u, P.Fix S u → A.act u z = z

theorem Supported.more (s : P.Supported A S z) (l : S ⊆ T) : P.Supported A T z :=
  fun u e => s u (e.sub l)

theorem Supported.same (s : P.Supported A S z) (e : P.Agree S g h) :
    A.act g z = A.act h z := by
  have p := congrArg (A.act h) (s _ (fix_eq e))
  rwa [← A.comp, mul_inv_cancel_left] at p

theorem Supported.move (s : P.Supported A S z) (e : g '' P.C S = P.C T) :
    P.Supported A T (A.act g z) := by
  intro u p
  rw [← A.comp]
  exact s.same fun b hb => p _ ((on_image e b).mpr hb)

theorem short_support [WellFoundedLT I] (P : Product I B) (A : Family B X) (z : X) :
    ∃ S : Set I, #S < #I ∧ P.Supported A S z := by
  let H : Aut B → Prop := fun g => A.act g z = z
  apply P.small_index (H := H) (P.names_bound A) (fun g => A.act g⁻¹ z)
  · intro u v e
    change A.act (u*v⁻¹) z = z
    rw [A.comp,← e,← A.comp,mul_inv_cancel,A.unit]
  · intro u p
    change A.act u z = z at p
    have l := congrArg (A.act u⁻¹) p.symm
    rwa [← A.comp,inv_mul_cancel,A.unit] at l
  · intro u v p q
    exact (A.comp _ _ z).trans ((congrArg _ q).trans p)

theorem together [WellFoundedLT I] (P : Product I B) (A : Family B X) (z : X) (b : B)
    (e : ℕ → X) : ∃ S : Set I, #S < #I ∧ b ∈ P.C S ∧
      P.Supported A S z ∧ ∀ n, P.Supported A S (e n) := by
  choose F r c using fun n => P.short_support A (e n)
  obtain ⟨T,t,p⟩ := P.short_support A z
  obtain ⟨U,u,v⟩ := P.support b
  exact ⟨_,P.short_join u (P.short_join t (P.short_many P.omega_small r)),
    P.mono subset_union_left v,
    p.more (subset_union_left.trans subset_union_right),
    fun n => (c n).more ((subset_iUnion F n).trans
      (subset_union_right.trans subset_union_right))⟩

/-- An orbit is locally coherent at a iff its translates agree on
their overlaps. -/
def Stable (A : Family B X) (z : X) (a : B) :=
  ∀ g : Aut B, a ⊓ g a ≤ A.eqv z (A.act g z)

theorem covered (P : Product I B) (n : a ≠ ⊥) : (⨆ g : Aut B, g a) = ⊤ := by
  apply top_unique
  apply order_test
  intro p hp _
  obtain ⟨S,s,v⟩ := P.support a
  obtain ⟨T,t,w⟩ := P.support p
  obtain ⟨U,_,d,g,e,_⟩ := P.clone S T s t
  have k := P.independent (disjoint_union_right.mp d).2.symm w ((on_image e _).mpr v) hp (mapped g n)
  exact greater (inf_le_inf_left _ (le_iSup (fun g : Aut B => g a) g)) k

theorem fixed_name (P : Product I B) (p : Stable A z a) (n : a ≠ ⊥) :
    ∃ w, (∀ g, A.act g w = w) ∧ a ≤ A.eqv z w := by
  let D := Set.range fun g : Aut B => (g a,A.act g z)
  have coh : ∀ i ∈ D, ∀ j ∈ D, i.1 ⊓ j.1 ≤ A.eqv i.2 j.2 := by
    rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
    have k := g.monotone (p (g⁻¹*h))
    rw [g.map_inf,mul_at,at_inv,← A.cov,← A.comp,mul_inv_cancel_left] at k
    exact k
  obtain ⟨w,q⟩ := A.mix D coh
  have r : ∀ g : Aut B, g a ≤ A.eqv w (A.act g z) := fun g => q _ (mem_range_self g)
  refine ⟨w,?_,?_⟩
  · intro g
    apply A.sep
    apply top_unique
    rw [← P.covered n]
    refine iSup_le fun h => pass (v := A.act h z) ?_ ?_
    · have u := g.monotone (r (g⁻¹*h))
      rwa [mul_at,at_inv,← A.cov,← A.comp,mul_inv_cancel_left] at u
    · rw [A.symm]
      exact r h
  · rw [A.symm]
    simpa only [one_at,A.unit] using r 1

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Product
variable {P : Product I B} {S T U : Set I} {f g h k : Aut B} {x y : B}

variable {X : Type} {A : Family B X} {z w : X} {a b c : B}

/-- A rectangular equality between independently supported names
makes the first side coherent under every change of coordinates. -/
theorem independent_agreement (s : #S < #I) (t : #T < #I) (d : Disjoint S T)
    (za : P.Supported A S z) (wc : P.Supported A T w)
    (ha : a ∈ P.C S) (hc : c ∈ P.C T) (nc : c ≠ ⊥)
    (e : a ⊓ c ≤ A.eqv z w) : Stable A z a := by
  intro g
  apply order_test
  intro b nb l
  obtain ⟨R,r,hb⟩ := P.support b
  have m : #↥({g} : Set (Aut B)) < #I := by
    rw [mk_singleton]
    exact one_lt_aleph0.trans P.inac.aleph0_lt
  obtain ⟨W,u,v,k⟩ := P.invariant (P.short_join s r) m
  have p : S ⊆ W := subset_union_left.trans v
  obtain ⟨f,fg,ff⟩ := separate (k g rfl)
  obtain ⟨U,_,du,h,move,fix⟩ := P.clone T W t u
  have dw := (disjoint_union_right.mp du).2
  have hs : P.Fix S h :=
    (show P.Fix (T ∪ U)ᶜ h from fix).away
      (disjoint_union_right.mpr ⟨d,dw.symm.mono_left p⟩)
  have fu := ff.away dw
  have hv := (on_image move _).mpr hc
  have n : b ⊓ h c ≠ ⊥ :=
    P.independent dw.symm (P.mono (subset_union_right.trans v) hb) hv nb (mapped h nc)
  have e₁ := h.monotone e
  rw [h.map_inf,hs a ha,← A.cov,za _ hs] at e₁
  have e₂ := f.monotone e₁
  rw [f.map_inf,fg _ (P.mono p ha),fu _ hv,← A.cov,za.same (fg.sub p),
    (wc.move move) f fu,A.symm] at e₂
  have t₁ := (inf_le_inf_right (h c) (l.trans inf_le_left)).trans e₁
  have t₂ := (inf_le_inf_right (h c) (l.trans inf_le_right)).trans e₂
  exact meets inf_le_left (pass t₁ t₂) n

theorem meeting (A : Family B X) (e : ℕ → X) (cover : ∀ z, (⨆ n, A.eqv z (e n)) = ⊤)
    (z : X) (g : Aut B) (nb : b ≠ ⊥) :
    ∃ n, b ⊓ A.eqv z (A.act g (e n)) ≠ ⊥ := by
  have d := congrArg g (cover (A.act g⁻¹ z))
  rw [g.map_iSup,g.map_top] at d
  simp only [← A.cov,← A.comp,mul_inv_cancel,A.unit] at d
  by_contra h
  apply nb
  calc
    b = b ⊓ ⊤ := by simp
    _ = _ := by
      rw [← d,inf_iSup_eq,iSup_eq_bot]
      exact fun n => Classical.byContradiction fun u => h ⟨n,u⟩

theorem local_name [WellFoundedLT I] (P : Product I B) (A : Family B X) (z : X)
    (nb : b ≠ ⊥) : ∃ a, a ≠ ⊥ ∧ a ≤ b ∧ Stable A z a := by
  obtain ⟨e,cover⟩ := A.count
  obtain ⟨S,s,hb,fz,fe⟩ := P.together A z b e
  obtain ⟨T,t,d,g,m,_⟩ := P.clone S S s s
  have dst := (disjoint_union_right.mp d).1.symm
  obtain ⟨n,k⟩ := meeting A e cover z g nb
  obtain ⟨R,r,u⟩ := P.support (b ⊓ A.eqv z (A.act g (e n)))
  let Q := (S ∪ R) \ T
  have q : #Q < #I := (mk_le_mk_of_subset sdiff_subset).trans_lt (P.short_join s r)
  have ds : S ⊆ Q := subset_sdiff.mpr ⟨subset_union_left,dst⟩
  have dr : R ⊆ Q ∪ T := by
    intro i hi
    by_cases p : i ∈ T
    · exact Or.inr p
    · exact Or.inl ⟨Or.inr hi,p⟩
  have dq : Disjoint Q T := disjoint_sdiff_left
  obtain ⟨a,ha,c,hc,na,nc,l⟩ := P.rectangles dq (P.mono dr u) k
  have n' := P.independent dq ha hc na nc
  have ab := l.trans inf_le_left
  refine ⟨a ⊓ b,meets inf_le_left ab n',inf_le_right,?_⟩
  refine independent_agreement q t dq (fz.more ds) ((fe n).move m)
    (P.infC ha (P.mono ds hb)) hc nc ?_
  exact (inf_le_inf_right _ inf_le_left).trans (l.trans inf_le_right)

end Product

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Collapse
variable {L : Collapse I B} {S T F D E : Set I} {x y : I → I} {a b c : B}

abbrev Ok (L : Collapse I B) := Legal I L.lab
noncomputable abbrev box (L : Collapse I B) := cylinder I B L.atom

theorem box_le (L : Collapse I B) (F : Set I) (x : I → I) {i : I} (hi : i ∈ F) :
    L.box F x ≤ L.atom i (x i) :=
  iInf_le_of_le i (iInf_le_of_le hi le_rfl)

theorem le_box (L : Collapse I B) (h : ∀ i ∈ F, b ≤ L.atom i (x i)) : b ≤ L.box F x :=
  le_iInf fun i => le_iInf (h i)

theorem box_sub (L : Collapse I B) (e : D ⊆ F) (p : EqOn x y D) :
    L.box F x ≤ L.box D y := by
  apply L.le_box
  intro i hi
  rw [← p hi]
  exact L.box_le _ _ (e hi)

theorem project (L : Collapse I B) (x : I → I) (S D : Set I) :
    L.box D x ≤ L.box (D ∩ S) x := L.box_sub inter_subset_left (eqOn_refl _ _)

theorem project₂ (L : Collapse I B) (x : I → I) (F : Set I) (S T : Set I) :
    L.box (F ∩ S) x ⊓ L.box (F ∩ T) x ≤ L.box (F ∩ (S ∪ T)) x := by
  apply L.le_box
  rintro i ⟨e,h|h⟩
  · exact inf_le_left.trans (L.box_le _ _ ⟨e,h⟩)
  · exact inf_le_right.trans (L.box_le _ _ ⟨e,h⟩)

theorem agree_of_meet (p : L.Ok x) (q : L.Ok y)
    (h : L.box F x ⊓ L.box D y ≠ ⊥) : EqOn x y (F ∩ D) := by
  intro i hi
  by_contra e
  apply h
  exact bot_unique ((inf_le_inf (L.box_le _ _ hi.1) (L.box_le _ _ hi.2)).trans
    (L.apart i _ _ (p i) (q i) e).le)

theorem meet_of_agree (p : L.Ok x) (q : L.Ok y) (u : F.Finite) (v : D.Finite)
    (h : EqOn x y (F ∩ D)) : L.box F x ⊓ L.box D y ≠ ⊥ := by
  classical
  let z := fun i => if i ∈ F then x i else y i
  have r : L.Ok z := by
    intro i
    unfold z
    split
    · exact p i
    · exact q i
  have a : EqOn z x F := fun _ hi => if_pos hi
  have b : EqOn z y D := by
    intro i hi
    by_cases e : i ∈ F
    · exact (a e).trans (h ⟨e,hi⟩)
    · exact if_neg e
  exact meets (L.box_sub subset_union_left a) (L.box_sub subset_union_right b)
    (L.positive _ (u.union v) z r)

/-- Restricting a condition to S suffices to force this event
whenever the original condition forces it. -/
def block (L : Collapse I B) (S : Set I) : Set B :=
  {b | ∀ F : Set I, F.Finite → ∀ x, L.Ok x →
    L.box F x ≤ b → L.box (F ∩ S) x ≤ b}

theorem blocks (L : Collapse I B) : Monotone L.block := by
  intro S T e b h F u x p m
  have k : F ∩ S ⊆ F ∩ T := fun _ l => ⟨l.1,e l.2⟩
  exact (L.box_sub k (eqOn_refl _ _)).trans (h F u x p m)

theorem hits_iff_block (L : Collapse I B) (S : Set I) (b : B) :
    b ∈ L.block S ↔ ∀ F : Set I, F.Finite → ∀ x, L.Ok x →
      L.box (F ∩ S) x ⊓ b ≠ ⊥ → L.box F x ⊓ b ≠ ⊥ := by
  constructor
  · intro h F u x p n
    obtain ⟨D,y,v,q,k⟩ := L.dense _ n
    have agree := agree_of_meet p q
      (meets (k.trans inf_le_left) le_rfl (L.positive _ v _ q))
    have l : EqOn x y (F ∩ (D ∩ S)) :=
      fun _ z => agree ⟨⟨z.1,z.2.2⟩,z.2.1⟩
    exact greater (inf_le_inf_left _ (h D v y q (k.trans inf_le_right)))
      (meet_of_agree p q u (v.inter_of_left S) l)
  · intro h F u x p k
    apply test_le.mp
    by_contra n
    obtain ⟨D,y,v,q,l⟩ := L.dense _ n
    have agree := agree_of_meet p q
      (meets (l.trans inf_le_left) le_rfl (L.positive _ v _ q))
    have e : EqOn y x ((D ∩ S) ∩ F) := fun _ z => (agree ⟨⟨z.2,z.1.2⟩,z.1.1⟩).symm
    have w := greater (inf_le_inf_left _ k) (meet_of_agree q p (v.inter_of_left _) u e)
    exact h D v y q w (bot_unique ((inf_le_inf_right _ (l.trans inf_le_right)).trans
      compl_inf_eq_bot.le))

theorem cylinder_block (p : L.Ok x) (u : F.Finite) : L.box F x ∈ L.block F := by
  apply (L.hits_iff_block _ _).mpr
  intro D v y q n
  exact meet_of_agree q p v u fun _ h => agree_of_meet q p n ⟨h,h.2⟩

theorem complement (h : b ∈ L.block S) : bᶜ ∈ L.block S := by
  intro F u x p k
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra n
  exact (L.hits_iff_block S b).mp h F u x p n
    (disjoint_iff.mp (le_compl_iff_disjoint_right.mp k))

theorem suprema {A : Set B} (h : A ⊆ L.block S) : sSup A ∈ L.block S := by
  apply (L.hits_iff_block _ _).mpr
  intro F u x p n e
  apply n
  rw [inf_sSup_eq,iSup_eq_bot]
  intro a
  apply iSup_eq_bot.mpr
  intro ha
  by_contra k
  rw [inf_sSup_eq] at e
  exact (L.hits_iff_block S a).mp (h ha) _ u x p k
    (iSup_eq_bot.mp (iSup_eq_bot.mp e a) ha)

theorem bottom_block (h : b ∈ L.block ∅) : b = ⊥ ∨ b = ⊤ := by
  by_cases e : b = ⊥
  · exact Or.inl e
  obtain ⟨D,y,v,q,l⟩ := L.dense _ e
  exact Or.inr (top_unique (by simpa [box,cylinder] using h _ v _ q l))

end Collapse

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Collapse
variable {L : Collapse I B} {S T F D E : Set I} {x y : I → I} {a b c : B}

theorem small_closed (L : Collapse I B) (i : I) : #(Iic i) < #I := by
  have e : Iic i = insert i (Iio i) := by
    ext x
    exact le_iff_eq_or_lt
  rw [e]
  exact mk_insert_le.trans_lt (add_lt_of_lt L.inac.aleph0_lt.le (L.initial _)
    (one_lt_aleph0.trans L.inac.aleph0_lt))

theorem short_union (L : Collapse I B) (s : #S < #I) (t : #T < #I) :
    #↥(S ∪ T) < #I :=
  (mk_union_le S T).trans_lt (add_lt_of_lt L.inac.aleph0_lt.le s t)

theorem block_big (L : Collapse I B) (b : B) : b ∈ L.block Set.univ :=
  fun _ _ _ _ k => by simpa only [inter_univ] using k

theorem small_box (h : b ∈ L.block S) (n : b ≠ ⊥) :
    ∃ (F : Set I) (x : I → I), F.Finite ∧ F ⊆ S ∧ L.Ok x ∧ L.box F x ≤ b := by
  obtain ⟨F,x,u,p,k⟩ := L.dense b n
  exact ⟨_,x,u.inter_of_left S,inter_subset_right,p,h _ u _ p k⟩

theorem finite_block (h : b ∈ L.block S) (n : b ≠ ⊥) :
    ∃ F : Set I, F.Finite ∧ F ⊆ S ∧ ∃ a ∈ L.block F, a ≠ ⊥ ∧ a ≤ b := by
  obtain ⟨F,x,u,p,q,k⟩ := small_box h n
  exact ⟨F,u,p,_,cylinder_block q u,L.positive _ u _ q,k⟩

theorem split_box (h : b ∈ L.block (S ∪ T)) (n : b ≠ ⊥) :
    ∃ x ∈ L.block S, ∃ y ∈ L.block T, x ≠ ⊥ ∧ y ≠ ⊥ ∧ x ⊓ y ≤ b := by
  obtain ⟨F,x,u,p,k⟩ := L.dense b n
  have v := u.inter_of_left S
  have w := u.inter_of_left T
  exact ⟨_,L.blocks inter_subset_right (cylinder_block p v),
    _,L.blocks inter_subset_right (cylinder_block p w),
    L.positive _ v _ p,L.positive _ w _ p,(L.project₂ _ _ _ _).trans (h _ u _ p k)⟩

theorem independent (d : Disjoint S T) (a' : a ∈ L.block S) (b' : b ∈ L.block T)
    (na : a ≠ ⊥) (nb : b ≠ ⊥) : a ⊓ b ≠ ⊥ := by
  obtain ⟨F,x,u,p,h,l⟩ := small_box a' na
  obtain ⟨D,y,v,q,w,k⟩ := small_box b' nb
  exact greater (inf_le_inf l k) (meet_of_agree h w u v
    (fun _ e => (disjoint_left.mp d (p e.1) (q e.2)).elim))

abbrev Bit (L : Collapse I B) (S : Set I) := Σ i : S, Iic (L.lab i.val).1

def design (L : Collapse I B) (S : Set I) (x : I → I) (p : L.Ok x) (F : Set I)
    (e : F ⊆ S) : Set (L.Bit S) :=
  Set.range (fun i : F => ⟨⟨i.val,e i.property⟩,⟨x i.val,p i.val⟩⟩)

noncomputable def value (L : Collapse I B) (S : Set I) (R : Set (L.Bit S)) :=
  ⨅ k ∈ R, L.atom k.1.val k.2.val

theorem value_design (L : Collapse I B) (p : L.Ok x) (e : F ⊆ S) :
    L.value S (L.design S x p F e) = L.box F x := by
  apply le_antisymm
  · apply L.le_box
    intro i hi
    let j : L.Bit S := ⟨⟨i,e hi⟩,⟨x i,p i⟩⟩
    have k : j ∈ L.design S x p F e := ⟨⟨i,hi⟩,rfl⟩
    exact iInf_le_of_le j (iInf_le_of_le k le_rfl)
  · apply le_iInf
    intro k
    apply le_iInf
    rintro ⟨i,rfl⟩
    exact L.box_le F x i.property

theorem detect (h : a ∈ L.block S)
    (e : ∀ R, L.value S R ≤ a → L.value S R ≤ b) : a ≤ b := by
  apply order_test
  intro c nc l
  obtain ⟨F,x,u,p,k⟩ := L.dense c nc
  have w := e (L.design S x p (F ∩ S) inter_subset_right)
  rw [L.value_design] at w
  exact meets k ((L.project x S F).trans (w (h F u x p (k.trans l)))) (L.positive F u x p)

theorem small_block (L : Collapse I B) (s : #S < #I) : #(L.block S) < #I := by
  have m : #(L.Bit S) < #I := by
    unfold Bit
    rw [mk_sigma]
    exact sum_lt_of_isRegular L.inac.isRegular s fun i => L.small_closed _
  let code : L.block S → Set (Set (L.Bit S)) := fun b => {R | L.value S R ≤ b.val}
  have inj : Function.Injective code := by
    intro a b e
    have h : ∀ R, L.value S R ≤ a.val ↔ L.value S R ≤ b.val :=
      fun R => Set.ext_iff.mp e R
    exact Subtype.ext (le_antisymm (detect a.property fun R => (h R).mp)
      (detect b.property fun R => (h R).mpr))
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_set,mk_set]
  exact L.inac.isStrongLimit.isStrongPrelimit (L.inac.isStrongLimit.isStrongPrelimit m)

end Collapse

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Collapse
variable {L : Collapse I B} {S T F D E : Set I} {x y : I → I} {a b c : B}

theorem finite_conflicts (L : Collapse I B) (x : I → I → I)
    (p : ∀ i, L.Ok (x i)) (n : ℕ) (A : Set I) (D : I → Set I)
    (fin : ∀ i, (D i).Finite)
    (size : ∀ i ∈ A, (D i).ncard ≤ n)
    (bad : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃ k ∈ D i ∩ D j, x i k ≠ x j k) : #A < #I := by
  have one : 1 < #I := one_lt_aleph0.trans L.inac.aleph0_lt
  induction n generalizing A D with
  | zero =>
    have s : A.Subsingleton := by
      intro i hi j hj
      by_contra e
      obtain ⟨k,u,_⟩ := bad i hi j hj e
      exact (size i hi).not_gt ((ncard_pos (fin i)).mpr ⟨k,u.1⟩)
    exact s.cardinalMk_le_one.trans_lt one
  | succ n ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simpa using L.inac.pos
    let Q := L.Bit (D a)
    have q : #Q < #I := by
      unfold Q Bit
      rw [mk_sigma]
      exact sum_lt_of_isRegular L.inac.isRegular
        ((fin a).lt_aleph0.trans L.inac.aleph0_lt) fun _ => L.small_closed _
    let C := fun w : Q => {i | i ∈ A ∧ w.1.val ∈ D i ∧ x i w.1.val = w.2.val}
    have c : ∀ w, #(C w) < #I := by
      intro w
      let k := w.1.val
      refine ih (C w) (fun i => D i \ {k}) (fun i => (fin i).sdiff) ?_ ?_
      · intro i hi
        rw [ncard_sdiff_singleton_of_mem (show k ∈ D i from hi.2.1)]
        exact Nat.sub_le_sub_right (size i hi.1) 1
      · intro i hi j hj e
        obtain ⟨z,u,v⟩ := bad i hi.1 j hj.1 e
        have nz : z ∉ ({k} : Set I) := fun t => by
          have l : z = k := t
          exact v (l.symm ▸ hi.2.2.trans hj.2.2.symm)
        exact ⟨z,⟨⟨u.1,nz⟩,⟨u.2,nz⟩⟩,v⟩
    have u : A ⊆ insert a (⋃ w, C w) := by
      intro i hi
      by_cases e : i = a
      · exact Or.inl e
      obtain ⟨k,u,_⟩ := bad i hi a ha e
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨k,u.2⟩,⟨x i k,p i k⟩⟩,hi,u.1,rfl⟩)
    exact (mk_le_mk_of_subset u).trans_lt (mk_insert_le.trans_lt
      (add_lt_of_lt L.inac.aleph0_lt.le
        ((card_iUnion_lt_iff_forall_of_isRegular L.inac.isRegular q).mpr c) one))

theorem chain_condition (L : Collapse I B) (f : I → B) (n : ∀ i, f i ≠ ⊥) :
    ∃ i j, i ≠ j ∧ f i ⊓ f j ≠ ⊥ := by
  classical
  choose D x fin p h using fun i => L.dense _ (n i)
  by_contra no
  have bad : ∀ i j, i ≠ j → ∃ k ∈ D i ∩ D j, x i k ≠ x j k := by
    intro i j e
    by_contra t
    apply no
    refine ⟨i,j,e,greater (inf_le_inf (h i) (h j)) ?_⟩
    exact meet_of_agree (p i) (p j) (fin i) (fin j)
      fun k u => Classical.byContradiction fun v => t ⟨k,u,v⟩
  let A (m : ℕ) := {i | (D i).ncard ≤ m}
  have c : ∀ m, #(A m) < #I :=
    fun m => L.finite_conflicts x p m _ D fin (fun _ hi => hi) (fun i _ j _ => bad i j)
  have r := (card_iUnion_lt_iff_forall_of_isRegular L.inac.isRegular
    (mk_nat.trans_lt L.inac.aleph0_lt)).mpr c
  have u : (⋃ m, A m) = Set.univ :=
    eq_univ_of_forall fun i => mem_iUnion.mpr ⟨(D i).ncard,Nat.le_refl _⟩
  rw [u,mk_univ] at r
  exact lt_irrefl _ r

theorem support [WellFoundedLT I] (L : Collapse I B) (b : B) :
    ∃ S : Set I, #S < #I ∧ b ∈ L.block S := by
  classical
  by_contra no
  let V (a : B) := a ≤ b ∧ a ≠ ⊥ ∧ ∃ F : Set I, F.Finite ∧ a ∈ L.block F
  have step : ∀ i (u : I → B), (∀ j, j < i → V (u j)) →
      ∃ a, V a ∧ ∀ j, j < i → u j ⊓ a = ⊥ := by
    intro i u h
    choose F v k using fun j : Iio i => (h j.val j.property).2.2
    let S := ⋃ j, F j
    have s : #S < #I :=
      (card_iUnion_lt_iff_forall_of_isRegular L.inac.isRegular (L.initial i)).mpr
        fun j => (v j).lt_aleph0.trans L.inac.aleph0_lt
    let A := Set.range fun j : Iio i => u j.val
    have e : sSup A ∈ L.block S := by
      apply suprema
      rintro _ ⟨j,rfl⟩
      exact L.blocks (subset_iUnion F j) (k j)
    have l : sSup A ≤ b := by
      apply sSup_le
      rintro _ ⟨j,rfl⟩
      exact (h _ j.property).1
    have n : b ⊓ (sSup A)ᶜ ≠ ⊥ := fun w =>
      no ⟨S,s,(le_antisymm l (test_le.mp w)) ▸ e⟩
    obtain ⟨D,x,r,p,d⟩ := L.dense _ n
    refine ⟨_,⟨d.trans inf_le_left,L.positive D r x p,D,r,cylinder_block p r⟩,?_⟩
    intro j hj
    have aj : u j ≤ sSup A := le_sSup ⟨⟨j,hj⟩,rfl⟩
    exact bot_unique ((inf_le_inf aj (d.trans inf_le_right)).trans inf_compl_eq_bot.le)
  obtain ⟨u,w⟩ := Product.system (J := I) wellFounded_lt (fun _ => V) (fun _ _ a c => a ⊓ c = ⊥)
    fun i u h => step i u (fun j l => (h j l).1)
  obtain ⟨i,j,t,r⟩ := L.chain_condition u fun i => (w i).1.2.1
  rcases t.lt_or_gt with k|k
  · exact r ((w j).2 i k)
  · exact r ((inf_comm _ _).trans ((w i).2 j k))

end Collapse

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Collapse
variable {L : Collapse I B} {S T F D E : Set I} {x y : I → I} {a b c : B}

theorem fresh_indices (L : Collapse I B) (r : #S < #I) :
    ∃ f : I → I, Function.Injective f ∧ (∀ i, (L.lab (f i)).1 = (L.lab i).1) ∧
      (∀ i, f i ∉ S) := by
  let col := fun i => (L.lab i).2
  let Q := col '' S
  have m : #Q < #I := mk_image_le.trans_lt r
  have n : #I ≤ #↥Qᶜ := by
    by_contra w
    have e := L.short_union m (lt_of_not_ge w)
    rw [union_compl_self,mk_univ] at e
    exact lt_irrefl _ e
  obtain ⟨v⟩ := (Cardinal.le_def _ _).mp n
  let f := fun i => L.lab.symm ((L.lab i).1, (v i).val)
  have p : ∀ i, L.lab (f i) = ((L.lab i).1, (v i).val) :=
    fun _ => L.lab.apply_symm_apply _
  have q : ∀ i, col (f i) = (v i).val := fun i => congrArg Prod.snd (p i)
  refine ⟨f,?_,fun i => by rw [p i],?_⟩
  · intro i j e
    exact v.injective (Subtype.ext ((q i).symm.trans ((congrArg col e).trans (q j))))
  · intro i hi
    exact (v i).property ⟨f i,hi,q i⟩

theorem exchange (L : Collapse I B) (s : #S < #I) (r : #T < #I) :
    ∃ (U : Set I) (π : I → I), #U < #I ∧ Disjoint U (S ∪ T) ∧
      Function.Involutive π ∧ (∀ i, (L.lab (π i)).1 = (L.lab i).1) ∧
      π '' S = U ∧ ∀ i ∈ (S ∪ U)ᶜ, π i = i := by
  classical
  obtain ⟨f,inj,k,avoid⟩ := L.fresh_indices (L.short_union s r)
  let U := f '' S
  have d : Disjoint U (S ∪ T) := disjoint_left.mpr fun _ ⟨i,_,e⟩ => e ▸ avoid i
  let π := fun i => if i ∈ S then f i else if h : i ∈ U then Classical.choose h else i
  have a : ∀ i ∈ S, π i = f i := fun _ hi => if_pos hi
  have b : ∀ i ∈ S, π (f i) = i := by
    intro i hi
    have v : f i ∈ U := mem_image_of_mem _ hi
    have l : f i ∉ S := fun e => avoid i (.inl e)
    unfold π
    rw [if_neg l,dif_pos v]
    exact inj (Classical.choose_spec v).2
  have c : ∀ i ∈ (S ∪ U)ᶜ, π i = i := by
    intro i hi
    unfold π
    rw [if_neg (show i ∉ S from fun e => hi (.inl e)),
      dif_neg (show i ∉ U from fun e => hi (.inr e))]
  refine ⟨U,π,mk_image_le.trans_lt s,d,?_,?_,?_,c⟩
  · intro i
    by_cases h : i ∈ S ∪ U
    · rcases h with hi|⟨j,hj,rfl⟩
      · rw [a _ hi,b _ hi]
      · rw [b _ hj,a _ hj]
    · rw [c _ h,c _ h]
  · intro i
    by_cases h : i ∈ S ∪ U
    · rcases h with hi|⟨j,hj,rfl⟩
      · rw [a _ hi,k i]
      · rw [b _ hj,k j]
    · rw [c _ h]
  · exact Set.EqOn.image_eq (fun i hi => a i hi : EqOn π f S)

variable {π : I → I}

theorem twice {α : Type} {π : α → α} (inv : Function.Involutive π) (D : Set α) : π '' (π '' D) = D := by
  rw [image_image]
  simp only [inv _, image_id']

theorem relabel (_inv : Function.Involutive π) (k : ∀ i, (L.lab (π i)).1 = (L.lab i).1)
    (p : L.Ok x) : L.Ok (x ∘ π) := fun i => by
  change x (π i) ≤ _
  rw [← k i]
  exact p _

theorem permutes (inv : Function.Involutive π) (k : ∀ i, (L.lab (π i)).1 = (L.lab i).1) :
    ∃ g : Aut B, ∀ (F : Set I) (x : I → I), F.Finite → L.Ok x →
      g (L.box F x) = L.box (π '' F) (x ∘ π) := by
  let R := fun a b : B => ∃ (F : Set I) (x : I → I),
    F.Finite ∧ L.Ok x ∧ a = L.box F x ∧ b = L.box (π '' F) (x ∘ π)
  have sym : ∀ a b, R a b → R b a := by
    rintro _ _ ⟨F,x,u,p,rfl,rfl⟩
    refine ⟨_,_,u.image π,relabel inv k p,rfl,?_⟩
    have e : (x ∘ π) ∘ π = x := funext fun i => congrArg x (inv i)
    rw [twice inv,e]
  have d : Hits R := by
    intro b nb
    obtain ⟨F,x,u,p,l⟩ := L.dense _ nb
    exact ⟨_,_,⟨F,x,u,p,rfl,rfl⟩,L.positive _ u _ p,l⟩
  have q : Hits (flip R) := by
    intro b nb
    obtain ⟨x,y,r,n,l⟩ := d b nb
    exact ⟨x,y,sym _ _ r,n,l⟩
  have h : ∀ a b c d, R a b → R c d → a ⊓ c ≠ ⊥ → b ⊓ d ≠ ⊥ := by
    rintro _ _ _ _ ⟨F,x,u,p,rfl,rfl⟩ ⟨D,y,v,t,rfl,rfl⟩ n
    apply meet_of_agree (relabel inv k p) (relabel inv k t) (u.image π) (v.image π)
    rw [← image_inter inv.injective]
    rintro _ ⟨i,hi,rfl⟩
    simpa only [Function.comp_apply,inv i] using (show x (π (π i)) = y (π (π i)) from
      by rw [inv i]; exact agree_of_meet p t n hi)
  have r : Respects R := by
    intro a b c d u v
    exact not_iff_not.mp ⟨h _ _ _ _ u v,h _ _ _ _ (sym _ _ u) (sym _ _ v)⟩
  obtain ⟨g,m⟩ := extendDense d q r
  exact ⟨g,fun F x u p => m _ _ ⟨F,x,u,p,rfl,rfl⟩⟩

end Collapse

end OMA.S_mo_189215

namespace OMA.S_mo_189215

open Set Cardinal
variable {I B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

namespace Collapse
variable {L : Collapse I B} {S T F D E : Set I} {x y : I → I} {a b c : B}

def pieces (L : Collapse I B) (S : Set I) (b : B) : Set B :=
  {a | ∃ (F : Set I) (x : I → I), F.Finite ∧ F ⊆ S ∧ L.Ok x ∧ a = L.box F x ∧ a ≤ b}

theorem join_pieces (h : b ∈ L.block S) : sSup (L.pieces S b) = b := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨_,_,_,_,_,_,l⟩
    exact l
  apply order_test
  intro c nc k
  obtain ⟨F,x,u,p,e⟩ := L.dense c nc
  have l : L.box (F ∩ S) x ≤ sSup (L.pieces S b) :=
    le_sSup ⟨_,_,u.inter_of_left _,inter_subset_right,p,rfl,h F u x p (e.trans k)⟩
  exact meets e ((L.project x S F).trans l) (L.positive _ u _ p)

variable {π : I → I} {g : Aut B}

def Renames (L : Collapse I B) (π : I → I) (g : Aut B) :=
  ∀ (F : Set I) (x : I → I), F.Finite → L.Ok x →
    g (L.box F x) = L.box (π '' F) (x ∘ π)

theorem Renames.inv (e : L.Renames π g) (v : Function.Involutive π)
    (k : ∀ i, (L.lab (π i)).1 = (L.lab i).1) : L.Renames π g⁻¹ := by
  intro F x u p
  apply g.injective
  have eq : (x ∘ π) ∘ π = x := funext fun i => congrArg x (v i)
  rw [at_inv,e _ _ (u.image _) (relabel v k p),twice v,eq]

theorem Renames.on_block (e : L.Renames π g) (v : Function.Involutive π)
    (k : ∀ i, (L.lab (π i)).1 = (L.lab i).1) (h : b ∈ L.block S) :
    g b ∈ L.block (π '' S) := by
  rw [← join_pieces h,Product.map_set]
  apply suprema
  rintro _ ⟨_,⟨F,x,u,p,q,rfl,_⟩,rfl⟩
  rw [e _ _ u q]
  exact L.blocks (image_mono p) (cylinder_block (relabel v k q) (u.image π))

theorem Renames.trivial (e : L.Renames π g) (hπ : ∀ i ∈ S, π i = i)
    (h : b ∈ L.block S) : g b = b := by
  have p : ∀ c ∈ L.pieces S b, g c = c := by
    rintro _ ⟨F,x,u,p,q,rfl,_⟩
    have l : EqOn π id F := fun i hi => hπ i (p hi)
    have w : EqOn (x ∘ π) x F := fun i hi => congrArg x (l hi)
    rw [e _ _ u q,l.image_eq,image_id]
    exact le_antisymm (L.box_sub Subset.rfl w) (L.box_sub Subset.rfl w.symm)
  rw [← join_pieces h,Product.map_set]
  have l : EqOn g id (L.pieces S b) := fun i hi => p i hi
  rw [l.image_eq,image_id]

theorem copies (L : Collapse I B) (S T : Set I) (s : #S < #I) (t : #T < #I) :
    ∃ U : Set I, #U < #I ∧ Disjoint U (S ∪ T) ∧
      ∃ g : Aut B, g '' L.block S = L.block U ∧ ∀ b ∈ L.block (S ∪ U)ᶜ, g b = b := by
  obtain ⟨U,π,m,d,v,k,rfl,h⟩ := L.exchange s t
  obtain ⟨g,q⟩ := permutes v k
  have e : L.Renames π g := q
  refine ⟨_,m,d,g,?_,fun b p => e.trivial h p⟩
  apply Subset.antisymm
  · rintro _ ⟨b,p,rfl⟩
    exact e.on_block v k p
  · intro b p
    have l := (e.inv v k).on_block v k p
    rw [twice v] at l
    exact ⟨g⁻¹ b,l,at_inv g b⟩

def factors [WellFoundedLT I] (L : Collapse I B) : Product I B where
  inac := L.inac
  initial := L.initial
  C := L.block
  mono := L.blocks
  empty := fun _ => bottom_block
  full := L.block_big
  top := fun _ _ _ _ _ _ => le_top
  infC := fun h k F u x p e => le_inf (h F u x p (e.trans inf_le_left))
    (k F u x p (e.trans inf_le_right))
  complC := complement
  supC := suprema
  size := L.small_block
  support := L.support
  cc := L.chain_condition
  cylinders := finite_block
  rectangles := fun _ => split_box
  independent := independent
  clone := L.copies

end Collapse

end OMA.S_mo_189215

open OMA.S_mo_189215

theorem OMA.solution : type_of% @OMA.S_mo_189215.main := by
  intro I B _ _ _ K X A x b nb
  let P := K.factors
  obtain ⟨a,na,l,s⟩ := P.local_name A x nb
  obtain ⟨y,f,e⟩ := P.fixed_name s na
  exact ⟨y,f,meets l e na⟩
