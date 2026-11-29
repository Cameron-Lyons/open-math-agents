import research.KotzigFiniteCoupling
import research.KotzigReservoirEnlargement

/-! # Disjoint product-marginal subreservoirs of prescribed densities
A categorical experiment on each ground element builds all pieces together.
Coupling its union to the input field transports the result to an arbitrary
original probability space. Zero input and output rates are included. -/
namespace KotzigCategoricalReservoir
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw
variable {A B J Ω : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J] [Fintype Ω]

noncomputable def productMass (r : A → B → ℝ) (f : A → B) := ∏ a, r a (f a)

omit [DecidableEq B] in
private theorem unary (r : A → B → ℝ) (fn : A → B → Bool) (p : A → ℝ)
    (sum : ∀ a b, (∑ x : B, if fn a x = b then r a x else 0) = if b then p a else 1-p a) :
    HasLaw (productMass r) (fun f i => fn i (f i)) p := by
  classical
  have atom (w : A → Bool) : (∑ f : A → B, if (fun i => fn i (f i))=w then productMass r f else 0) = weight p w := by
    have term (f : A → B) : (if (fun i => fn i (f i))=w then productMass r f else 0) =
        ∏ a, if fn a (f a)=w a then r a (f a) else 0 := by
      by_cases e : (fun i => fn i (f i))=w
      · rw [if_pos e]; apply prod_congr rfl; intro a _; rw [if_pos (congrFun e a)]
      · rw [if_neg e]; obtain ⟨a,ne⟩ := Function.ne_iff.mp e
        exact (prod_eq_zero (mem_univ a) (if_neg ne)).symm
    simp_rw [term]
    rw [← Fintype.prod_sum (fun a x => if fn a x=w a then r a x else 0)]
    unfold weight; apply prod_congr rfl; intro a _; exact sum a (w a)
  intro E
  unfold prob mass
  simp_rw [← atom]
  rw [show (∑ w : A → Bool, if E w then ∑ f : A → B, if (fun i => fn i (f i))=w then productMass r f else 0 else 0) =
      ∑ w : A → Bool, ∑ f : A → B, if E w ∧ (fun i => fn i (f i))=w then productMass r f else 0 by
    apply sum_congr rfl; intro w _; by_cases e : E w <;> simp [e],sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (fun i => fn i (f i))]
  · simp
  · intro x _ ne; simp [Ne.symm ne]
  · simp

/-- A parent flag and a piece label on each ground element. The nested none
label accounts for parent points not needed by any of the prescribed pieces. -/
abbrev Labels (A J : Type*) := A → Option (Option J)

private def category (Q : A → ℝ) (r : J → A → ℝ) (a : A) : Option (Option J) → ℝ
  | none => 1-Q a
  | some none => Q a-∑ j, r j a
  | some (some j) => r j a

/-- Every original event is preserved under projection. The selected pieces
are disjoint at each outcome and each is contained in the original field. -/
theorem split (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (X : Ω → A → Bool) (Q : A → ℝ)
    (r : J → A → ℝ) (q1 : ∀ i, Q i ≤ 1) (r0 : ∀ j i, 0 ≤ r j i) (budget : ∀ i, ∑ j, r j i ≤ Q i)
    (law : HasLaw ρ X Q) :
    ∃ (θ : Ω × Labels A J → ℝ) (Z : J → Ω × Labels A J → A → Bool),
      (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E w.1) = prob ρ E) ∧ (∀ j, HasLaw θ (Z j) (r j)) ∧
      (∀ j w, bitSet (Z j w) ⊆ bitSet (X w.1)) ∧
      ∀ w, Pairwise (fun i j => Disjoint (bitSet (Z i w)) (bitSet (Z j w))) := by
  classical
  let R := category Q r
  let σ := productMass R
  let Y (z : Labels A J) (i : A) := (z i).isSome
  let part (j : J) (z : Labels A J) (i : A) := decide (z i=some (some j))
  have pos (z) : 0 ≤ σ z := by
    apply prod_nonneg; intro a _
    cases e : z a with
    | none => exact sub_nonneg.mpr (q1 a)
    | some o => cases o with
      | none => exact sub_nonneg.mpr (budget a)
      | some j => exact r0 j a
  have yl : HasLaw σ Y Q := by
    apply unary R (fun _ o => o.isSome) Q
    intro a b; cases b <;> simp [R,category]
  have pl (j) : HasLaw σ (part j) (r j) := by
    apply unary R (fun _ o => decide (o=some (some j))) (r j)
    intro a b
    have all : (∑ o, R a o) = 1 := by simp [R,category]
    have hit : (∑ o, if o=some (some j) then R a o else 0) = r j a := by simp [R,category]
    cases b
    · have both : (∑ o, if o=some (some j) then R a o else 0)+(∑ o, if o≠some (some j) then R a o else 0)=1 := by
        rw [← sum_add_distrib,← all]; apply sum_congr rfl; intro o _; split <;> simp_all
      simp only [decide_eq_false_iff_not, Bool.false_eq_true,↓reduceIte]
      linarith
    · simpa using hit
  obtain ⟨θ,θ0,left,right,off⟩ := KotzigFiniteCoupling.glue ρ σ nn pos X Y
    (fun a => (law (fun w => w=a)).trans (yl (fun w => w=a)).symm)
  let Z (j : J) (w : Ω × Labels A J) : A → Bool := if X w.1=Y w.2 then part j w.2 else fun _ => false
  refine ⟨θ,Z,θ0,left,fun j E => ?_,?_,?_⟩
  · apply Eq.trans _ ((right (fun z => E (part j z))).trans (pl j E))
    unfold prob; apply sum_congr rfl; intro w _
    by_cases eq : X w.1=Y w.2
    · simp [Z,eq]
    · simp [off w eq]
  · intro j w a ha
    by_cases eq : X w.1=Y w.2
    · have h : w.2 a = some (some j) := by simpa [Z,eq,part,bitSet] using ha
      simp [eq,Y,bitSet,h]
    · simp [Z,eq,bitSet] at ha
  · intro w j k jk
    apply disjoint_left.mpr; intro a ja ka
    by_cases eq : X w.1=Y w.2 <;> simp [Z,eq,part,bitSet] at ja ka
    exact jk (Option.some.inj (Option.some.inj (ja.symm.trans ka)))

end KotzigCategoricalReservoir
