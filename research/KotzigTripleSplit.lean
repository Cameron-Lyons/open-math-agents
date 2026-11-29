import research.KotzigThinning

/-! # A disjoint three-way split of an arbitrary product marginal
The original probability space is enlarged with independent masks. Other
random variables on that space may have arbitrary dependence on the field. -/
namespace KotzigTripleSplit
open Finset KotzigCoupling KotzigFinishingLaw KotzigThinning KotzigReservoir

abbrev World (Ω A : Type*) := (Ω × (A → Bool)) × (A → Bool)

structure Partition {A : Type*} (x f b d : A → Bool) : Prop where
  union : ∀ i, x i = (f i || b i || d i)
  fb : ∀ i, f i = true → b i = false
  fd : ∀ i, f i = true → d i = false
  bd : ∀ i, b i = true → d i = false

theorem project {A J : Type*} [Fintype J] [DecidableEq J] {x f b d : A → Bool}
    (h : Partition x f b d) (j : J → A) :
    let X := bitSet (x ∘ j)
    let F := bitSet (f ∘ j)
    let B := bitSet (b ∘ j)
    let D := bitSet (d ∘ j)
    F ∪ B ∪ D = X ∧ Disjoint F B ∧ Disjoint (F ∪ B) D := by
  dsimp only
  constructor
  · ext i
    simp [bitSet,h.union,or_assoc]
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    have hf := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hj).2
    exact Bool.noConfusion ((h.fb (j i) hf).symm.trans hb)
  · apply disjoint_left.mpr
    intro i hi hj
    have hd := (mem_filter.mp hj).2
    rcases mem_union.mp hi with hf|hb
    · exact Bool.noConfusion ((h.fd (j i) (mem_filter.mp hf).2).symm.trans hd)
    · exact Bool.noConfusion ((h.bd (j i) (mem_filter.mp hb).2).symm.trans hd)

theorem split {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]
    (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (x : Ω → A → Bool)
    (q F B D : A → ℝ) (f0 : ∀ i, 0 < F i) (b0 : ∀ i, 0 ≤ B i) (d0 : ∀ i, 0 ≤ D i)
    (sum : ∀ i, F i+B i+D i = q i) (law : HasLaw ρ x q) :
    ∃ (ρ' : World Ω A → ℝ) (f b d : World Ω A → A → Bool),
      (∀ w, 0 ≤ ρ' w) ∧ (∀ E, prob ρ' (fun w => E w.1.1) = prob ρ E) ∧
      HasLaw ρ' f F ∧ HasLaw ρ' b B ∧ HasLaw ρ' d D ∧
      ∀ w, Partition (x w.1.1) (f w) (b w) (d w) := by
  let s i := D i/q i
  let t i := B i/(F i+B i)
  have q0 i : 0 < q i := by linarith [sum i,f0 i,b0 i,d0 i]
  have fb0 i : 0 < F i+B i := add_pos_of_pos_of_nonneg (f0 i) (b0 i)
  have s0 i : 0 ≤ s i := div_nonneg (d0 i) (q0 i).le
  have s1 i : s i ≤ 1 := (div_le_one (q0 i)).mpr (by linarith [sum i,fb0 i])
  have t0 i : 0 ≤ t i := div_nonneg (b0 i) (fb0 i).le
  have t1 i : t i ≤ 1 := (div_le_one (fb0 i)).mpr (by linarith [f0 i])
  have ds i : q i*s i = D i := by dsimp [s]; field_simp [(q0 i).ne']
  have rem i : q i*(1-s i) = F i+B i := by rw [mul_sub,ds,mul_one]; linarith [sum i]
  have bt i : (F i+B i)*t i = B i := by dsimp [t]; field_simp [(fb0 i).ne']
  have ft i : (F i+B i)*(1-t i) = F i := by rw [mul_sub,bt,mul_one]; ring
  let ρ₁ := extend ρ s
  let ρ₂ := extend ρ₁ t
  let left (w : Ω × (A → Bool)) := masked false (x w.1) w.2
  let right (w : Ω × (A → Bool)) := masked true (x w.1) w.2
  have l : HasLaw ρ₁ left (fun i => F i+B i) := by
    simpa only [Bool.false_eq_true,↓reduceIte,rem] using thin_law ρ x q s law false
  have r : HasLaw ρ₁ right D := by
    simpa only [↓reduceIte,ds] using thin_law ρ x q s law true
  refine ⟨ρ₂,(fun w => masked false (left w.1) w.2),(fun w => masked true (left w.1) w.2),
    (fun w => right w.1),?_,?_,?_,?_,lift_law ρ₁ t right D r,?_⟩
  · exact fun w => mul_nonneg (mul_nonneg (nn _) (weight_nonneg s s0 s1 _)) (weight_nonneg t t0 t1 _)
  · exact fun E => (marginal ρ₁ t (fun w => E w.1)).trans (marginal ρ s E)
  · simpa only [Bool.false_eq_true,↓reduceIte,ft] using thin_law ρ₁ left (fun i => F i+B i) t l false
  · simpa only [↓reduceIte,bt] using thin_law ρ₁ left (fun i => F i+B i) t l true
  · intro w
    constructor <;> intro i <;> dsimp [left,right,masked] <;>
      cases x w.1.1 i <;> cases w.1.2 i <;> cases w.2 i <;> decide

end KotzigTripleSplit
