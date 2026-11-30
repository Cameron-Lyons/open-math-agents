import research.KotzigCategoricalReservoir

/-! # Disjoint initial reservoirs and the law of their union
The ground type may include both vertices and colours, so each piece has
the required joint product law. Distinct pieces are disjoint, not independent.
-/
namespace KotzigInitialReservoirs
open Finset KotzigReservoir KotzigCoupling KotzigCategoricalReservoir KotzigFinishingLaw

theorem build {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    (r : J → A → ℝ) (r0 : ∀ j a, 0 ≤ r j a) (budget : ∀ a, ∑ j, r j a ≤ 1) :
    ∃ (ρ : (A → Option J) → ℝ) (U : (A → Option J) → A → Bool)
      (Z : J → (A → Option J) → A → Bool),
      (∀ w, 0 ≤ ρ w) ∧ HasLaw ρ U (fun a => ∑ j, r j a) ∧
      (∀ j, HasLaw ρ (Z j) (r j)) ∧
      (∀ w, bitSet (U w)=univ.biUnion (fun j => bitSet (Z j w))) ∧
      (∀ j w, bitSet (Z j w) ⊆ bitSet (U w)) ∧
      ∀ w, Pairwise (fun j k => Disjoint (bitSet (Z j w)) (bitSet (Z k w))) := by
  classical
  let R (a : A) : Option J → ℝ
    | none => 1-∑ j, r j a
    | some j => r j a
  let ρ := productMass R
  let U (w : A → Option J) (a : A) := (w a).isSome
  let Z (j : J) (w : A → Option J) (a : A) := decide (w a=some j)
  have pos (w) : 0 ≤ ρ w := by
    apply prod_nonneg; intro a _
    cases h : w a with
    | none => exact sub_nonneg.mpr (budget a)
    | some j => exact r0 j a
  have ul : HasLaw ρ U (fun a => ∑ j, r j a) := by
    apply unary R (fun _ o => o.isSome)
    intro a b; cases b <;> simp [R]
  have zl (j) : HasLaw ρ (Z j) (r j) := by
    apply unary R (fun _ o => decide (o=some j))
    intro a b
    have all : (∑ o, R a o)=1 := by simp [R]
    have hit : (∑ o, if o=some j then R a o else 0)=r j a := by simp [R]
    cases b
    · have both : (∑ o, if o=some j then R a o else 0)+
          (∑ o, if o≠some j then R a o else 0)=1 := by
        rw [← sum_add_distrib,← all]
        apply sum_congr rfl; intro o _; split <;> simp_all
      simp only [decide_eq_false_iff_not, Bool.false_eq_true,↓reduceIte]
      linarith
    · simpa using hit
  refine ⟨ρ,U,Z,pos,ul,zl,?_,?_,?_⟩
  · intro w; ext a
    cases h : w a <;> simp [U,Z,bitSet,h]
  · intro j w a ha
    have h : w a=some j := by simpa [Z,bitSet] using ha
    simp [U,bitSet,h]
  · intro w j k jk
    apply disjoint_left.mpr; intro a ja ka
    have hj : w a=some j := by simpa [Z,bitSet] using ja
    have hk : w a=some k := by simpa [Z,bitSet] using ka
    exact jk (Option.some.inj (hj.symm.trans hk))

end KotzigInitialReservoirs
