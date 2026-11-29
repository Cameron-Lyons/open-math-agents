import research.KotzigFinishingLaw

/-! # Selecting distinct Bernoulli coordinates from a finite product -/
namespace KotzigProductCoordinates
open Finset KotzigCoupling KotzigFinishingLaw KotzigReservoir
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Selecting an injectively indexed field, optionally flipping every bit,
preserves its product law. -/
theorem pull (p : ℝ) (f : A ↪ B) (keep : Bool) :
    HasLaw (bitMass p) (fun (w : B → Bool) a => w (f a) == keep) (fun _ => if keep then p else 1-p) := by
  classical
  let val (b : Bool) := if b then p else 1-p
  let Y (w : B → Bool) (a : A) := w (f a) == keep
  have atom (y : A → Bool) : (∑ w : B → Bool, if Y w=y then bitMass p w else 0) =
      weight (fun _ => if keep then p else 1-p) y := by
    let fac (i : B) (b : Bool) := if ∀ a, f a=i → (b == keep)=y a then val b else 0
    have atBit (a : A) (b : Bool) : fac (f a) b = if (b == keep)=y a then val b else 0 := by
      simp [fac,f.injective.eq_iff]
    have atIndex (a : A) : (∑ b : Bool, fac (f a) b) = if y a then (if keep then p else 1-p) else 1-(if keep then p else 1-p) := by
      simp_rw [atBit]; cases keep <;> cases eq : y a <;> simp [val]
    have off (i : B) (out : i ∉ univ.map f) : (∑ b : Bool, fac i b) = 1 := by
      have miss (a : A) : f a ≠ i := fun eq => out (mem_map.mpr ⟨a,mem_univ _,eq⟩)
      simp [fac,miss,val]
    have fact (w : B → Bool) : (if Y w=y then bitMass p w else 0) = ∏ i, fac i (w i) := by
      by_cases e : Y w=y
      · rw [if_pos e]
        apply prod_congr rfl; intro i _
        have yes : ∀ a, f a=i → (w i == keep)=y a := by rintro a rfl; exact congrFun e a
        change val (w i) = (if _ then val (w i) else 0)
        rw [if_pos yes]
      · obtain ⟨a,ne⟩ := Function.ne_iff.mp e
        rw [if_neg e]; apply Eq.symm; apply prod_eq_zero (mem_univ (f a))
        rw [atBit,if_neg ne]
    simp_rw [fact]
    rw [← Fintype.prod_sum,← prod_subset (subset_univ (univ.map f)) (fun i _ hi => off i hi),prod_map]
    unfold weight
    apply prod_congr rfl; intro a _; exact atIndex a
  intro E
  unfold prob mass
  simp_rw [← atom]
  rw [show (∑ y : A → Bool, if E y then ∑ w : B → Bool, if Y w=y then bitMass p w else 0 else 0) =
      ∑ y : A → Bool, ∑ w : B → Bool, if E y ∧ Y w=y then bitMass p w else 0 by
    apply sum_congr rfl; intro y _; by_cases h : E y <;> simp [h],sum_comm]
  apply sum_congr rfl; intro w _
  rw [sum_eq_single (Y w)]
  · simp [Y]
  · intro y _ ne; simp [Ne.symm ne]
  · simp

end KotzigProductCoordinates

