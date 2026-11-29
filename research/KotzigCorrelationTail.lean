import research.KotzigBoundedDifferences
import research.KotzigShiftEnergy

/-! # Concentration of sums of products of two Bernoulli coordinates

The two coordinate maps may repeat or coincide. The fluctuation depends
on the number of summands touched by a single coin, and the bias depends
on the number of summands that use the same coin twice.
-/
namespace KotzigCorrelationTail
open Finset KotzigShiftEnergy KotzigBoundedDifferences KotzigReservoir KotzigCoupling KotzigFinishingLaw
variable {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ}

noncomputable def score (l r : J → Fin m) (p : ℝ) (w : Fin m → Bool) :=
  ∑ j, centred p (w (l j))*centred p (w (r j))

omit [Fintype J] [DecidableEq J] in
private theorem bounded_term (l r : J → Fin m) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (w : Fin m → Bool) (j : J) : |centred p (w (l j))*centred p (w (r j))| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul (centre_abs p p0 p1 _) (centre_abs p p0 p1 _) (abs_nonneg _) zero_le_one

theorem lipschitz (l r : J → Fin m) (M : ℕ)
    (load : ∀ i, (univ.filter (fun j => l j = i ∨ r j = i)).card ≤ M)
    (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) : Bounded (score l r p) (2*M) := by
  classical
  intro i w v same
  unfold score
  rw [← sum_sub_distrib]
  let E := univ.filter (fun j => l j = i ∨ r j = i)
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j : J, if j ∈ E then (2:ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases h : j ∈ E
      · rw [if_pos h]
        exact (abs_sub _ _).trans (by linarith [bounded_term l r p p0 p1 w j,bounded_term l r p p0 p1 v j])
      · have out : ¬(l j = i ∨ r j = i) := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
        rw [same _ (fun e => out (.inl e)),same _ (fun e => out (.inr e)),sub_self,abs_zero,if_neg h]
    _ ≤ _ := by simp [sum_ite,E]; linarith [show ((univ.filter (fun j => l j = i ∨ r j = i)).card:ℝ) ≤ M by exact_mod_cast load i]

omit [DecidableEq J] in
theorem bias (l r : J → Fin m) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    |mean p (score l r p)| ≤ ((univ.filter (fun j => l j = r j)).card:ℝ) := by
  classical
  let θ (j : J) := mean p (fun w => centred p (w (l j))*centred p (w (r j)))
  have eq : mean p (score l r p) = ∑ j, θ j := by
    dsimp only [θ,mean,score]
    simp_rw [mul_sum]; rw [sum_comm]
  have zero (j) (ne : l j ≠ r j) : θ j = 0 := by
    have h := centred_prod p ({l j,r j} : Finset (Fin m)) (insert_nonempty ..)
    simpa [θ,mean,weight,bitMass,prod_insert,ne] using h
  have norm : (∑ w : Fin m → Bool, bitMass p w) = 1 := by simpa using bit_cylinders (A:=Fin m) p ∅
  have one (j) : |θ j| ≤ 1 := by
    rw [← norm]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro w _
    rw [abs_mul,abs_of_nonneg (bitMass_nonneg p0 p1 w)]
    simpa using mul_le_mul_of_nonneg_left (bounded_term l r p p0 p1 w j) (bitMass_nonneg p0 p1 w)
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j : J, if l j = r j then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases e : l j = r j
      · simpa [e] using one j
      · simp [e,zero j e]
    _ = _ := by simp

/-- Uniform in the coordinate maps. No independence between distinct
summands is required. -/
theorem tail (l r : J → Fin m) (M : ℕ)
    (load : ∀ i, (univ.filter (fun j => l j = i ∨ r j = i)).card ≤ M)
    (p t x : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (tt : t*(2*M) ≤ 1) :
    prob (bitMass p) (fun w => x + ((univ.filter (fun j => l j = r j)).card:ℝ) ≤ |score l r p w|) ≤
      2*Real.exp (m*(t*(2*M))^2-t*x) := by
  apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_)
    (KotzigBoundedDifferences.tail p (2*M) t x p0 p1 (by positivity) t0 tt _ (lipschitz l r M load p p0 p1))
  intro w far
  have a := abs_sub_le (score l r p w) (mean p (score l r p)) 0
  simp only [sub_zero] at a
  linarith [bias l r p p0 p1]

end KotzigCorrelationTail
