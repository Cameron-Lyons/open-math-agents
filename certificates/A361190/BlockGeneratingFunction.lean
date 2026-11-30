import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Probability generating function for the marked-block law of the A361190
excursion embedding of @evstki (R2) and @kumagi. A block contains u up-steps
and l left-steps in an arbitrary order, followed by one down-step. -/
namespace A361190Block
open Finset
noncomputable section

def mass (q : ℕ × ℕ) : ℝ := ((q.1+q.2).choose q.1 : ℝ) / 4^(q.1+1) / 2^q.2

theorem nonneg (q : ℕ × ℕ) : 0 ≤ mass q := by unfold mass; positivity

theorem shell (a b : ℝ) (n : ℕ) :
    ∑ q ∈ antidiagonal n, mass q * a^q.1 * b^q.2 =
      (1/4 : ℝ) * (a/4 + b/2)^n := by
  rw [(Commute.all (a/4) (b/2)).add_pow', mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [mass, mem_antidiagonal.mp hq, pow_succ, nsmul_eq_mul, div_pow, div_pow]
  ring

/-- Sum the block law against a nonnegative multiplicative weight. -/
theorem pgf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+2*b < 4) :
    HasSum (fun q : ℕ × ℕ => mass q * a^q.1 * b^q.2) (1/(4-a-2*b)) := by
  let g (q : ℕ × ℕ) := mass q * a^q.1 * b^q.2
  let E := HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  have inner (n : ℕ) : (∑' q : antidiagonal n, g q.val) = (1/4)*(a/4 + b/2)^n := by
    rw [tsum_fintype]
    exact (Finset.sum_finset_coe g (antidiagonal n)).trans (shell a b n)
  have geom := (hasSum_geometric_of_lt_one (show 0 ≤ a/4+b/2 by linarith)
    (show a/4+b/2<1 by linarith)).mul_left (1/4:ℝ)
  have gsum : Summable (fun x : Σ n : ℕ, antidiagonal n => g x.2.val) := by
    apply (summable_sigma_of_nonneg (fun x => by dsimp [g]; positivity [nonneg x.2.val])).mpr
    refine ⟨fun n => (hasSum_fintype _).summable,?_⟩
    simpa only [inner] using geom.summable
  have onprod : Summable g := E.summable_iff.mp gsum
  apply onprod.hasSum_iff.mpr
  calc
    (∑' q, g q) = ∑' x : Σ n : ℕ, antidiagonal n, g x.2.val := (E.tsum_eq g).symm
    _ = ∑' n : ℕ, ∑' q : antidiagonal n, g q.val := gsum.tsum_sigma' (fun _ => (hasSum_fintype _).summable)
    _ = _ := by
      simp_rw [inner]; rw [geom.tsum_eq]
      rw [show 1-(a/4+b/2)=(4-a-2*b)/4 by ring, inv_div]
      ring

theorem probability : HasSum mass 1 := by
  have h := pgf (a:=1) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- An explicit exponential moment of the total number of steps in a block
before its terminal down-step. The admissible radii are r<4/3. -/
theorem length_moment {r : ℝ} (hr : 0 ≤ r) (h : r < 4/3) :
    HasSum (fun q : ℕ × ℕ => mass q * r^(q.1+q.2)) (1/(4-3*r)) := by
  have p := pgf hr hr (by linarith : r+2*r<4)
  simpa only [pow_add, mul_assoc, show 4-r-2*r=4-3*r by ring] using p

theorem moment_five_fourths :
    HasSum (fun q : ℕ × ℕ => mass q * (5/4:ℝ)^(q.1+q.2)) 4 := by
  convert length_moment (r:=5/4) (by norm_num) (by norm_num) using 1
  norm_num

#print axioms pgf
#print axioms probability
#print axioms moment_five_fourths
end
end A361190Block
