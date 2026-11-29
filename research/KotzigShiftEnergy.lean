import research.KotzigDegrees
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel

/-!
# Shift correlations for prescribed colours in a cyclic host
A random vertex reservoir has small total squared centred autocorrelation.
This single statistic bounds the number of deficient translations for every
source set simultaneously, including source sets chosen after sampling.
-/
namespace KotzigShiftEnergy
open Finset KotzigCoupling KotzigReservoir

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def corr (f : G → ℝ) (d : G) : ℝ := ∑ x, f x * f (x+d)
def energy (f : G → ℝ) : ℝ := ∑ d, (corr f d)^2

omit [DecidableEq G] in
private theorem translate (g : G → ℝ) (a : G) : (∑ c, g (a+c)) = ∑ c, g c :=
  Equiv.sum_comp (Equiv.addLeft a) g

omit [DecidableEq G] in
/-- Second moment of the translate sums, expressed by autocorrelations. -/
theorem rows (f : G → ℝ) (A : Finset G) :
    ∑ c, (∑ a ∈ A, f (a+c))^2 = ∑ a ∈ A, ∑ b ∈ A, corr f (b-a) := by
  have one (a b : G) : (∑ c, f (a+c)*f (b+c)) = corr f (b-a) := by
    have eq (c : G) : b+c = (a+c)+(b-a) := by abel
    simpa only [corr,← eq] using translate (fun x => f x*f (x+(b-a))) a
  calc
    _ = ∑ c, ∑ a ∈ A, ∑ b ∈ A, f (a+c) * f (b+c) := by simp [pow_two,mul_sum,mul_comm]
    _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_comm]; simp_rw [one]

omit [DecidableEq G] in
theorem row_bound (f : G → ℝ) (A : Finset G) :
    (∑ c, (∑ a ∈ A, f (a+c))^2) ≤ A.card * ∑ d, |corr f d| := by
  rw [rows]
  calc
    _ ≤ ∑ _a ∈ A, ∑ d, |corr f d| := by
      apply sum_le_sum
      intro a _
      calc
        _ ≤ ∑ b ∈ A, |corr f (b-a)| := sum_le_sum fun b _ => le_abs_self _
        _ ≤ ∑ b, |corr f (b-a)| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
        _ = _ := (Equiv.subRight a).sum_comp (fun d => |corr f d|)
    _ = _ := by simp

omit [DecidableEq G] in
/-- Uniform translation discrepancy, with no entropy loss for the choice of A or B. -/
theorem deficient (f : G → ℝ) (A B : Finset G) (t : ℝ) (t0 : 0 ≤ t)
    (low : ∀ c ∈ B, (∑ a ∈ A, f (a+c)) ≤ -t) :
    ((B.card:ℝ)*t^2)^2 ≤ (A.card:ℝ)^2 * Fintype.card G * energy f := by
  have left : (B.card:ℝ)*t^2 ≤ ∑ c, (∑ a ∈ A, f (a+c))^2 := by
    calc
      _ = ∑ _c ∈ B, t^2 := by simp
      _ ≤ ∑ c ∈ B, (∑ a ∈ A, f (a+c))^2 := by
        apply sum_le_sum
        intro c hc
        have h := low c hc
        simpa using pow_le_pow_left₀ t0 (show t ≤ -(∑ a ∈ A, f (a+c)) by linarith) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have cauchy : (∑ d, |corr f d|)^2 ≤ Fintype.card G * energy f := by
    simpa [energy,sq_abs] using sq_sum_le_card_mul_sum_sq (s:=(univ : Finset G)) (f:=fun d => |corr f d|)
  calc
    _ ≤ ((A.card:ℝ)*∑ d, |corr f d|)^2 := pow_le_pow_left₀ (by positivity) (left.trans (row_bound f A)) _
    _ ≤ _ := by rw [mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left cauchy (by positivity)

def centred (p : ℝ) (b : Bool) : ℝ := if b then 1-p else -p

private theorem norm_one {G : Type*} [Fintype G] [DecidableEq G] (p : ℝ) :
    (∑ w : G → Bool, weight (fun _ => p) w) = 1 := by
  simpa [weight,bitMass] using bit_cylinders (A:=G) p (∅ : Finset G)

private theorem centred_prod {G : Type*} [Fintype G] [DecidableEq G] (p : ℝ) (S : Finset G) (ne : S.Nonempty) :
    (∑ w : G → Bool, weight (fun _ => p) w * ∏ i ∈ S, centred p (w i)) = 0 := by
  classical
  let factor (i : G) (b : Bool) := (if b then p else 1-p) *
    (if i ∈ S then centred p b else 1)
  have term (w : G → Bool) : weight (fun _ => p) w * ∏ i ∈ S, centred p (w i) = ∏ i, factor i (w i) := by
    rw [show (∏ i, factor i (w i)) = _ from prod_mul_distrib]
    rw [prod_ite (s:=univ) (p:=fun i => i ∈ S) (fun i => centred p (w i)) (fun _ => (1:ℝ))]
    simp [weight]
  simp_rw [term]
  rw [← Fintype.prod_sum]
  obtain ⟨i,hi⟩ := ne
  exact prod_eq_zero (mem_univ i) (by simp [factor,hi,centred]; ring)

private theorem centre_abs (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (b : Bool) : |centred p b| ≤ 1 := by
  cases b <;> simp [centred,abs_le] <;> constructor <;> linarith

private theorem collision (x d y : G) (nd : d ≠ 0) (notNear : y ∉ ({x,x+d,x-d} : Finset G)) (p : ℝ) :
    (∑ w : G → Bool, weight (fun _ => p) w *
      ((centred p (w x)*centred p (w (x+d)))*(centred p (w y)*centred p (w (y+d))))) = 0 := by
  have yx : y ≠ x := fun h => notNear (h ▸ mem_insert_self _ _)
  have ya : y ≠ x+d := fun h => notNear (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have yb : y ≠ x-d := fun h => notNear (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have xa : x ≠ x+d := by simpa using nd
  have xy : x ≠ y+d := fun h => yb ((eq_sub_iff_add_eq).mpr h.symm)
  have ay : x+d ≠ y+d := fun h => yx (add_right_cancel h).symm
  have yy : y ≠ y+d := by simpa using nd
  let S := ({x,x+d,y,y+d} : Finset G)
  have h := centred_prod p S (insert_nonempty ..)
  simpa [S,prod_insert,xa,yx.symm,xy,ya.symm,ay,yy,mul_assoc] using h

/-- Expected squared shift correlation at nonzero d is at most 3|G|.
Only overlapping endpoint pairs can contribute, including possible 2-torsion. -/
theorem corr_second (d : G) (nd : d ≠ 0) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (∑ w : G → Bool, weight (fun _ => p) w * (corr (fun x => centred p (w x)) d)^2) ≤
      3*Fintype.card G := by
  classical
  let H (w : G → Bool) (x : G) := centred p (w x)*centred p (w (x+d))
  let M (x y : G) := ∑ w : G → Bool, weight (fun _ => p) w * (H w x * H w y)
  have bound (x y) : M x y ≤ 1 := by
    rw [← norm_one (G:=G) p]
    apply sum_le_sum
    intro w _
    have hb (z : G) : |H w z| ≤ 1 := by
      dsimp only [H]; rw [abs_mul]; exact (mul_le_mul (centre_abs _ p0 p1 _) (centre_abs _ p0 p1 _) (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have e : H w x * H w y ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left e (weight_nonneg _ (fun _ => p0) (fun _ => p1) _)).trans_eq (by ring)
  have row (x) : ∑ y, M x y ≤ 3 := by
    let D := ({x,x+d,x-d} : Finset G)
    calc
      _ ≤ ∑ y : G, if y ∈ D then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro y _
        split
        · apply bound
        · rename_i h
          exact (collision x d y nd h p).le
      _ = D.card := by simp
      _ ≤ _ := by
        exact_mod_cast (show D.card ≤ 3 by
          have h := card_insert_le x ({x+d,x-d} : Finset G)
          have h' := card_insert_le (x+d) ({x-d} : Finset G)
          simp only [card_singleton] at h'; exact h.trans (by omega))
  calc
    _ = ∑ x : G, ∑ y : G, M x y := by
      simp only [corr,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [M,H,mul_comm]
    _ ≤ ∑ _x : G, (3:ℝ) := sum_le_sum fun x _ => row x
    _ = _ := by simp [mul_comm]

/-- The fourth-moment energy of a centred Bernoulli reservoir is O(|G|²). -/
theorem expected_energy (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    (∑ w : G → Bool, weight (fun _ => p) w * energy (fun x => centred p (w x))) ≤
      4*(Fintype.card G : ℝ)^2 := by
  let N : ℝ := Fintype.card G
  have diagonal (w : G → Bool) : (corr (fun x => centred p (w x)) 0)^2 ≤ N^2 := by
    have h (x : G) : (centred p (w x))^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (centre_abs p p0 p1 (w x)) 2
    have b : corr (fun x => centred p (w x)) 0 ≤ N := by
      simpa [corr,N,← sq] using sum_le_sum (s:=univ) (fun x _ => h x)
    apply pow_le_pow_left₀ _ b
    simp only [corr,add_zero,← sq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have special : (∑ w : G → Bool, weight (fun _ => p) w * (corr (fun x => centred p (w x)) 0)^2) ≤ N^2 := by
    calc
      _ ≤ ∑ w : G → Bool, weight (fun _ => p) w * N^2 := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (diagonal w) (weight_nonneg _ (fun _ => p0) (fun _ => p1) _)
      _ = _ := by rw [← sum_mul,norm_one,one_mul]
  simp_rw [energy,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ d : G, ((if d = 0 then N^2 else 0) + 3*N) := by
      apply sum_le_sum
      intro d _
      by_cases hd : d = 0
      · subst d; rw [if_pos rfl]; have nn : 0 ≤ N := Nat.cast_nonneg _; linarith
      · simpa [hd,N] using corr_second d hd p p0 p1
    _ = _ := by simp [sum_add_distrib,N]; ring

end KotzigShiftEnergy
