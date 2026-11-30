import BlockGeneratingFunction
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central

/-! Exact n-step law of the unrestricted embedded A361190 walk. Coordinates
(k,u) count all pre-terminal letters and the number of up-letters. -/
namespace A361190Block
open Finset
noncomputable section

def scale (n k u : ℕ) : ℝ := (1/4:ℝ)^n * (1/2:ℝ)^(k+u)
def single (k u : ℕ) : ℝ := k.choose u * scale 1 k u

theorem single_mass (u l : ℕ) : single (u+l) u = mass (u,l) := by
  unfold single scale mass
  rw [show u+l+u=2*u+l by omega,pow_add,pow_mul,
    show (1/2:ℝ)^2=1/4 by norm_num,pow_succ]
  simp only [div_pow,one_pow]
  ring

/-- Convolution of independent copies of the block law. The zero-step kernel
is concentrated at the origin; every subsequent factor is the one-block law. -/
def free : ℕ → ℕ → ℕ → ℝ
  | 0,k,u => if k=0 ∧ u=0 then 1 else 0
  | 1,k,u => single k u
  | n+2,k,u => ∑ i ∈ range (k+1), ∑ jl ∈ antidiagonal u,
      free (n+1) i jl.1 * single (k-i) jl.2

private theorem merge_weight {i k u : ℕ} {jl : ℕ × ℕ} (hi : i≤k)
    (hj : jl ∈ antidiagonal u) (n : ℕ) :
    scale (n+1) i jl.1 * scale 1 (k-i) jl.2 = scale (n+2) k u := by
  have e : (i+jl.1)+(k-i+jl.2) = k+u := by have := mem_antidiagonal.mp hj; omega
  unfold scale
  rw [show n+2=(n+1)+1 by omega,pow_succ,←e,pow_add,pow_one]
  ring

theorem free_formula (n k u : ℕ) :
    free (n+1) k u = ((k+n).choose n : ℝ) * (k.choose u : ℝ) * scale (n+1) k u := by
  induction n generalizing k u with
  | zero => simp [free,single]
  | succ n ih =>
    change (∑ i ∈ range (k+1), ∑ jl ∈ antidiagonal u,
      free (n+1) i jl.1 * single (k-i) jl.2) = _
    have inner (i : ℕ) (hi : i∈range (k+1)) :
        (∑ jl ∈ antidiagonal u, free (n+1) i jl.1 * single (k-i) jl.2) =
        ((i+n).choose n : ℝ) * (k.choose u : ℝ) * scale (n+2) k u := by
      have hle := mem_range_succ_iff.mp hi
      have vand := Nat.add_choose_eq i (k-i) u
      rw [Nat.add_sub_of_le hle] at vand
      calc
        _ = ∑ jl ∈ antidiagonal u, ((i+n).choose n : ℝ) * scale (n+2) k u *
            ((i.choose jl.1 : ℝ) * ((k-i).choose jl.2 : ℝ)) := by
          apply sum_congr rfl; intro jl hj
          rw [ih,single,←merge_weight hle hj n]; ring
        _ = _ := by
          have realV : (k.choose u : ℝ) = ∑ jl ∈ antidiagonal u,
              (i.choose jl.1 : ℝ) * ((k-i).choose jl.2 : ℝ) := by exact_mod_cast vand
          rw [←mul_sum,←realV]; ring
    rw [sum_congr rfl inner,← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_add_choose]
    congr 2

/-- Returning to the same site after m>0 blocks means U=m and L=2m,
hence k=3m. -/
theorem return_exact (m : ℕ) (hm : 0<m) :
    free m (3*m) m = (Nat.centralBinom (2*m) : ℝ) * (Nat.centralBinom m : ℝ) /
      (4*64^m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let m := n+1
  have h : 4*((3*m+n).choose n) = (4*m).choose m := by
    have p := Nat.add_one_mul_choose_eq (3*m+n) n
    rw [show 3*m+n+1=4*m by dsimp [m]; omega] at p
    apply Nat.mul_right_cancel (m:=m) (by dsimp [m]; omega)
    change 4*(3*m+n).choose n*m = (4*m).choose m*m
    simpa only [mul_assoc,mul_left_comm,mul_comm] using p
  have group := Nat.choose_mul (n:=4*m) (k:=2*m) (s:=m) (by omega)
  rw [show 4*m-m=3*m by omega,show 2*m-m=m by omega] at group
  have h₁ : 4*(((3*m+n).choose n : ℕ):ℝ) = ((4*m).choose m : ℝ) := by exact_mod_cast h
  have h₂ : ((3*m).choose m : ℝ)*((4*m).choose m : ℝ) =
      (Nat.centralBinom (2*m) : ℝ)*(Nat.centralBinom m : ℝ) := by
    rw [mul_comm, Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,
      show 2*(2*m)=4*m by omega]
    exact_mod_cast group.symm
  have s : scale m (3*m) m = 1/64^m := by
    unfold scale
    rw [show 3*m+m=4*m by omega,pow_mul,←mul_pow,show (1/4:ℝ)*(1/2)^4=1/64 by norm_num,one_div_pow]
  change free (n+1) (3*m) m = _
  rw [free_formula,s,←h₂,←h₁]
  simp only [m, Nat.succ_eq_add_one]
  ring

#print axioms free_formula
#print axioms return_exact
end
end A361190Block
