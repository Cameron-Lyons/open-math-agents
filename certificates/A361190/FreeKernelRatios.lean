import FreeBlockKernel

namespace A361190Block
noncomputable section

private theorem sc_time (n k u : ℕ) : scale (n+1) k u = scale n k u / 4 := by
  unfold scale; rw [pow_succ]; ring
private theorem sc_length (n k u : ℕ) : scale n (k+1) u = scale n k u / 2 := by
  unfold scale; rw [show k+1+u=k+u+1 by omega,pow_succ]; ring
private theorem sc_up (n k u : ℕ) : scale n k (u+1) = scale n k u / 2 := by
  unfold scale; rw [show k+(u+1)=k+u+1 by omega,pow_succ]; ring

theorem time_ratio (m k u : ℕ) (hm : 0<m) :
    4*(m:ℝ)*free (m+1) k u = ((k:ℝ)+m)*free m k u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have eq := Nat.add_one_mul_choose_eq (k+n) n
  have e : ((k+n+1).choose (n+1):ℝ) * (n+1:ℝ) = (k+n+1:ℝ)*((k+n).choose n:ℝ) := by
    exact_mod_cast eq.symm
  simp only [Nat.succ_eq_add_one, free_formula, ←Nat.add_assoc, Nat.cast_add,Nat.cast_one]
  rw [sc_time (n+1)]
  linear_combination (k.choose u:ℝ)*scale (n+1) k u*e

theorem length_ratio (m k u : ℕ) (hm : 0<m) :
    2*((k+1-u:ℕ):ℝ)*free m (k+1) u = ((k:ℝ)+m)*free m k u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have a := Nat.choose_mul_succ_eq (k+n) n
  rw [show k+n+1-n=k+1 by omega] at a
  have a' : ((k+n+1).choose n:ℝ)*(k+1:ℝ)= ((k+n).choose n:ℝ)*(k+n+1:ℝ) := by
    exact_mod_cast a.symm
  have b' : ((k+1).choose u:ℝ)*((k+1-u:ℕ):ℝ)=(k.choose u:ℝ)*(k+1:ℝ) := by
    exact_mod_cast (Nat.choose_mul_succ_eq k u).symm
  simp only [Nat.succ_eq_add_one,free_formula, Nat.cast_add,Nat.cast_one]
  rw [show k+1+n=k+n+1 by omega, sc_length]
  linear_combination ((k+n+1).choose n:ℝ)*scale (n+1) k u*b' +
    (k.choose u:ℝ)*scale (n+1) k u*a'

theorem up_ratio (m k u : ℕ) (hm : 0<m) :
    2*((u:ℝ)+1)*free m k (u+1) = ((k-u:ℕ):ℝ)*free m k u := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have e : (k.choose (u+1):ℝ)*(u+1:ℝ)=(k.choose u:ℝ)*((k-u:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq k u
  simp only [Nat.succ_eq_add_one, free_formula]
  rw [sc_up]
  linear_combination ((k+n).choose n:ℝ)*scale (n+1) k u*e
end
end A361190Block
