import Mathlib

/-! An upper bound on the number of ordered lists of rooted connected tuples.
If there are at most k (k!)^q rooted connected components of size k, normalize
the list count by (n!)^q. The resulting convolution satisfies the inequality
below. Here q=d-1 and d≥2. -/
namespace ComponentCount

/-- Exchange one letter of a fixed a-subset with one of its b outside letters;
the resulting ab neighbors and the original set are all distinct. -/
theorem neighbors (a b : ℕ) : (a+1)*(b+1)+1 ≤ (a+b+2).choose (a+1) := by
  induction a generalizing b with
  | zero => simp [Nat.choose_one_right]
  | succ a ih =>
    induction b with
    | zero =>
      rw [show a+1+0+2 = (a+1+1)+1 by omega, Nat.choose_succ_self_right]
      omega
    | succ b ihb =>
      have left := ih (b+1)
      have right := ihb
      rw [show a+1+(b+1)+2 = (a+b+3)+1 by omega, Nat.choose_succ_succ]
      have h1 : (a+1)*(b+2)+1 ≤ (a+b+3).choose (a+1) := by
        rw [show a+(b+1)+2 = a+b+3 by omega] at left
        exact left
      have h2 : (a+2)*(b+1)+1 ≤ (a+b+3).choose (a+2) := by
        rw [show a+1+b+2 = a+b+3 by omega] at right
        exact right
      nlinarith [Nat.zero_le (a*b)]

theorem cut_bound {k m q : ℕ} (hk : 0 < k) (hm : 0 < m) (hq : 0 < q) :
    (k:ℝ)*m / (((k+m).choose k : ℝ)^q) ≤ 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := neighbors a b
  rw [show a+b+2 = (a+1)+(b+1) by omega] at h
  have pos : 0 < ((a+1)+(b+1)).choose (a+1) := Nat.choose_pos (by omega)
  have pw : ((a+1)+(b+1)).choose (a+1) ≤ ((a+1)+(b+1)).choose (a+1)^q := Nat.le_self_pow hq.ne' _
  apply (div_le_one (pow_pos (Nat.cast_pos.mpr pos) _)).mpr
  exact_mod_cast (show (a+1)*(b+1) ≤ ((a+1)+(b+1)).choose (a+1)^q by omega)

/-- The hypothesis is the recurrence after normalization. The index j
represents a first component of size j+1, leaving n-(j+1) other letters. -/
theorem normalized_lists (U : ℕ → ℝ) (q : ℕ) (hq : 0 < q)
    (recurrence : ∀ n > 0, U n ≤ n +
      ∑ j ∈ Finset.range (n-1), ((j+1:ℕ):ℝ) * U (n-(j+1)) / (n.choose (j+1):ℝ)^q) :
    ∀ n > 0, U n ≤ (n:ℝ)^2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have each (j : ℕ) (hj : j ∈ Finset.range (n-1)) :
        ((j+1:ℕ):ℝ)*U (n-(j+1))/(n.choose (j+1):ℝ)^q ≤ n := by
      have hj' := Finset.mem_range.mp hj
      let m := n-(j+1)
      have hm : 0 < m := by dsimp [m]; omega
      have he : j+1+m=n := by dsimp [m]; omega
      have denom : 0 ≤ (n.choose (j+1):ℝ)^q := by positivity
      have b := cut_bound (k:=j+1) (m:=m) (by omega) hm hq
      rw [he] at b
      change ((j+1:ℕ):ℝ)*U m/(n.choose (j+1):ℝ)^q ≤ n
      calc
        _ ≤ ((j+1:ℕ):ℝ)*(m:ℝ)^2/(n.choose (j+1):ℝ)^q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ih m (by omega) hm) (by positivity)) denom
        _ = (((j+1:ℕ):ℝ)*m/(n.choose (j+1):ℝ)^q)*m := by ring
        _ ≤ 1 * (m:ℝ) := mul_le_mul_of_nonneg_right b (by positivity)
        _ ≤ n := by simp only [one_mul]; exact_mod_cast (show m ≤ n by omega)
    apply (recurrence n hn).trans
    calc
      _ ≤ (n:ℝ) + ∑ _j ∈ Finset.range (n-1), (n:ℝ) :=
        add_le_add le_rfl (Finset.sum_le_sum each)
      _ = (n:ℝ)^2 := by simp [Nat.cast_sub (show 1 ≤ n by omega)]; ring

#print axioms neighbors
#print axioms cut_bound
#print axioms normalized_lists
end ComponentCount
