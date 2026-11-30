import Mathlib.Tactic

/-! # Integral budgets for the five-stage tree decomposition
The path-block length is d^3. Peeling stops below ceil(N/d^8),
so both the layer count and the exceptional-parent cost are controlled. -/
namespace KotzigSplittingBounds

theorem parameters (d : ℕ) (large : 16 ≤ d) :
    4 ≤ d^3 ∧ d^3-4 ≤ d^8 ∧ 8*d ≤ d^3 ∧
      4*d*(d^3+1)*(2*d+3) ≤ d^8 := by
  have cube : 24 ≤ d^3 := by
    calc
      24 ≤ 16^3 := by norm_num
      _ ≤ d^3 := Nat.pow_le_pow_left large _
  have square : 8 ≤ d^2 := by
    calc
      8 ≤ 16^2 := by norm_num
      _ ≤ d^2 := Nat.pow_le_pow_left large _
  have power : d^3 ≤ d^8 := Nat.pow_le_pow_right (by omega) (by omega)
  have eight : 8*d ≤ d^3 := by
    calc
      8*d ≤ d^2*d := Nat.mul_le_mul_right d square
      _ = d^3 := by ring
  refine ⟨by omega,by omega,eight,?_⟩
  calc
    4*d*(d^3+1)*(2*d+3) ≤ 4*d*(2*d^3)*(3*d) := by gcongr <;> omega
    _ = 24*d^5 := by ring
    _ ≤ d^3*d^5 := Nat.mul_le_mul_right _ cube
    _ = d^8 := by ring

/-- Convert the structural core estimate into the required N/d bound. -/
theorem core_budget (N d k c b r : ℕ) (large : 16 ≤ d)
    (keep : 2*d^2*k ≤ N) (parents : d^8*c ≤ N) (paths : b*d^3 ≤ N)
    (core : r ≤ k+(d^3+1)*(2*d+3)*c+2*b) : d*r ≤ N := by
  have bounds := parameters d large
  have kterm : 2*d*k ≤ N := by
    apply le_trans (Nat.mul_le_mul_right k ?_) keep
    nlinarith
  have cterm := (Nat.mul_le_mul_right c bounds.2.2.2).trans parents
  have bterm : 8*d*b ≤ N := by
    exact (Nat.mul_le_mul_right b bounds.2.2.1).trans (by simpa [Nat.mul_comm] using paths)
  have total := Nat.mul_le_mul_left (4*d) core
  nlinarith

/-- Positive ceiling threshold, stopping-count bound, and layer budget. -/
theorem threshold (N d : ℕ) (N0 : 0 < N) (d0 : 0 < d) :
    let h := (N-1)/d^8+1
    0 < h ∧ N ≤ h*d^8 ∧
      (∀ c < h, d^8*c ≤ N) ∧ (∀ k, k*h ≤ N → k ≤ d^8) := by
  let h := (N-1)/d^8+1
  change 0 < h ∧ N ≤ h*d^8 ∧ (∀ c < h, d^8*c ≤ N) ∧ (∀ k, k*h ≤ N → k ≤ d^8)
  have power : 0 < d^8 := pow_pos d0 _
  have upper := Nat.lt_mul_div_succ (N-1) power
  rw [Nat.mul_comm] at upper
  have lower := Nat.div_mul_le_self (N-1) (d^8)
  have covers : N ≤ h*d^8 := by dsimp [h]; omega
  have positive : 0 < h := Nat.zero_lt_succ _
  refine ⟨positive,covers,?_,?_⟩
  · intro c ch
    have le : c ≤ (N-1)/d^8 := by dsimp [h] at ch; omega
    have count := (Nat.mul_le_mul_right (d^8) le).trans lower
    simpa [Nat.mul_comm] using count.trans (Nat.sub_le N 1)
  · intro k budget
    by_contra! high
    have strict := Nat.mul_lt_mul_of_pos_right high positive
    nlinarith

end KotzigSplittingBounds
