import Mathlib.Data.Nat.Choose.Sum

/-!
Integer comparison behind the uniform transfer bound.
The two finite deficit estimates are inputs, from Karpelevitch,
arXiv:2611.09076v2, Lemma 3 and Section 5.1. The accompanying proof
explains the use of an extra bit at a power of two.
-/

namespace CountTests.Transfer

open Finset

def mass (t d : ℕ) : ℕ := ∑ j ∈ range d, t.choose j

def loss (m d t : ℕ) : ℕ := ∑ j ∈ range (d+1), (m - 2^j) * t.choose j

def cost (m d t : ℕ) : ℕ :=
  (∑ j ∈ range d, (2^(d+1) - 2^j) * t.choose j) + (m-1-2^d) * t.choose d

def coeff (m d s : ℕ) : ℕ := s*(m-2)+(2^(d+1)-m)

variable {m d s t B : ℕ}

theorem mass_lt (hd : 1 ≤ d) (h : d*(B+2) ≤ t+1) :
    B * mass t d < t.choose d := by
  have v : d*(B+1)*mass t d ≤ d*(∑ j ∈ range d, t.choose (j+1)) := by
    unfold mass
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    have j0 := mem_range.mp hj
    have lt : d*(B+1) ≤ t-j := by
      rw [Nat.mul_add] at h ⊢
      omega
    calc
      _ ≤ (t-j) * t.choose j := Nat.mul_le_mul_right _ lt
      _ = t.choose (j+1) * (j+1) := by rw [Nat.choose_succ_right_eq, Nat.mul_comm]
      _ ≤ t.choose (j+1)*d := Nat.mul_le_mul_left _ j0
      _ = _ := Nat.mul_comm _ _
  rw [Nat.mul_assoc] at v
  have v' := Nat.le_of_mul_le_mul_left v hd
  rw [Nat.add_mul,one_mul] at v'
  have r : (∑ j ∈ range d, t.choose (j+1))+1 = mass t d + t.choose d := by
    unfold mass
    rw [← sum_range_succ, sum_range_succ', Nat.choose_zero_right]
  omega

theorem loss_step (m d u : ℕ) (h : u ≤ t) :
    loss m d (u+1) ≤ loss m d u + (m-2)*mass t d := by
  unfold loss mass
  rw [sum_range_succ', sum_range_succ',Nat.choose_zero_right,Nat.choose_zero_right]
  rw [Nat.add_right_comm _ _ ((m-2)*_),Nat.add_le_add_iff_right,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [Nat.choose_succ_succ',Nat.mul_add,Nat.add_comm]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul
  · have q : 2^1 ≤ (2:ℕ)^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact Nat.choose_le_choose _ h

theorem loss_shift (h : s ≤ t) :
    loss m d t ≤ loss m d (t-s) + s*(m-2)*mass t d := by
  induction s with
  | zero => simp
  | succ s ih =>
    have u := loss_step m d (t-(s+1)) (t:=t) (by omega)
    rw [show t-(s+1)+1 = t-s by omega] at u
    have w := ih (by omega)
    rw [Nat.succ_mul,Nat.add_mul]
    omega

theorem loss_identity (lo : 2^d < m) (hi : m ≤ 2^(d+1)) :
    loss m d t + (2^(d+1)-m)*mass t d = cost m d t + t.choose d := by
  have a : (∑ j ∈ range d, (m - 2^j) * t.choose j) + (2^(d+1)-m)*mass t d =
      ∑ j ∈ range d, (2^(d+1) - 2^j) * t.choose j := by
    unfold mass
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have q : (2:ℕ)^j ≤ 2^d :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (mem_range.mp hj))
    rw [← Nat.add_mul]
    exact congrArg (· * t.choose j) (by omega)
  have b : (m-2^d)*t.choose d = (m-1-2^d)*t.choose d + t.choose d := by
    rw [show m-2^d = (m-1-2^d)+1 by omega, Nat.succ_mul]
  unfold cost loss
  rw [sum_range_succ,b]
  omega

theorem strict_loss (hd : 1 ≤ d) (lo : 2^d < m) (hi : m ≤ 2^(d+1))
    (hs : s ≤ t) (large : d*(coeff m d s+2) ≤ t+1) :
    cost m d t < loss m d (t-s) := by
  have a := loss_identity (t:=t) lo hi
  have b := loss_shift (m:=m) (d:=d) hs
  have c := mass_lt hd large
  unfold coeff at c
  rw [Nat.add_mul] at c
  omega

theorem basic_sizes (hd : 1 ≤ d) (lo : 2^d < m) :
    d+2 ≤ m ∧ 3 ≤ m := by
  have w : d < 2^d := Nat.lt_two_pow_self
  omega

theorem coeff_le (hd : 1 ≤ d) (lo : 2^d < m) :
    coeff m d (m-(d+2)) ≤ (m-2)^2 := by
  obtain ⟨_,a⟩ := basic_sizes hd lo
  have x := Nat.mul_le_mul_right (m-2) (show m-(d+2) ≤ m-3 by omega)
  have h : 2^(d+1)-m ≤ m-2 := by
    rw [Nat.pow_succ]
    omega
  unfold coeff
  have y := Nat.add_le_add x h
  rw [← Nat.succ_mul,show (m-3).succ = m-2 by omega] at y
  rw [Nat.pow_two]
  exact y

/-- Compare two widths using the lower estimate for the loss at m and
the constructive upper estimate for the loss at m-1. -/
theorem compareWidths {k a b : ℕ} (hd : 1 ≤ d) (lo : 2^d < m) (hi : m ≤ 2^(d+1))
    (room : m-1 ≤ k) (large : d*(coeff m d (m-(d+2))+3) ≤ k)
    (upper : a + loss m d (k-(m-1)) ≤ 2^k)
    (lower : 2^k ≤ b + cost m d (k-(d+1))) : a < b := by
  obtain ⟨u,_⟩ := basic_sizes hd lo
  rw [Nat.mul_add] at large
  have h : d*(coeff m d (m-(d+2))+2) ≤ k-(d+1)+1 := by
    rw [Nat.mul_add]
    omega
  have p := strict_loss hd lo hi (show m-(d+2) ≤ k-(d+1) by omega) h
  rw [show k-(d+1)-(m-(d+2)) = k-(m-1) by omega] at p
  omega

theorem uniformThreshold {k : ℕ} (hd : 1 ≤ d) (lo : 2^d < m)
    (large : d*((m-2)^2+3) ≤ k) :
    2*(d+1) ≤ k ∧ m-1 ≤ k ∧ d*(coeff m d (m-(d+2))+3) ≤ k := by
  obtain ⟨_,a⟩ := basic_sizes hd lo
  have h : m-2 ≤ (m-2)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have p := Nat.mul_le_mul_left d (Nat.add_le_add_right (coeff_le hd lo) 3)
  have z := Nat.le_mul_of_pos_left ((m-2)^2+3) hd
  have y := Nat.mul_le_mul_left d (show 4 ≤ (m-2)^2+3 by omega)
  omega

theorem uniformWidths {k a b : ℕ} (hd : 1 ≤ d) (lo : 2^d < m) (hi : m ≤ 2^(d+1))
    (large : d*((m-2)^2+3) ≤ k)
    (upper : a + loss m d (k-(m-1)) ≤ 2^k)
    (lower : 2^k ≤ b + cost m d (k-(d+1))) : a < b := by
  obtain ⟨_,r,h⟩ := uniformThreshold hd lo large
  exact compareWidths hd lo hi r h upper lower

#print axioms mass_lt
#print axioms strict_loss
#print axioms compareWidths
#print axioms uniformThreshold
#print axioms uniformWidths

end CountTests.Transfer
