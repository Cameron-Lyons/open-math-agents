import FormalConjecturesForMathlib.NumberTheory.PolygonalNumber
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Finite counting bounds for the eight additional heptagonal candidates.
The binary-form counting functions below count represented integers once,
regardless of how many representations they admit. Bernays's theorem on primitive
positive definite binary quadratic forms bounds each form count at T by
O(T / √(log T)). Combining this external estimate with `eight_pairs` shows
that for any Y(X) = o(√(log X)), the union of the eight bounded-index
representation sets has natural density zero. The Lean proof below establishes
the finite inequality used in this deduction.

Reference: P. Moree and R. Osburn, “Two-dimensional lattices with few
distances”, §2, equation (2.3). -/
namespace PolygonalBudget

open Nat Finset

private lemma hept (z : ℤ) :
    2*(generalizedPolygonalNumber 7 z : ℤ) = 5*z^2-3*z := by
  have hnn : 0 ≤ 5*z^2-3*z := by
    rcases le_or_gt z 0 with hz | hz
    · nlinarith [sq_nonneg z]
    · nlinarith [mul_nonneg (show 0 ≤ z-1 by omega) (show 0 ≤ z by omega)]
  have mod2 : ((5*z^2-3*z : ℤ) : ZMod 2) = 0 := by
    push_cast
    generalize (z : ZMod 2) = a
    revert a; decide
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp mod2
  simp only [generalizedPolygonalNumber, show 3 ≤ 7 by decide, if_true]
  norm_num
  norm_num at he
  rw [max_eq_left (by omega)]
  omega

private lemma triangle (x : ℕ) : 2*polygonalNumber 3 x = x^2+x := by
  cases x with
  | zero => decide
  | succ x =>
    have hd := Nat.two_dvd_mul_add_one x
    have he := Nat.div_mul_cancel hd
    simp only [polygonalNumber, Nat.reduceSub, one_mul, Nat.add_one_sub_one]
    rw [Nat.mul_comm (x+1) x]
    nlinarith only [he]

private lemma square (x : ℕ) : polygonalNumber 4 x = x^2 := by
  cases x with
  | zero => decide
  | succ x =>
    simp only [polygonalNumber, Nat.reduceSub, Nat.add_one_sub_one]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]
    ring

/-- Values of the generalized heptagonal plus the ordinary j-gonal summand. -/
noncomputable def core (j X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun b => ∃ (z : ℤ) (x : ℕ),
    generalizedPolygonalNumber 7 z + polygonalNumber j x = b

/-- Values of the positive definite binary form up to M, including zero. -/
noncomputable def formValues (D M : ℕ) : Finset ℕ := by
  classical
  exact (range (M+1)).filter fun t => ∃ u v : ℤ, (t : ℤ) = u^2 + D*v^2

/-- Values represented by one of the k-gonal third summands with index at most Y. -/
noncomputable def covered (j : ℕ) (K : Finset ℕ) (X Y : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun n => ∃ k ∈ K, ∃ y ≤ Y, ∃ (z : ℤ) (x : ℕ),
    generalizedPolygonalNumber 7 z + polygonalNumber j x + polygonalNumber k y = n

private theorem core_bound (j D C X : ℕ) (formula : ∀ (z : ℤ) (x : ℕ),
    ∃ u v : ℤ, (40 : ℤ)*(generalizedPolygonalNumber 7 z + polygonalNumber j x)+C = u^2+D*v^2) :
    (core j X).card ≤ (formValues D (40*X+C)).card := by
  classical
  let f (b : ℕ) := 40*b+C
  have hinj : Function.Injective f := by intro a b h; dsimp [f] at h; omega
  rw [← Finset.card_image_of_injective (core j X) hinj]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hX,z,x,he⟩ := Finset.mem_filter.mp (show b ∈ core j X from hb)
  have hbX := Finset.mem_range.mp hX
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by dsimp [f]; omega), ?_⟩
  obtain ⟨u,v,h⟩ := formula z x
  exact ⟨u,v,by dsimp [f]; rw [← he]; push_cast; exact h⟩

theorem triangular_core (X : ℕ) : (core 3 X).card ≤ (formValues 5 (40*X+14)).card := by
  apply core_bound
  intro z x
  refine ⟨10*z-3,2*x+1,?_⟩
  have h : 2*(polygonalNumber 3 x : ℤ) = (x:ℤ)^2+x := by exact_mod_cast triangle x
  push_cast
  linear_combination 20*hept z+20*h

theorem square_core (X : ℕ) : (core 4 X).card ≤ (formValues 10 (40*X+9)).card := by
  apply core_bound
  intro z x
  refine ⟨10*z-3,2*x,?_⟩
  rw [square]; push_cast
  linear_combination 20*hept z

theorem translate_bound (j : ℕ) (K : Finset ℕ) (X Y : ℕ) :
    (covered j K X Y).card ≤ K.card*(Y+1)*(core j X).card := by
  classical
  let family := (K ×ˢ range (Y+1)) ×ˢ core j X
  let out (v : (ℕ × ℕ) × ℕ) := v.2 + polygonalNumber v.1.1 v.1.2
  have sub : covered j K X Y ⊆ family.image out := by
    intro n hn
    obtain ⟨hX,k,hk,y,hy,z,x,he⟩ := Finset.mem_filter.mp hn
    let b := generalizedPolygonalNumber 7 z + polygonalNumber j x
    have hb : b ∈ core j X := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by dsimp [b]; have := Finset.mem_range.mp hX; omega),z,x,rfl⟩
    exact Finset.mem_image.mpr ⟨((k,y),b),Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hk,Finset.mem_range.mpr (Nat.lt_succ_of_le hy)⟩,hb⟩,he⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans
    (by simp [family] : family.card ≤ K.card*(Y+1)*(core j X).card))

theorem eight_pairs (X Y : ℕ) :
    ((covered 3 {34,35,36,37,38,40,43} X Y) ∪ covered 4 {38} X Y).card ≤
      7*(Y+1)*(formValues 5 (40*X+14)).card + (Y+1)*(formValues 10 (40*X+9)).card := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · have h := translate_bound 3 {34,35,36,37,38,40,43} X Y
    rw [show ({34,35,36,37,38,40,43} : Finset ℕ).card = 7 by decide] at h
    exact h.trans (Nat.mul_le_mul_left _ (triangular_core X))
  · have h := translate_bound 4 {38} X Y
    simpa using h.trans (Nat.mul_le_mul_left _ (square_core X))

/-- The finite bound in a form that takes weighted estimates for the two
binary forms. Bernays's estimate supplies a weight growing as √(log X). -/
theorem weighted_bound (X Y : ℕ) (w A B : ℝ) (hw : 0 < w)
    (h5 : (formValues 5 (40*X+14)).card * w ≤ A * ((X:ℝ)+1))
    (h10 : (formValues 10 (40*X+9)).card * w ≤ B * ((X:ℝ)+1)) :
    (((covered 3 {34,35,36,37,38,40,43} X Y ∪ covered 4 {38} X Y).card : ℝ) /
      ((X:ℝ)+1)) ≤ (((Y:ℝ)+1)/w) * (7*A+B) := by
  have h := eight_pairs X Y
  have hr : ((covered 3 {34,35,36,37,38,40,43} X Y ∪ covered 4 {38} X Y).card : ℝ) ≤
      7*((Y:ℝ)+1)*(formValues 5 (40*X+14)).card +
        ((Y:ℝ)+1)*(formValues 10 (40*X+9)).card := by exact_mod_cast h
  have hy : (0:ℝ) ≤ (Y:ℝ)+1 := by positivity
  have hc := add_le_add
    (mul_le_mul_of_nonneg_left h5 (show 0 ≤ 7*((Y:ℝ)+1) by positivity))
    (mul_le_mul_of_nonneg_left h10 hy)
  apply (div_le_iff₀ (by positivity : 0 < (X:ℝ)+1)).mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ hw).mpr
  linarith only [mul_le_mul_of_nonneg_right hr hw.le, hc]

end PolygonalBudget
#print axioms PolygonalBudget.weighted_bound
#print axioms PolygonalBudget.eight_pairs
