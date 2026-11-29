import Mathlib.Analysis.Complex.ExponentialBounds
import research.KotzigRandomSwitcher

/-! # Comparing vertex and colour reservoirs of different densities
Couple two independent-bit samples coordinate by coordinate. This transfers
the uniform-density switcher to the two-density setting of MPS Lemma 4.3. -/
namespace KotzigCoupling
open Finset KotzigReservoir KotzigRandomSwitcher

variable {A : Type*} [Fintype A]

noncomputable def weight (p : A → ℝ) (w : A → Bool) : ℝ :=
  ∏ i, if w i then p i else 1-p i

noncomputable def mass [DecidableEq A] (p : A → ℝ) (bad : (A → Bool) → Prop) : ℝ := by
  classical exact ∑ w, if bad w then weight p w else 0

theorem weight_nonneg (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (w) :
    0 ≤ weight p w := by
  apply prod_nonneg
  intro i _; split <;> linarith [hp i,hp' i]

/-- A decreasing event is less likely after increasing the inclusion probabilities. -/
theorem decreasing_mass [DecidableEq A] (a b : A → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1)
    (bad : (A → Bool) → Prop)
    (decr : ∀ u v, bitSet u ⊆ bitSet v → bad v → bad u) : mass b bad ≤ mass a bad := by
  classical
  let F (i : A) (x y : Bool) : ℝ := if x then (if y then a i else 0) else (if y then b i-a i else 1-b i)
  let joint (u v : A → Bool) := ∏ i, F i (u i) (v i)
  have pos (u v) : 0 ≤ joint u v := by
    apply prod_nonneg
    intro i _
    cases h : u i <;> cases h' : v i <;> simp [F,ha,hab,hb,sub_nonneg]
  have left (u : A → Bool) : (∑ v, joint u v) = weight a u := by
    dsimp only [joint,weight]
    rw [← Fintype.prod_sum]
    apply prod_congr rfl
    intro i _
    cases e : u i <;> simp [F]
  have right (v : A → Bool) : (∑ u, joint u v) = weight b v := by
    dsimp only [joint,weight]
    rw [← Fintype.prod_sum (fun i x => F i x (v i))]
    apply prod_congr rfl
    intro i _
    cases e : v i <;> simp [F]
  have zero (u v) (h : ¬ bitSet u ⊆ bitSet v) : joint u v = 0 := by
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    have h1 := (mem_filter.mp hi).2
    have h2 : v i = false := by simpa [bitSet] using hn
    exact prod_eq_zero (mem_univ i) (by simp [F,h1,h2])
  calc
    mass b bad = ∑ v, ∑ u, if bad v then joint u v else 0 := by
      unfold mass
      apply sum_congr rfl; intro v _
      by_cases e : bad v <;> simp [e,right]
    _ = ∑ u, ∑ v, if bad v then joint u v else 0 := sum_comm
    _ ≤ ∑ u, ∑ v, if bad u then joint u v else 0 := by
      apply sum_le_sum; intro u _
      apply sum_le_sum; intro v _
      by_cases hv : bad v <;> by_cases hu : bad u <;> simp [hv,hu,pos]
      have eq := zero u v (fun sub => hu (decr u v sub hv))
      simp [eq]
    _ = mass a bad := by
      unfold mass
      apply sum_congr rfl; intro u _
      by_cases e : bad u <;> simp [e,left]

theorem supports_mono {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (colour : V → V → K) {a b : Finset (K ⊕ V)} (sub : a ⊆ b) {h u c : ℕ}
    (good : Supports colour a h u c) : Supports colour b h u c := by
  intro t ht d X Z avoid banC hv hc hrep
  obtain ⟨x,T,aux,src,dst,size,ac,asub,clean,done⟩ := good t ht d X Z avoid banC hv hc hrep
  refine ⟨x,T,aux,src,?_,size,ac,?_,clean,done⟩
  · intro z hz
    obtain ⟨mem,avoid⟩ := mem_sdiff.mp (dst hz)
    apply mem_sdiff.mpr
    refine ⟨?_,avoid⟩
    rcases mem_union.mp mem with p|q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp p).2⟩)
    · exact mem_union_right _ q
  · intro z hz
    obtain ⟨mem,n⟩ := mem_sdiff.mp (asub hz)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp mem).2⟩,n⟩

theorem unequal_failure {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (colour : V → V → K) (η μ : ℝ) (hη : 0 ≤ η) (hμ : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1)
    (h vMax cMax : ℕ) :
    mass (Sum.elim (fun _ : K => η) (fun _ : V => μ))
      (fun w => ¬Supports colour (bitSet w) h vMax cMax) ≤ failure colour (min η μ) h vMax cMax := by
  classical
  have dom := decreasing_mass (fun _ : K ⊕ V => min η μ) (Sum.elim (fun _ => η) (fun _ => μ)) (fun _ => le_min hη hμ)
    (fun j => by cases j <;> simp) (fun j => by cases j <;> simp [η1,μ1]) (fun w => ¬Supports colour (bitSet w) h vMax cMax)
    (fun _ _ hsub hbad hu => hbad (supports_mono colour hsub hu))
  apply dom.trans
  unfold mass KotzigRandomSwitcher.failure
  apply sum_le_sum
  intro w _
  by_cases e : Supports colour (bitSet w) h vMax cMax <;> simp [e,weight,bitMass]

variable {K V : Type*} [Fintype K] [Fintype V]

def rates (η μ : ℝ) : K ⊕ V → ℝ := Sum.elim (fun _ => η) (fun _ => μ)

def rainbowPool (w : K ⊕ V → Bool) : Finset K := univ.filter (fun d => w (Sum.inl d))

/-- Exact generating function for the number of reservoir colours. -/
theorem palette_pgf [DecidableEq K] [DecidableEq V] (η μ z : ℝ) :
    (∑ w : K ⊕ V → Bool, weight (rates η μ) w * z^(rainbowPool w).card) =
      (1+(z-1)*η)^(Fintype.card K) := by
  classical
  let F (a : K ⊕ V) (b : Bool) : ℝ := Sum.elim (fun _ : K => if b then η*z else 1-η)
    (fun _ : V => if b then μ else 1-μ) a
  have factor (w : K ⊕ V → Bool) : weight (rates η μ) w * z^(rainbowPool w).card = ∏ i, F i (w i) := by
    have zpow : z^(rainbowPool w).card = ∏ i : K, if w (Sum.inl i) then z else 1 := by
      rw [prod_ite]; simp [rainbowPool]
    rw [zpow,weight,Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [rates,Sum.elim_inl,Sum.elim_inr,F]
    rw [mul_right_comm,← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    cases e : w (Sum.inl i) <;> simp
  simp_rw [factor]
  rw [← Fintype.prod_sum,Fintype.prod_sum_type]
  have left (d : K) : (∑ b : Bool, F (Sum.inl d) b) = 1+(z-1)*η := by simp [F]; ring
  have right (v : V) : (∑ b : Bool, F (Sum.inr v) b) = 1 := by simp [F]
  simp_rw [left,right]
  simp

private theorem mgf_tail [DecidableEq A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (bad : (A → Bool) → Prop) (X : (A → Bool) → ℝ) (u : ℝ) (hu : ∀ w, bad w → u ≤ X w) :
    mass p bad * Real.exp u ≤ ∑ w, weight p w * Real.exp (X w) := by
  classical
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  by_cases e : bad w
  · rw [if_pos e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu w e)) (weight_nonneg p hp hp' w)
  · rw [if_neg e,zero_mul]
    exact mul_nonneg (weight_nonneg p hp hp' w) (Real.exp_pos _).le

/-- Concentration of the reservoir colour count above and below its mean. -/
theorem size_tails [DecidableEq K] [DecidableEq V] (η μ : ℝ) (hη : 0 ≤ η) (hμ : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1) :
    let n : ℝ := Fintype.card K
    mass (rates (K:=K) (V:=V) η μ) (fun w => ((rainbowPool w).card:ℝ) < η*n/4) ≤ Real.exp (-η*n/4) ∧
    mass (rates (K:=K) (V:=V) η μ) (fun w => 2*η*n < ((rainbowPool w).card:ℝ)) ≤ Real.exp (-η*n/4) := by
  classical
  intro n
  have lo (a : K ⊕ V) : 0 ≤ rates η μ a := by cases a <;> assumption
  have hi (a : K ⊕ V) : rates η μ a ≤ 1 := by cases a <;> assumption
  have pgf (s : ℝ) : (∑ w : K ⊕ V → Bool, weight (rates η μ) w * Real.exp ((rainbowPool w).card*s)) ≤
      Real.exp (n*((Real.exp s-1)*η)) := by
    simp_rw [Real.exp_nat_mul]
    rw [palette_pgf]
    have nn : 0 ≤ 1+(Real.exp s-1)*η := by nlinarith [mul_nonneg (Real.exp_pos s).le hη]
    change _ ≤ Real.exp ((Fintype.card K : ℝ)*_)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ nn (by linarith [Real.add_one_le_exp ((Real.exp s-1)*η)]) _
  have npos : 0 ≤ n := Nat.cast_nonneg _
  have handle (s u : ℝ) (bad : (K ⊕ V → Bool) → Prop)
      (event : ∀ w, bad w → u ≤ (rainbowPool w).card*s)
      (rate : n*((Real.exp s-1)*η)-u ≤ -η*n/4) :
      mass (rates η μ) bad ≤ Real.exp (-η*n/4) := by
    have h := (mgf_tail _ lo hi bad _ u event).trans (pgf s)
    apply le_trans ((le_div_iff₀ (Real.exp_pos u)).mpr h)
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr rate
  constructor
  · apply handle (-1) (-η*n/4) _ (fun _ h => by linarith)
    have e : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg]
      rw [inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.exp_one_gt_two]
    nlinarith [mul_le_mul_of_nonneg_right e (mul_nonneg hη npos)]
  · apply handle 1 (2*η*n) _ (fun _ h => by linarith)
    have e : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_right e (mul_nonneg hη npos)]

end KotzigCoupling
