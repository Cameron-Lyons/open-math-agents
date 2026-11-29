import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Counting sparse bipartite expanders made from random perfect matchings
Finite counting estimates for Montgomery, *Spanning trees in random graphs*,
Lemma 3.42, used in the robust template of MPS Lemma 4.2. -/
namespace KotzigPermutation
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

private def fiber (A T : Finset I) : Finset (Equiv.Perm I) :=
  univ.filter (fun σ => A.map σ.toEmbedding = T)

private theorem fibers_equal (A T : Finset I) (h : A.card = T.card) :
    (fiber A A).card = (fiber A T).card := by
  classical
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A T h
  refine card_bij' (fun σ _ => σ.trans π) (fun τ _ => τ.trans π.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    apply mem_filter.mpr
    have e := (mem_filter.mp hσ).2
    refine ⟨mem_univ _,?_⟩
    calc
      _ = (A.map σ.toEmbedding).map π.toEmbedding := by rw [Finset.map_map]; rfl
      _ = T := by rw [e,hπ]
  · intro τ hτ
    apply mem_filter.mpr
    have e := (mem_filter.mp hτ).2
    refine ⟨mem_univ _,?_⟩
    calc
      _ = (A.map τ.toEmbedding).map π.symm.toEmbedding := by rw [Finset.map_map]; rfl
      _ = A := by rw [e,← hπ,Finset.map_map]; simp
  · intro σ _; ext; simp
  · intro τ _; ext; simp

def inside (A B : Finset I) : Finset (Equiv.Perm I) :=
  univ.filter (fun σ => A.map σ.toEmbedding ⊆ B)

/-- The image of a fixed set under a uniform permutation is a uniform subset of
the same cardinality. Counts are cross-multiplied to include the empty cases. -/
theorem inside_count (A B : Finset I) :
    (inside A B).card * (Fintype.card I).choose A.card =
      (Fintype.card (Equiv.Perm I)) * B.card.choose A.card := by
  classical
  have count (C : Finset I) : (inside A C).card = C.card.choose A.card * (fiber A A).card := by
    let t := C.powersetCard A.card
    have e : inside A C = univ.filter (fun σ : Equiv.Perm I => A.map σ.toEmbedding ∈ t) := by
      ext σ
      simp [inside,t,mem_powersetCard]
    rw [e,← sum_card_fiberwise_eq_card_filter,sum_const_nat (m:=(fiber A A).card)]
    · simp [t]
    · intro y hy
      exact (fibers_equal A y (mem_powersetCard.mp hy).2.symm).symm
  have total := count (univ : Finset I)
  have all : inside A (univ : Finset I) = univ := by ext; simp [inside]
  rw [all,card_univ,card_univ] at total
  rw [count,total]
  ring

private theorem desc_ratio (n b a : ℕ) (hb : b ≤ n) :
    b.descFactorial a * n^a ≤ n.descFactorial a * b^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases h : a ≤ b
    · have hb' : b-a+a = b := Nat.sub_add_cancel h
      have hn' : n-a+a = n := Nat.sub_add_cancel (h.trans hb)
      have factor : (b-a)*n ≤ (n-a)*b := by nlinarith [Nat.mul_le_mul_right a hb]
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
      calc
        _ = ((b-a)*n)*(b.descFactorial a * n^a) := by ring
        _ ≤ ((n-a)*b)*(n.descFactorial a * b^a) := Nat.mul_le_mul factor ih
        _ = _ := by ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : b < a+1)]; simp

theorem choose_ratio (n b a : ℕ) (hb : b ≤ n) :
    b.choose a * n^a ≤ n.choose a * b^a := by
  apply Nat.le_of_mul_le_mul_left (c:=a.factorial) _ (Nat.factorial_pos _)
  simpa [← Nat.mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose] using desc_ratio n b a hb

def independentInside (k : ℕ) (A B : Finset I) : Finset (Fin k → Equiv.Perm I) :=
  Fintype.piFinset (fun _ => inside A B)

/-- Probability that all k independent matchings send A inside B. -/
theorem independent_bound {n : ℕ} (hn : Fintype.card I = n) (pos : 0 < n) (k : ℕ) (A B : Finset I) :
    ((independentInside k A B).card : ℝ) / Fintype.card (Fin k → Equiv.Perm I) ≤
      ((B.card : ℝ)/n)^(k*A.card) := by
  have hA : A.card ≤ n := hn ▸ card_le_univ A
  have hB : B.card ≤ n := hn ▸ card_le_univ B
  have hn' : 0 < (n:ℝ) := by exact_mod_cast pos
  have ch : 0 < (n.choose A.card : ℝ) := by exact_mod_cast Nat.choose_pos hA
  have perms : 0 < (Fintype.card (Equiv.Perm I) : ℝ) := by exact_mod_cast Fintype.card_pos
  have eqn := inside_count A B
  rw [hn] at eqn
  have eqr : ((inside A B).card:ℝ) * (n.choose A.card) =
      Fintype.card (Equiv.Perm I) * B.card.choose A.card := by exact_mod_cast eqn
  have ratio : ((inside A B).card : ℝ)/Fintype.card (Equiv.Perm I) =
      (B.card.choose A.card : ℝ)/n.choose A.card := by
    rw [div_eq_div_iff perms.ne' ch.ne']; linarith
  have bound : ((B.card.choose A.card : ℝ)/n.choose A.card) ≤ ((B.card : ℝ)/n)^A.card := by
    rw [div_pow,div_le_div_iff₀ ch (pow_pos hn' _)]
    exact_mod_cast (by simpa [Nat.mul_comm] using choose_ratio n B.card A.card hB :
      B.card.choose A.card * n^A.card ≤ B.card^A.card * n.choose A.card)
  simpa [independentInside,Fintype.card_piFinset,Fintype.card_fun,← div_pow,pow_mul,
    Nat.mul_comm k A.card] using (pow_le_pow_left₀ (by positivity) (ratio.le.trans bound) k)

/-- Elementary real upper bound for a binomial coefficient. -/
theorem choose_upper (n a : ℕ) (ha : 0 < a) :
    (n.choose a : ℝ) ≤ (3*(n:ℝ)/a)^a := by
  have aa : (0:ℝ) < a := by exact_mod_cast ha
  have fac : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos _
  have e := Real.pow_div_factorial_le_exp (a:ℝ) aa.le a
  have e' : Real.exp (a:ℝ) ≤ (3:ℝ)^a := by
    rw [show Real.exp (a:ℝ) = Real.exp 1 ^ a by simp [← Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have term := (div_le_iff₀ fac).mp (e.trans e')
  have rat : (1:ℝ)/a.factorial ≤ (3:ℝ)^a/(a:ℝ)^a := by
    rw [div_le_div_iff₀ fac (pow_pos aa _)]
    simpa using term
  calc
    _ ≤ (n:ℝ)^a/a.factorial := Nat.choose_le_pow_div _ _
    _ ≤ (n:ℝ)^a*((3:ℝ)^a/(a:ℝ)^a) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left rat (show 0 ≤ (n:ℝ)^a by positivity)
    _ = _ := by rw [div_pow,mul_pow]; ring


/-- Uniform summable bound for a Hall obstruction of fixed size t. The
probabilistic method only needs total failure probability below one. -/
theorem small_cut_bound {n t : ℕ} (ht : 0 < t) (small : 4*t ≤ n) :
    (n.choose t : ℝ) * n.choose (2*t) * (((2*t:ℕ):ℝ)/n)^(25*t) ≤ (1/100:ℝ)^t := by
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := 2*t/n
  have xpos : 0 < x := by dsimp [x]; positivity
  have xsmall : x ≤ 1/2 := by
    apply (div_le_iff₀ n0).mpr
    have h : 4*(t:ℝ) ≤ n := by exact_mod_cast small
    linarith
  have h1 : (n.choose t : ℝ) ≤ (6/x)^t := by
    convert choose_upper n t ht using 2
    dsimp [x]
    field_simp
    ring
  have h2 : (n.choose (2*t) : ℝ) ≤ (3/x)^(2*t) := by
    convert choose_upper n (2*t) (by omega) using 2
    push_cast
    dsimp [x]
    field_simp
  have fac : (6/x)*((3/x)^2)*x^25 = 54*x^22 := by field_simp; ring
  have bound : 54*x^22 ≤ 1/100 := by
    have e := pow_le_pow_left₀ xpos.le xsmall 22
    norm_num at e ⊢
    linarith
  push_cast
  change _ * x^(25*t) ≤ _
  calc
    _ ≤ ((6/x)^t * (3/x)^(2*t)) * x^(25*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ = (54*x^22)^t := by rw [← fac,pow_mul,pow_mul,← mul_pow,← mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) bound _

/-- Missing a rectangle of side floor(n/4)+1 costs less than a quarter after
taking the union bound over both vertex subsets. -/
theorem large_cut_bound {n : ℕ} (hn : 0 < n) :
    (n.choose (n/4+1) : ℝ)^2 * (((n-(n/4+1):ℕ):ℝ)/n)^(25*(n/4+1)) ≤ 1/4 := by
  let r := n/4+1
  have hr : 0 < r := Nat.succ_pos _
  have rn : r ≤ n := by dsimp [r]; omega
  have n4 : n ≤ 4*r := by dsimp [r]; omega
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have q : (((n-r:ℕ):ℝ)/n) ≤ 3/4 := by
    apply (div_le_iff₀ npos).mpr
    rw [Nat.cast_sub rn]
    have h : (n:ℝ) ≤ 4*r := by exact_mod_cast n4
    linarith
  have bin : (n.choose r : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n r
  have h2 : ((2:ℝ)^n)^2 ≤ ((4:ℝ)^4)^r := by
    rw [← pow_mul,← pow_mul,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have rate : (4:ℝ)^4*(3/4)^25 ≤ 1/4 := by norm_num
  change (n.choose r : ℝ)^2 * _^(25*r) ≤ 1/4
  calc
    _ ≤ ((4:ℝ)^4)^r * (3/4)^(25*r) := mul_le_mul ((pow_le_pow_left₀ (by positivity) bin 2).trans h2)
      (pow_le_pow_left₀ (by positivity) q _) (by positivity) (by positivity)
    _ = ((4:ℝ)^4*(3/4)^25)^r := by rw [pow_mul (3/4:ℝ),mul_pow]
    _ ≤ (1/4:ℝ)^r := pow_le_pow_left₀ (by positivity) rate _
    _ ≤ _ := by simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) hr

end KotzigPermutation
