import research.KotzigCoupling

/-! # Degrees into independent random colour and vertex sets
Montgomery–Pokrovskiy–Sudakov Lemma 3.15, with an explicit finite probability bound.
At an anchor, the two neighbours of each colour give two injections. Each
injection has the exact binomial generating function, even though the two
counts share the same colour coins.
-/
namespace KotzigDegrees
open Finset KotzigReservoir KotzigCoupling KotzigRandomSwitcher
variable {A K V : Type*} [Fintype A] [Fintype K] [Fintype V] [DecidableEq A] [DecidableEq K] [DecidableEq V]

theorem cylinder (p : A → ℝ) (s : Finset A) :
    (∑ w : A → Bool, if s ⊆ bitSet w then weight p w else 0) = ∏ i ∈ s, p i := by
  classical
  let fac (i : A) (b : Bool) : ℝ := if b then p i else if i ∈ s then 0 else 1-p i
  have term (w) : (if s ⊆ bitSet w then weight p w else 0) = ∏ i, fac i (w i) := by
    by_cases h : s ⊆ bitSet w
    · rw [if_pos h]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · have e := (mem_filter.mp (h hi)).2
        simp [fac,e]
      · simp [fac,hi]
    · rw [if_neg h]
      obtain ⟨i,hi,hn⟩ := not_subset.mp h
      have e : w i = false := by simpa [bitSet] using hn
      exact (prod_eq_zero (mem_univ i) (by simp [fac,hi,e])).symm
  simp_rw [term]
  rw [← Fintype.prod_sum]
  have local' (i) : (∑ b : Bool, fac i b) = if i ∈ s then p i else 1 := by
    by_cases hi : i ∈ s <;> simp [fac,hi]
  simp_rw [local']
  rw [prod_ite]
  simp

def arm (f : K ↪ V) (w : K ⊕ V → Bool) : Finset K :=
  univ.filter (fun d => w (Sum.inl d) = true ∧ w (Sum.inr (f d)) = true)

theorem arm_cylinders (f : K ↪ V) (η μ : ℝ) :
    Cylinders univ (weight (rates η μ)) (arm f) (η*μ) := by
  classical
  intro s
  let L : K ↪ K ⊕ V := Function.Embedding.inl
  let R : K ↪ K ⊕ V := f.trans Function.Embedding.inr
  let U := s.map L ∪ s.map R
  have equivalent (w) : s ⊆ arm f w ↔ U ⊆ bitSet w := by
    constructor
    · intro h z hz
      rcases mem_union.mp hz with l|r
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp l
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h hi)).2.1⟩
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp r
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h hi)).2.2⟩
    · intro h d hd
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (mem_union_left _ (mem_map.mpr ⟨d,hd,rfl⟩)))).2,
        (mem_filter.mp (h (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩)))).2⟩
  simp_rw [equivalent]
  rw [cylinder]
  have dis : Disjoint (s.map L) (s.map R) := by
    apply disjoint_left.mpr
    intro z hl hr
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    obtain ⟨j,_,eq⟩ := mem_map.mp hr
    cases eq
  change (∏ i ∈ s.map L ∪ s.map R, rates η μ i) = _
  rw [prod_union dis,prod_map,prod_map,mul_pow]
  simp [L,R,rates]

private theorem arm_tail (f : K ↪ V) (η μ : ℝ) (η0 : 0 ≤ η) (μ0 : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1) :
    mass (rates η μ) (fun w => ((arm f w).card:ℝ) < η*μ*Fintype.card K/2) ≤
      Real.exp (-(η*μ*(Fintype.card K))/8) := by
  classical
  let p := η*μ
  let n : ℝ := Fintype.card K
  have p0 : 0 ≤ p := mul_nonneg η0 μ0
  have p1 : p ≤ 1 := (mul_le_mul η1 μ1 μ0 zero_le_one).trans_eq (by ring)
  have mg := block_transform univ (weight (rates η μ)) (arm f) p (Real.exp (-1)) (arm_cylinders f η μ)
    univ (fun i => {i}) (by intro i _ j _ ne; simpa using ne)
  have mg' : (∑ w, weight (rates η μ) w * Real.exp (-(↑(arm f w).card))) =
      (1+(Real.exp (-1)-1)*p)^(Fintype.card K) := by
    simpa [← Real.exp_nat_mul] using mg
  have ep : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have bb : 0 ≤ 1+(Real.exp (-1)-1)*p := by nlinarith [mul_nonneg (Real.exp_pos (-1)).le p0]
  have bound : (1+(Real.exp (-1)-1)*p)^(Fintype.card K) ≤ Real.exp (n*((Real.exp (-1)-1)*p)) := by
    rw [show Real.exp (n*((Real.exp (-1)-1)*p)) = (Real.exp ((Real.exp (-1)-1)*p))^(Fintype.card K) from Real.exp_nat_mul ..]
    exact pow_le_pow_left₀ bb (by linarith [Real.add_one_le_exp ((Real.exp (-1)-1)*p)]) _
  let bad (w : K ⊕ V → Bool) := ((arm f w).card:ℝ) < p*n/2
  have h : mass (rates η μ) bad * Real.exp (-(p*n/2)) ≤ ∑ w, weight (rates η μ) w * Real.exp (-(↑(arm f w).card)) := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro w _
    have nn := weight_nonneg (rates (V:=V) (K:=K) η μ) (fun j => by cases j <;> assumption)
      (fun j => by cases j <;> assumption) w
    by_cases e : bad w
    · rw [if_pos e]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [bad] at e; linarith)) nn
    · rw [if_neg e,zero_mul]
      exact mul_nonneg nn (Real.exp_pos _).le
  rw [mg'] at h
  apply le_trans ((le_div_iff₀ (Real.exp_pos _)).mpr (h.trans bound))
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  change _ ≤ -(p*n)/8
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right ep (mul_nonneg p0 n0)]

def available (colour : V → V → K) (w : K ⊕ V → Bool) (x : V) : Finset V :=
  univ.filter (fun v => v ≠ x ∧ w (Sum.inr v) = true ∧ w (Sum.inl (colour x v)) = true)

/-- At one anchor there are two disjoint labelled witness sets. -/
private theorem witnesses (colour : V → V → K) (x : V) (two : ∀ d, (neighbours colour x d).card = 2) :
    ∃ l r : K ↪ V, ∀ w, (arm l w).card + (arm r w).card ≤ (available colour w x).card := by
  classical
  choose l r ne eq using fun d => card_eq_two.mp (two d)
  have lm d : l d ∈ neighbours colour x d := (eq d) ▸ mem_insert_self _ _
  have rm d : r d ∈ neighbours colour x d := (eq d) ▸ mem_insert_of_mem (mem_singleton_self _)
  have inj (f : K → V) (ok : ∀ d, f d ∈ neighbours colour x d) : Function.Injective f := by
    intro i j e
    exact (mem_filter.mp (ok i)).2.2.symm.trans ((congrArg (colour x) e).trans (mem_filter.mp (ok j)).2.2)
  let L : K ↪ V := ⟨l,inj _ lm⟩
  let R : K ↪ V := ⟨r,inj _ rm⟩
  refine ⟨L,R,?_⟩
  intro w
  have sub (f : K ↪ V) (ok : ∀ d, f d ∈ neighbours colour x d) : (arm f w).map f ⊆ available colour w x := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hv
    obtain ⟨different,c⟩ := (mem_filter.mp (ok d)).2
    obtain ⟨cw,vw⟩ := (mem_filter.mp hd).2
    exact mem_filter.mpr ⟨mem_univ _,different,vw,by rw [c]; exact cw⟩
  have dis : Disjoint ((arm L w).map L) ((arm R w).map R) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    obtain ⟨j,_,e⟩ := mem_map.mp hw
    have same : j = i := (mem_filter.mp (rm j)).2.2.symm.trans ((congrArg (colour x) e).trans (mem_filter.mp (lm i)).2.2)
    subst j
    exact ne i e.symm
  simpa [card_union_of_disjoint dis] using card_le_card (union_subset (sub L lm) (sub R rm))

/-- MPS Lemma 3.15. Simultaneously every vertex has at least ημn available
neighbours, except on an event of mass at most 2|V| exp(-ημn/8). -/
theorem degrees_failure (colour : V → V → K) (two : ∀ x d, (neighbours colour x d).card = 2)
    (η μ : ℝ) (η0 : 0 ≤ η) (μ0 : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1) :
    mass (rates η μ) (fun w => ∃ x, ((available colour w x).card:ℝ) < η*μ*Fintype.card K) ≤
      Fintype.card V * (2*Real.exp (-(η*μ*(Fintype.card K))/8)) := by
  classical
  let n : ℝ := Fintype.card K
  let bad (x : V) (w : K ⊕ V → Bool) := ((available colour w x).card:ℝ) < η*μ*n
  let E := Real.exp (-(η*μ*n)/8)
  have single (x : V) : mass (rates η μ) (bad x) ≤ 2*E := by
    obtain ⟨l,r,sz⟩ := witnesses colour x (two x)
    let low (f : K ↪ V) (w : K ⊕ V → Bool) := ((arm f w).card:ℝ) < η*μ*n/2
    have cover (w) (h : bad x w) : low l w ∨ low r w := by
      have sum : ((arm l w).card:ℝ) + (arm r w).card ≤ (available colour w x).card := by exact_mod_cast sz w
      by_contra! h'
      dsimp only [bad] at h
      dsimp only [low] at h'
      linarith [h'.1,h'.2]
    have h : mass (rates η μ) (bad x) ≤ mass (rates η μ) (low l) + mass (rates η μ) (low r) := by
      unfold mass
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro w _
      have nn := weight_nonneg (rates (K:=K) (V:=V) η μ) (fun j => by cases j <;> assumption)
        (fun j => by cases j <;> assumption) w
      by_cases hx : bad x w
      · rcases cover _ hx with hl|hr <;> split_ifs <;> first | contradiction | linarith
      · rw [if_neg hx]; split_ifs <;> linarith
    have hl : mass (rates η μ) (low l) ≤ E := arm_tail l η μ η0 μ0 η1 μ1
    have hr : mass (rates η μ) (low r) ≤ E := arm_tail r η μ η0 μ0 η1 μ1
    linarith
  have uni := union_bound univ (weight (rates (K:=K) (V:=V) η μ)) (fun w _ =>
    weight_nonneg _ (fun j => by cases j <;> assumption) (fun j => by cases j <;> assumption) w)
    univ bad (2*E) (fun x _ => single x)
  calc
    _ = ∑ w : K ⊕ V → Bool, if ∃ x ∈ (univ : Finset V), bad x w then weight (rates η μ) w else 0 := by
      unfold mass
      apply sum_congr rfl
      intro w _
      by_cases e : ∃ x, bad x w
      · have a : ∃ x ∈ (univ : Finset V), bad x w := by simpa using e
        rw [if_pos a,if_pos e]
      · have a : ¬∃ x ∈ (univ : Finset V), bad x w := by simpa using e
        rw [if_neg a,if_neg e]
    _ ≤ _ := by simpa only [card_univ] using uni

open Filter Topology in
/-- At fixed positive densities the failure bound is o(1/n) on K_(2n+1). -/
theorem degrees_rate {η μ : ℝ} (η0 : 0 < η) (μ0 : 0 < μ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(2*(n:ℝ)+1)*(2*Real.exp (-(η*μ*(n:ℝ))/8))) atTop (𝓝 0) := by
  let q := Real.exp (-(η*μ/8))
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have l (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k (Real.exp_pos _).le q1
  have rate := ((l 2).const_mul 4).add ((l 1).const_mul 2)
  simp only [mul_zero,add_zero] at rate
  apply rate.congr
  intro n
  change 4*((n:ℝ)^2*q^n) + 2*((n:ℝ)^1*q^n) = _
  have eq : Real.exp (-(η*μ*(n:ℝ))/8) = q^n := by
    rw [show -(η*μ*(n:ℝ))/8 = n*(-(η*μ/8)) by ring,Real.exp_nat_mul]
  rw [eq]; ring

end KotzigDegrees
