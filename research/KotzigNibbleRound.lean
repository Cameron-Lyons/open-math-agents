import research.KotzigNibbleVariance

/-! # Matching and uncovered deletions in one nibble round

A real edge enters the matching if its own coin is deleted and all other
coins at its three endpoints survive. Vertices touched by a deletion leave
the residual graph whether or not their edge enters the matching.
-/
namespace KotzigNibbleRound
open Finset KotzigReservoir KotzigFinishingLaw
variable {Ω I A V : Type*} [Fintype Ω] [DecidableEq A] [DecidableEq V]

def selected (coins : Ω → Finset A) (coin : I ↪ A) (support : I → Finset A) (i : I) (ω : Ω) : Prop :=
  coin i ∉ coins ω ∧ (support i).erase (coin i) ⊆ coins ω

/-- Exact probability of an isolated real edge. -/
theorem edge_probability (ρ : Ω → ℝ) (coins : Ω → Finset A) (s : ℝ)
    (law : Cylinders univ ρ coins s) (coin : I ↪ A) (support : I → Finset A) (i : I)
    (inc : coin i ∈ support i) :
    prob ρ (selected coins coin support i) = (1-s)*s^((support i).card-1) := by
  classical
  have partition (ω : Ω) :
      (if (support i).erase (coin i) ⊆ coins ω then ρ ω else 0) =
      (if selected coins coin support i ω then ρ ω else 0) +
      (if support i ⊆ coins ω then ρ ω else 0) := by
    have eq : support i ⊆ coins ω ↔ coin i ∈ coins ω ∧ (support i).erase (coin i) ⊆ coins ω := by
      rw [← insert_subset_iff,insert_erase inc]
    by_cases a : coin i ∈ coins ω <;> by_cases b : (support i).erase (coin i) ⊆ coins ω <;>
      simp [selected,eq,a,b]
  have sum := sum_congr (s₁:=univ) rfl (fun ω _ => partition ω)
  rw [sum_add_distrib,law,law,card_erase_of_mem inc] at sum
  have eq : s^(support i).card = s^((support i).card-1)*s := by
    rw [← pow_succ]
    congr 1
    have := card_pos.mpr (show (support i).Nonempty from ⟨_,inc⟩)
    omega
  unfold prob; rw [eq] at sum; linarith

omit [Fintype Ω] [DecidableEq V] in
/-- Selected real edges have disjoint endpoints. The definition of an
endpoint's star includes the coin of every real edge through that endpoint. -/
theorem matching (T : Finset I) (ends : I → Finset V) (star : V → Finset A)
    (coin : I ↪ A) (inc : ∀ i ∈ T, ∀ v ∈ ends i, coin i ∈ star v)
    (coins : Ω → Finset A) (ω : Ω) :
    {i | i ∈ T ∧ selected coins coin (fun j => (ends j).biUnion star) i ω}.PairwiseDisjoint ends := by
  classical
  intro i hi j hj ne
  obtain ⟨_,a⟩ := hi
  obtain ⟨tj,b⟩ := hj
  apply disjoint_left.mpr
  intro v vi vj
  exact b.1 (a.2 (mem_erase.mpr ⟨fun eq => ne (coin.injective eq.symm),
    mem_biUnion.mpr ⟨v,vi,inc j tj v vj⟩⟩))

private theorem either_none_or_one [DecidableEq I] (S : Finset I) (h : S.card ≤ 1) (r : ℝ) :
    (if S.Nonempty then r else 0) = S.card*r := by
  by_cases e : S.Nonempty
  · rw [if_pos e,show S.card = 1 by have := card_pos.mpr e; omega]; simp
  · simp [not_nonempty_iff_eq_empty.mp e]

/-- A bound on unusable deleted vertices. At maximum degree D there is only
a quadratic loss in the marking rate; smaller real degree gives an explicit
additional term for private rejection coins. -/
theorem wasted_vertex [DecidableEq I] (ρ : Ω → ℝ) (coins : Ω → Finset A)
    (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (law : Cylinders univ ρ coins s)
    (xstar : Finset A) (D : ℕ) (size : xstar.card = D) (T : Finset I)
    (coin : I ↪ A) (support : I → Finset A)
    (inc : ∀ i ∈ T, coin i ∈ xstar ∧ xstar ⊆ support i ∧ (support i).card ≤ 3*D) :
    prob ρ (fun ω => ¬xstar ⊆ coins ω ∧ ∀ i ∈ T, ¬selected coins coin support i ω) ≤
      (D-T.card:ℝ)*(1-s) + 3*(D:ℝ)^2*(1-s)^2 := by
  classical
  let hit (ω : Ω) := T.filter (fun i => selected coins coin support i ω)
  have one (ω) : (hit ω).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ti,si⟩ := mem_filter.mp hi
    obtain ⟨tj,sj⟩ := mem_filter.mp hj
    by_contra ne
    exact sj.1 (si.2 (mem_erase.mpr ⟨fun eq => ne (coin.injective eq.symm),(inc i ti).2.1 (inc j tj).1⟩))
  have events (ω) :
      (if ¬xstar ⊆ coins ω ∧ ∀ i ∈ T, ¬selected coins coin support i ω then ρ ω else 0) +
      (if xstar ⊆ coins ω then ρ ω else 0) +
      (∑ i ∈ T, if selected coins coin support i ω then ρ ω else 0) = ρ ω := by
    have sum : (∑ i ∈ T, if selected coins coin support i ω then ρ ω else 0) =
        (if (hit ω).Nonempty then ρ ω else 0) := by
      rw [sum_ite,either_none_or_one _ (one ω)]
      simp [hit]
    rw [sum]
    by_cases surv : xstar ⊆ coins ω
    · have none : ∀ i ∈ T, ¬selected coins coin support i ω := fun i ti m => m.1 (surv (inc i ti).1)
      have empty : ¬(hit ω).Nonempty := fun ⟨i,hi⟩ => none i (mem_filter.mp hi).1 (mem_filter.mp hi).2
      simp [surv,empty]
    · by_cases e : (hit ω).Nonempty
      · obtain ⟨i,hi⟩ := e
        have no : ¬∀ i ∈ T, ¬selected coins coin support i ω := fun h => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
        simp [surv,no,show (hit ω).Nonempty from ⟨i,hi⟩]
      · have none : ∀ i ∈ T, ¬selected coins coin support i ω := fun i ti si => e ⟨i,mem_filter.mpr ⟨ti,si⟩⟩
        rw [if_pos ⟨surv,none⟩,if_neg surv,if_neg e]; ring
  have total := sum_congr (s₁:=univ) rfl (fun ω _ => events ω)
  have norm : ∑ ω, ρ ω = 1 := by simpa using law ∅
  rw [sum_add_distrib,sum_add_distrib,law,size,sum_comm (s:=univ) (t:=T),norm] at total
  have item (i) (ti : i ∈ T) :
      (1-s)*(1-(1-s)*(3*D)) ≤ prob ρ (selected coins coin support i) := by
    rw [edge_probability ρ coins s law coin support i ((inc i ti).2.1 (inc i ti).1)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr s1)
    have power := KotzigNibbleVariance.loss_pow s s0 s1 ((support i).card-1)
    have degree : (((support i).card-1:ℕ):ℝ) ≤ 3*D := by exact_mod_cast (show (support i).card-1 ≤ 3*D by have := (inc i ti).2.2; omega)
    linarith [mul_le_mul_of_nonneg_left degree (sub_nonneg.mpr s1)]
  have lower := sum_le_sum (s:=T) (fun i hi => item i hi)
  simp only [sum_const,nsmul_eq_mul] at lower
  have cap : T.card ≤ D := by
    have : T.map coin ⊆ xstar := fun a ha => by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      exact (inc i hi).1
    simpa [size] using card_le_card this
  have cmp := mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ D by exact_mod_cast cap) (show 0 ≤ 3*D*(1-s)^2 by positivity)
  have missing := KotzigNibbleVariance.loss_pow s s0 s1 D
  let W (ω : Ω) := ¬xstar ⊆ coins ω ∧ ∀ i ∈ T, ¬selected coins coin support i ω
  have wsum : prob ρ W = ∑ ω, if ¬xstar ⊆ coins ω ∧ ∀ i ∈ T, ¬selected coins coin support i ω then ρ ω else 0 := by
    unfold prob
    apply sum_congr rfl
    intro ω _
    by_cases hw : W ω <;> dsimp only [W] at hw ⊢ <;> simp only [hw,if_false]
  have esum (i : I) : prob ρ (selected coins coin support i) = ∑ ω, if selected coins coin support i ω then ρ ω else 0 := by
    unfold prob
    apply sum_congr rfl
    intro ω _
    by_cases h : selected coins coin support i ω <;> simp [h]
  change prob ρ W ≤ _
  rw [wsum]
  simp_rw [esum] at lower
  linarith only [total,lower,cmp,missing]

end KotzigNibbleRound
