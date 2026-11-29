import research.KotzigFinishingLaw

/-! # Degree variance for a round of independent deletions

A row survives when every coin in its finite footprint survives. Two rows
may overlap. If every coin belongs to at most L footprints, the variance
is at most the deletion probability times L times the total footprint size.
For a nibble this applies after fixing the survival of the central vertex.
-/
namespace KotzigNibbleVariance
open Finset KotzigReservoir KotzigFinishingLaw
variable {Ω I A : Type*} [Fintype Ω] [DecidableEq A]

private theorem loss_pow (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (m : ℕ) :
    1-s^m ≤ (1-s)*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := pow_le_one₀ s0 s1 (n:=m)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s1)]

private theorem covariance_bound (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (X Y : Finset A) :
    s^(X ∪ Y).card - s^X.card*s^Y.card ≤ (1-s)*(X ∩ Y).card := by
  rw [← pow_add,← card_union_add_card_inter X Y,pow_add]
  have un := pow_le_one₀ s0 s1 (n:=(X ∪ Y).card)
  have inter := pow_le_one₀ s0 s1 (n:=(X ∩ Y).card)
  nlinarith [loss_pow s s0 s1 (X ∩ Y).card,
    mul_nonneg (sub_nonneg.mpr un) (sub_nonneg.mpr inter)]

private theorem overlap_sum (T : Finset I) (row : I → Finset A) (X : Finset A) (L : ℕ)
    (load : ∀ a ∈ X, (T.filter (fun i => a ∈ row i)).card ≤ L) :
    (∑ j ∈ T, (X ∩ row j).card) ≤ X.card*L := by
  classical
  have eq (j) : (X ∩ row j).card = ∑ a ∈ X, if a ∈ row j then 1 else 0 := by
    simp only [sum_boole]
    congr 1
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _a ∈ X, L := by
      apply sum_le_sum
      intro a ha
      simpa using load a ha
    _ = _ := by simp

def survivors (T : Finset I) (row : I → Finset A) (coins : Ω → Finset A) (ω : Ω) : ℕ :=
  (T.filter (fun i => row i ⊆ coins ω)).card

/-- Exact first moment and a variance bound for all surviving rows. The
underlying finite sample can contain unrelated or redundant randomness. -/
theorem moments (ρ : Ω → ℝ) (coins : Ω → Finset A) (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (law : Cylinders univ ρ coins s) (T : Finset I) (row : I → Finset A) (L : ℕ)
    (load : ∀ a, (T.filter (fun i => a ∈ row i)).card ≤ L) :
    let μ := ∑ i ∈ T, s^(row i).card
    (∑ ω, ρ ω * survivors T row coins ω) = μ ∧
    (∑ ω, ρ ω * ((survivors T row coins ω:ℝ)-μ)^2) ≤
      (1-s)*L*(∑ i ∈ T, ((row i).card:ℝ)) := by
  classical
  intro μ
  let Z (i : I) (ω : Ω) : ℝ := if row i ⊆ coins ω then 1 else 0
  have count (ω : Ω) : (survivors T row coins ω:ℝ) = ∑ i ∈ T, Z i ω := by
    simp [survivors,Z]
  have norm : (∑ ω, ρ ω) = 1 := by simpa using law ∅
  have mean (i : I) : (∑ ω, ρ ω * Z i ω) = s^(row i).card := by
    simpa [Z,mul_ite] using law (row i)
  have both (i j : I) : (∑ ω, ρ ω * (Z i ω * Z j ω)) = s^(row i ∪ row j).card := by
    rw [← law (row i ∪ row j)]
    apply sum_congr rfl
    intro ω _
    by_cases a : row i ⊆ coins ω <;> by_cases b : row j ⊆ coins ω <;> simp [Z,Finset.union_subset_iff,a,b]
  have avg : (∑ ω, ρ ω * survivors T row coins ω) = μ := by
    simp_rw [count,mul_sum]
    rw [sum_comm]
    simp only [mean,μ]
  refine ⟨avg,?_⟩
  have second : (∑ ω, ρ ω*(survivors T row coins ω:ℝ)^2) =
      ∑ i ∈ T, ∑ j ∈ T, s^(row i ∪ row j).card := by
    simp_rw [count,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => both i j)
  have variance : (∑ ω, ρ ω * ((survivors T row coins ω:ℝ)-μ)^2) =
      (∑ ω, ρ ω*(survivors T row coins ω:ℝ)^2) - μ^2 := by
    have expand (ω : Ω) : ρ ω*((survivors T row coins ω:ℝ)-μ)^2 =
        ρ ω*(survivors T row coins ω:ℝ)^2 - (ρ ω*survivors T row coins ω)*(2*μ) + ρ ω*μ^2 := by ring
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,norm,avg]
    ring
  rw [variance,second]
  have sq : μ^2 = ∑ i ∈ T, ∑ j ∈ T, s^(row i).card*s^(row j).card := by
    simp only [μ,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
  rw [sq,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (1-s)*((row i ∩ row j).card:ℝ) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => covariance_bound s s0 s1 _ _))
    _ ≤ ∑ i ∈ T, (1-s)*(L*(row i).card) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr s1)
      rw [mul_comm]
      exact_mod_cast overlap_sum T row (row i) L (fun a _ => load a)
    _ = _ := by simp [mul_sum,mul_assoc]

/-- Chebyshev's bound in the finite cylinder model. -/
theorem deviation (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (coins : Ω → Finset A)
    (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (law : Cylinders univ ρ coins s)
    (T : Finset I) (row : I → Finset A) (L : ℕ)
    (load : ∀ a, (T.filter (fun i => a ∈ row i)).card ≤ L) (z : ℝ) (z0 : 0 ≤ z) :
    prob ρ (fun ω => z ≤ |(survivors T row coins ω:ℝ) - ∑ i ∈ T, s^(row i).card|) * z^2 ≤
      (1-s)*L*(∑ i ∈ T, ((row i).card:ℝ)) := by
  classical
  apply le_trans _ (moments ρ coins s s0 s1 law T row L load).2
  unfold prob
  rw [sum_mul]
  apply sum_le_sum
  intro ω _
  split
  · rename_i h
    simpa only [sq_abs] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 h 2) (nn ω)
  · rw [zero_mul]; exact mul_nonneg (nn ω) (sq_nonneg _)

private theorem power_gap (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) {m n b : ℕ}
    (mn : m ≤ n) (gap : n ≤ m+b) :
    s^n ≤ s^m ∧ s^m ≤ s^n+(1-s)*b := by
  refine ⟨pow_le_pow_of_le_one s0 s1 mn,?_⟩
  have eq : s^n = s^m*s^(n-m) := by rw [← pow_add]; congr 1; omega
  have h := (loss_pow s s0 s1 (n-m)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show n-m ≤ b by omega)) (sub_nonneg.mpr s1))
  rw [eq]
  nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ s0 s1 (n:=m)))
      (sub_nonneg.mpr (pow_le_one₀ s0 s1 (n:=n-m)))]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An incidence system for one nibble round. Real edges are represented
by distinct coins incident to all three endpoints. Private rejection coins
can be added to make every vertex incident to exactly D coins. -/
theorem residual_degree (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (coins : Ω → Finset A)
    (s : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (law : Cylinders univ ρ coins s)
    (star : V → Finset A) (D k : ℕ) (regular : ∀ v, (star v).card = D)
    (codeg : ∀ u v, u ≠ v → (star u ∩ star v).card ≤ k)
    (arity : ∀ a, (univ.filter (fun v => a ∈ star v)).card ≤ 3)
    (x : V) (T : Finset I) (coin : I ↪ A) (l r : I → V)
    (incident : ∀ i ∈ T, coin i ∈ star x ∧ coin i ∈ star (l i) ∧ coin i ∈ star (r i))
    (distinct : ∀ i ∈ T, l i ≠ r i ∧ l i ≠ x ∧ r i ≠ x)
    (z : ℝ) (z0 : 0 ≤ z) :
    let degree (ω : Ω) := (T.filter (fun i => star (l i) ∪ star (r i) ⊆ coins ω)).card
    prob ρ (fun ω => star x ⊆ coins ω ∧
        z + (1-s)*(3*k)*T.card ≤ |(degree ω:ℝ)-T.card*s^(2*D)|) * z^2 ≤
      (1-s)*(3*k)*(T.card*(2*D)) := by
  classical
  intro degree
  let row (i : I) := (star (l i) ∪ star (r i)) \ star x
  have sizes (i : I) (hi : i ∈ T) : (row i).card ≤ 2*D ∧ 2*D ≤ (row i).card+3*k := by
    have lr := card_union_add_card_inter (star (l i)) (star (r i))
    have rem := card_sdiff_add_card_inter (star (l i) ∪ star (r i)) (star x)
    have over := card_union_le (star (l i) ∩ star x) (star (r i) ∩ star x)
    rw [← union_inter_distrib_right] at over
    have h := distinct i hi
    have c₁ := codeg _ _ h.1
    have c₂ := codeg _ _ h.2.1
    have c₃ := codeg _ _ h.2.2
    simp only [regular] at lr
    dsimp [row]; omega
  let touch (v : V) := T.filter (fun i => v = l i ∨ v = r i)
  have few (v : V) (ne : v ≠ x) : (touch v).card ≤ k := by
    have incl : (touch v).map coin ⊆ star x ∩ star v := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨ti,e⟩ := mem_filter.mp hi
      have inc := incident i ti
      exact mem_inter.mpr ⟨inc.1,e.elim (fun eq => eq ▸ inc.2.1) (fun eq => eq ▸ inc.2.2)⟩
    simpa using (card_le_card incl).trans (codeg x v ne.symm)
  have load (a : A) : (T.filter (fun i => a ∈ row i)).card ≤ 3*k := by
    let W := univ.filter (fun v => a ∈ star v ∧ v ≠ x)
    have sw : W.card ≤ 3 := (card_le_card (show W ⊆ univ.filter (fun v => a ∈ star v) from
      fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)).trans (arity a)
    have incl : T.filter (fun i => a ∈ row i) ⊆ W.biUnion touch := by
      intro i hi
      obtain ⟨ti,h⟩ := mem_filter.mp hi
      obtain ⟨v,_⟩ := mem_sdiff.mp h
      rcases mem_union.mp v with hl|hr
      · exact mem_biUnion.mpr ⟨l i,mem_filter.mpr ⟨mem_univ _,hl,(distinct i ti).2.1⟩,
          mem_filter.mpr ⟨ti,Or.inl rfl⟩⟩
      · exact mem_biUnion.mpr ⟨r i,mem_filter.mpr ⟨mem_univ _,hr,(distinct i ti).2.2⟩,
          mem_filter.mpr ⟨ti,Or.inr rfl⟩⟩
    exact (card_le_card incl).trans ((card_biUnion_le_card_mul W touch k
      (fun v hv => few v (mem_filter.mp hv).2.2)).trans (Nat.mul_le_mul_right k sw))
  let μ := ∑ i ∈ T, s^(row i).card
  have bias : |μ - T.card*s^(2*D)| ≤ (1-s)*(3*k)*T.card := by
    have low : (∑ _i ∈ T, s^(2*D)) ≤ μ := sum_le_sum (fun i hi =>
      (power_gap s s0 s1 (sizes i hi).1 (sizes i hi).2).1)
    have high : μ ≤ ∑ _i ∈ T, (s^(2*D)+(1-s)*(3*k:ℕ)) := sum_le_sum (fun i hi =>
      (power_gap s s0 s1 (sizes i hi).1 (sizes i hi).2).2)
    simp only [sum_const,nsmul_eq_mul] at low high
    rw [abs_of_nonneg (sub_nonneg.mpr low)]
    push_cast at high
    linarith
  have sub (ω : Ω) (hx : star x ⊆ coins ω) : degree ω = survivors T row coins ω := by
    apply congrArg Finset.card
    apply filter_congr
    intro i _
    exact ⟨fun h => sdiff_subset.trans h,fun h a ha => by
      by_cases ax : a ∈ star x
      · exact hx ax
      · exact h (mem_sdiff.mpr ⟨ha,ax⟩)⟩
  have fine := deviation ρ nn coins s s0 s1 law T row (3*k) load z z0
  refine le_trans (mul_le_mul_of_nonneg_right (prob_mono ρ nn ?_) (sq_nonneg z)) (le_trans fine ?_)
  · intro ω h
    obtain ⟨hx,far⟩ := h
    rw [sub ω hx] at far
    have triangle := abs_sub_le (survivors T row coins ω:ℝ) μ (T.card*s^(2*D))
    change z ≤ |(survivors T row coins ω:ℝ)-μ|
    linarith
  · push_cast
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr s1) (by positivity))
    simpa using sum_le_sum (s:=T) (fun i hi => (show ((row i).card:ℝ) ≤ 2*D by exact_mod_cast (sizes i hi).1))

end KotzigNibbleVariance
