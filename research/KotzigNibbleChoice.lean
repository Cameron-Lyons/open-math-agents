import research.KotzigHypergraphRound

/-! # Selecting a single nibble outcome

Control lost sources, exceptional degrees, and the number of surviving
sources simultaneously. All tolerances and constants are finite.
-/
namespace KotzigNibbleChoice
open Finset KotzigReservoir KotzigFinishingLaw KotzigNibblePadding KotzigHypergraphRound
variable {Ω V I : Type*} [Fintype Ω] [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

noncomputable def count (X : Finset V) (P : V → Ω → Prop) (ω : Ω) : ℕ := by
  classical exact (X.filter (fun v => P v ω)).card

omit [Fintype V] [DecidableEq V] in
private theorem count_tail (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (X : Finset V) (P : V → Ω → Prop)
    (m : ℝ) (m0 : 0 < m) (error : ℝ) (bound : ∀ v ∈ X, prob ρ (P v) ≤ error) :
    prob ρ (fun ω => m ≤ (count X P ω:ℝ)) ≤ X.card*error/m := by
  classical
  apply (le_div_iff₀ m0).mpr
  have first : prob ρ (fun ω => m ≤ (count X P ω:ℝ))*m ≤ ∑ ω, ρ ω*(count X P ω:ℝ) := by
    unfold prob
    rw [sum_mul]
    apply sum_le_sum
    intro ω _
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left h (nn ω)
    · rw [zero_mul]; exact mul_nonneg (nn ω) (Nat.cast_nonneg _)
  apply first.trans
  have split (ω) : ρ ω*(count X P ω:ℝ) = ∑ v ∈ X, if P v ω then ρ ω else 0 := by
    rw [sum_ite]
    simp [count,mul_comm]
  simp_rw [split]
  rw [sum_comm]
  simpa [prob] using sum_le_sum (s:=X) bound

private theorem pick (ρ : Ω → ℝ) (nn : ∀ ω, 0 ≤ ρ ω) (norm : ∑ ω, ρ ω = 1)
    (F G H : Ω → Prop) (small : prob ρ F + prob ρ G + prob ρ H < 1) :
    ∃ ω, ¬F ω ∧ ¬G ω ∧ ¬H ω := by
  classical
  by_contra! bad
  have term (ω) : ρ ω ≤ (if F ω then ρ ω else 0)+(if G ω then ρ ω else 0)+(if H ω then ρ ω else 0) := by
    by_cases f : F ω <;> by_cases g : G ω <;> by_cases h : H ω <;> simp_all
  have sum := sum_le_sum (s:=univ) (fun ω _ => term ω)
  rw [sum_add_distrib,sum_add_distrib,norm] at sum
  exact (not_lt_of_ge sum) small

/-- Uniform degree exceptions, loss among the chosen source class, and its
survival count for one outcome. The hypothesis is an explicit error budget
that can be checked using only scalar parameters. -/
theorem choose_round (E : Finset I) (ends : I → Finset V) (X : Finset V)
    (D k lo : ℕ) (three : ∀ i ∈ E, (ends i).card = 3) (cap : ∀ v, (incident E ends v).card ≤ D)
    (thin : ∀ x v, x ≠ v → (incident E ends x ∩ incident E ends v).card ≤ k)
    (minDegree : ∀ x ∈ X, lo ≤ (incident E ends x).card)
    (s z a b t : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (z0 : 0 < z) (a0 : 0 < a) (b0 : 0 < b) (t0 : 0 < t)
    (budget : X.card*((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2)/a +
      Fintype.card V*((1-s)*(3*k)*(D*(2*D))/z^2)/b + (1-s)*3*(X.card*D)/t^2 < 1) :
    ∃ w : Coins E ends D → Bool,
      ((X \ (live E ends D w ∪ (matchingEdges E ends D w).biUnion ends)).card:ℝ) < a ∧
      ((univ.filter (fun x => x ∈ live E ends D w ∧
        z+(1-s)*(3*k)*D ≤ |((incident (residual E ends D w) ends x).card:ℝ) -
          (incident E ends x).card*s^(2*D)|)).card:ℝ) < b ∧
      |((X ∩ live E ends D w).card:ℝ) - X.card*s^D| < t := by
  classical
  let ρ := @bitMass (Coins E ends D) _ s
  have nn (w) : 0 ≤ ρ w := bitMass_nonneg s0 s1 w
  have law := bit_cylinders (A:=Coins E ends D) s
  have norm : ∑ ω, ρ ω = 1 := by simpa [ρ] using law ∅
  let W x w := x ∉ live E ends D w ∧ x ∉ (matchingEdges E ends D w).biUnion ends
  let B x w := x ∈ live E ends D w ∧ z+(1-s)*(3*k)*D ≤
    |((incident (residual E ends D w) ends x).card:ℝ) - (incident E ends x).card*s^(2*D)|
  let st := pad (incident E ends) D
  let R w := |((X ∩ live E ends D w).card:ℝ) - X.card*s^D|
  have step := one_round E ends D k three cap thin s z s0 s1 z0.le
  have ws := count_tail ρ nn X W a a0 ((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2) (by
    intro x hx
    apply (step.2 x).1.trans
    have dd : (lo:ℝ) ≤ (incident E ends x).card := by exact_mod_cast minDegree x hx
    linarith [mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr s1)])
  have bs := count_tail ρ nn univ B b b0 ((1-s)*(3*k)*(D*(2*D))/z^2) (by
    intro x _
    have d : ((incident E ends x).card:ℝ) ≤ D := by exact_mod_cast cap x
    apply (le_div_iff₀ (sq_pos_of_pos z0)).mpr
    apply le_trans (mul_le_mul_of_nonneg_right (prob_mono ρ nn ?_) (sq_nonneg z))
      (le_trans (step.2 x).2 ?_)
    · intro w h
      exact ⟨h.1,le_trans (add_le_add_right (mul_le_mul_of_nonneg_left d
        (mul_nonneg (sub_nonneg.mpr s1) (by positivity))) _) h.2⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d (by positivity))
        (mul_nonneg (sub_nonneg.mpr s1) (by positivity)))
  have arit (c : Coins E ends D) : (X.filter (fun v => c ∈ st v)).card ≤ 3 := by
    apply le_trans (card_le_card (filter_subset_filter _ (subset_univ X)))
    apply arity
    intro i
    by_cases hi : i ∈ E
    · simpa [incident,hi] using (three i hi).le
    · simp [incident,hi]
  have surv (w) : KotzigNibbleVariance.survivors X st bitSet w = (X ∩ live E ends D w).card := by
    apply congrArg Finset.card
    ext v
    simp [live,st]
  have rs : prob ρ (fun w => t ≤ R w) ≤ (1-s)*3*(X.card*D)/t^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos t0)).mpr
    have h := KotzigNibbleVariance.deviation ρ nn bitSet s s0 s1 law X st 3 arit t t0.le
    simp_rw [surv,show ∀ v, (st v).card = D from fun v => regular _ _ _ (cap v)] at h
    simpa [R] using h
  obtain ⟨w,hw,hb,hr⟩ := pick ρ nn norm (fun w => a ≤ (count X W w:ℝ))
    (fun w => b ≤ (count univ B w:ℝ)) (fun w => t ≤ R w) (by
      simp only [card_univ] at bs
      linarith)
  have eq : X \ (live E ends D w ∪ (matchingEdges E ends D w).biUnion ends) =
      X.filter (fun v => W v w) := by ext v; simp [W,not_or]
  refine ⟨w,?_,?_,lt_of_not_ge hr⟩
  · have cEq : (X.filter (fun v => W v w)).card = count X W w := by
      apply congrArg Finset.card; ext v; simp
    rw [eq,cEq]; exact lt_of_not_ge hw
  · simpa [count,B] using lt_of_not_ge hb

end KotzigNibbleChoice
