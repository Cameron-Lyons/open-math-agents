import research.KotzigAmplification
import research.KotzigAlmostCover
import research.KotzigDegrees

/-! # Probability bounds for the cyclic three-reservoir matching

The sample space may couple the reservoirs arbitrarily, subject to the
stated marginal laws and the required disjointness. The almost-perfect
matching into the middle reservoir is the remaining input from MPS 3.19.
-/
namespace KotzigFinishingLaw
open Finset KotzigReservoir KotzigCoupling KotzigDistributive KotzigRandomSwitcher
open KotzigAlmostCover KotzigCyclicPrescribed KotzigDegrees
variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

noncomputable def prob (ρ : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical exact ∑ ω, if E ω then ρ ω else 0

/-- The distribution of the projected bit vector, on every event. -/
def HasLaw (ρ : Ω → ℝ) (sample : Ω → A → Bool) (p : A → ℝ) : Prop :=
  ∀ E : (A → Bool) → Prop, prob ρ (fun ω => E (sample ω)) = mass p E

/-- A one-sided additive binomial tail for a palette with Bernoulli
inclusion probabilities, on any underlying finite probability space. -/
theorem palette_tail (ρ : Ω → ℝ) (pos : ∀ ω, 0 ≤ ρ ω) (D : Ω → Finset A)
    (p t : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (law : Cylinders univ ρ D p) :
    prob ρ (fun ω => (p+2*t)*Fintype.card A < ((D ω).card:ℝ)) ≤
      Real.exp (-t^2*Fintype.card A) := by
  classical
  let N : ℝ := Fintype.card A
  let E (ω : Ω) := (p+2*t)*N < (D ω).card
  have pgf := block_transform univ ρ D p (Real.exp t) law univ (fun i => {i})
    (by intro i _ j _ ne; simpa using ne)
  have mg : (∑ ω, ρ ω * Real.exp ((D ω).card*t)) = (1+(Real.exp t-1)*p)^(Fintype.card A) := by
    simpa [Real.exp_nat_mul] using pgf
  have markov : prob ρ E * Real.exp ((p+2*t)*N*t) ≤ ∑ ω, ρ ω * Real.exp ((D ω).card*t) := by
    unfold prob
    rw [sum_mul]
    apply sum_le_sum
    intro ω _
    by_cases h : E ω
    · rw [if_pos h]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le t0)) (pos ω)
    · rw [if_neg h,zero_mul]; positivity [pos ω]
  have upper : (1+(Real.exp t-1)*p)^(Fintype.card A) ≤ Real.exp (N*((Real.exp t-1)*p)) := by
    rw [show Real.exp (N*((Real.exp t-1)*p)) = _ from Real.exp_nat_mul ..]
    apply pow_le_pow_left₀
    · nlinarith [mul_nonneg (Real.exp_pos t).le p0]
    · linarith [Real.add_one_le_exp ((Real.exp t-1)*p)]
  have rem := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=t) (by simpa [abs_of_nonneg t0] using t1))).2
  have est : (Real.exp t-1)*p - (p+2*t)*t ≤ -t^2 := by
    nlinarith [mul_le_mul_of_nonneg_right rem p0, mul_nonneg (sub_nonneg.mpr p1) (sq_nonneg t)]
  have h := (le_div_iff₀ (Real.exp_pos _)).mpr ((markov.trans_eq mg).trans upper)
  rw [← Real.exp_sub] at h
  apply le_trans h (Real.exp_le_exp.mpr _)
  have := mul_le_mul_of_nonneg_left est (show 0 ≤ N by dsimp [N]; positivity)
  dsimp [N] at *
  linarith

private theorem projected_palette {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (ρ : Ω → ℝ) (w : Ω → K ⊕ V → Bool) (η μ : ℝ) (law : HasLaw ρ w (rates η μ)) :
    Cylinders univ ρ (fun ω => rainbowPool (w ω)) η := by
  classical
  intro s
  have h := law (fun z => s ⊆ rainbowPool z)
  have step : mass (rates (V:=V) η μ) (fun z => s ⊆ rainbowPool z) = η^s.card := by
    let L : K ↪ K ⊕ V := Function.Embedding.inl
    have equiv (z : K ⊕ V → Bool) : s ⊆ rainbowPool z ↔ s.map L ⊆ bitSet z := by
      constructor
      · intro a x hx
        obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (a hk)).2⟩
      · intro a k hk
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (a (mem_map.mpr ⟨k,hk,rfl⟩))).2⟩
    unfold mass
    simp_rw [equiv]
    rw [cylinder,prod_map]
    simp [L,rates]
  apply Eq.trans _ (h.trans step)
  unfold prob
  apply sum_congr rfl
  intro ω _
  by_cases incl : s ⊆ rainbowPool (w ω) <;> simp [incl]

private theorem prob_union (ρ : Ω → ℝ) (pos : ∀ ω, 0 ≤ ρ ω) (E F : Ω → Prop) :
    prob ρ (fun ω => E ω ∨ F ω) ≤ prob ρ E + prob ρ F := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases a : E ω <;> by_cases b : F ω <;> simp [a,b,pos]

private theorem prob_mono (ρ : Ω → ℝ) (pos : ∀ ω, 0 ≤ ρ ω) {E F : Ω → Prop}
    (sub : ∀ ω, E ω → F ω) : prob ρ E ≤ prob ρ F := by
  classical
  unfold prob
  apply sum_le_sum
  intro ω _
  by_cases e : E ω
  · simp [e,sub ω e]
  · by_cases f : F ω <;> simp [e,f,pos]

def middle {n : ℕ} (hn : 0 < n) (V₂ : Finset (Host n)) (D : Finset (Fin n)) (q b : ℕ) : Prop :=
  ∀ X : Finset (Host n), Disjoint X V₂ → X.card ≤ q →
    ∃ (S : Finset (Host n)) (G : Finset (Fin n)) (M : Finset (Host n × Host n)),
      S ⊆ X ∧ G ⊆ D ∧ X.card ≤ S.card+b ∧ Covers (nd n hn) M S V₂ G

def completes {n : ℕ} (hn : 0 < n) (V : Finset (Host n)) (reserve : Finset (Fin n))
    (q cap b slack : ℕ) : Prop :=
  ∀ (U : Finset (Host n)) (C : Finset (Fin n)), Disjoint U V → reserve ⊆ C →
    U.card + slack ≤ C.card → U.card+b ≤ q+cap →
      ∃ (M : Finset (Host n × Host n)) (G : Finset (Fin n)), G ⊆ C ∧ Covers (nd n hn) M U V G

/-- Finite failure bound. All terms except the middle-reservoir input
are explicit. No independence between the three stages is assumed. -/
theorem cyclic_finishing_bound {n : ℕ} (hn : 0 < n) (ρ : Ω → ℝ) (pos : ∀ ω, 0 ≤ ρ ω)
    (w₁ : Ω → Host n → Bool) (w₀ : Ω → Fin n ⊕ Host n → Bool)
    (V₂ : Ω → Finset (Host n)) (D : Ω → Finset (Fin n))
    (p r η μ t : ℝ) (p0 : 0 < p) (p1 : p ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (η0 : 0 ≤ η) (μ0 : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (first : HasLaw ρ w₁ (fun _ => p)) (last : HasLaw ρ w₀ (rates η μ))
    (palette : Cylinders univ ρ D r)
    (q cap a b slack : ℕ) (a0 : 0 < a) (b0 : 0 < b) (low : a ≤ q+1)
    (small : 32*(cap:ℝ) ≤ p*a) (deg : 3*(b:ℝ) ≤ η*μ*n)
    (budget : (r+η+4*t)*n+b ≤ (q:ℝ)+slack)
    (dt : ∀ ω, Disjoint (bitSet (w₁ ω)) (V₂ ω))
    (dt₀ : ∀ ω, Disjoint (bitSet (w₁ ω) ∪ V₂ ω) (bitSet (fun u => w₀ ω (.inr u))))
    (dc : ∀ ω, Disjoint (D ω) (rainbowPool (w₀ ω))) :
    prob ρ (fun ω => ¬completes hn
      (bitSet (w₁ ω) ∪ V₂ ω ∪ bitSet (fun u => w₀ ω (.inr u)))
      (D ω ∪ rainbowPool (w₀ ω)) q cap b slack) ≤
      prob ρ (fun ω => ¬middle hn (V₂ ω) (D ω) q b) +
        (64*((2*n+1:ℕ):ℝ)^3)^2/((b:ℝ)*(p/2)^2*a)^4 +
        (2*n+1:ℕ)*(2*Real.exp (-(η*μ*n)/8)) + 2*Real.exp (-t^2*n) := by
  classical
  let E ω := ¬middle hn (V₂ ω) (D ω) q b
  let F (ω : Ω) := ¬Good hn (p/2) a b (w₁ ω)
  let H (ω : Ω) := ∃ u, ((available (nd n hn) (w₀ ω) u).card:ℝ) < η*μ*n
  let I (ω : Ω) := (r+2*t)*n < ((D ω).card:ℝ)
  let J (ω : Ω) := (η+2*t)*n < ((rainbowPool (w₀ ω)).card:ℝ)
  have ef := prob_union ρ pos E F
  have efh := prob_union ρ pos (fun ω => E ω ∨ F ω) H
  have efhi := prob_union ρ pos (fun ω => (E ω ∨ F ω) ∨ H ω) I
  have all := prob_union ρ pos (fun ω => ((E ω ∨ F ω) ∨ H ω) ∨ I ω) J
  have hf : prob ρ F ≤ (64*((2*n+1:ℕ):ℝ)^3)^2/((b:ℝ)*(p/2)^2*a)^4 := by
    rw [show prob ρ F = _ from first (fun z => ¬Good hn (p/2) a b z)]
    apply (le_div_iff₀ (by positivity)).mpr
    exact KotzigAmplification.cyclic_square_bound hn p p0.le p1 a b a0
  have hh : prob ρ H ≤ (2*n+1:ℕ)*(2*Real.exp (-(η*μ*n)/8)) := by
    rw [show prob ρ H = _ from last (fun z => ∃ u, ((available (nd n hn) z u).card:ℝ) < η*μ*n)]
    simpa [Host] using degrees_failure (nd n hn) (nd_two hn) η μ η0 μ0 η1 μ1
  have hi : prob ρ I ≤ Real.exp (-t^2*n) := by
    simpa [I] using palette_tail ρ pos D r t r0 r1 t0 t1 palette
  have hj : prob ρ J ≤ Real.exp (-t^2*n) := by
    simpa [J] using palette_tail ρ pos _ η t η0 η1 t0 t1 (projected_palette ρ w₀ η μ last)
  apply le_trans (prob_mono ρ pos (F:=fun ω => (((E ω ∨ F ω) ∨ H ω) ∨ I ω) ∨ J ω) ?_)
  · change _ ≤ prob ρ E + _ + _ + _
    linarith
  intro ω fail
  by_contra! good
  obtain ⟨⟨⟨⟨e,f⟩,h⟩,i⟩,j⟩ := good
  have k₁ : Good hn (p/2) a b (w₁ ω) := not_not.mp f
  have k₂ : middle hn (V₂ ω) (D ω) q b := not_not.mp e
  apply fail
  intro U C dis sub surplus room
  refine almost_cover (nd n hn) (fun u d => (nd_two hn u d).le) U _ _ _ C _ _ q cap a b slack
    (dt ω) (dt₀ ω) (dc ω) sub surplus ?_ room low ?_ ?_ ?_
  · have card := card_union_le (D ω) (rainbowPool (w₀ ω))
    have ii := le_of_not_gt i
    have jj := le_of_not_gt j
    change ((D ω).card:ℝ) ≤ _ at ii
    change ((rainbowPool (w₀ ω)).card:ℝ) ≤ _ at jj
    exact_mod_cast (show (((D ω ∪ rainbowPool (w₀ ω)).card:ℝ)+b) ≤ (q:ℝ)+slack by
      push_cast at *
      linarith [(show ((D ω ∪ rainbowPool (w₀ ω)).card:ℝ) ≤ (D ω).card+(rainbowPool (w₀ ω)).card by exact_mod_cast card)])
  · intro P _ lower size
    have req : 16*(P.card:ℝ) ≤ (p/2)*U.card := by
      have := mul_le_mul_of_nonneg_left ((show (a:ℝ) ≤ U.card by exact_mod_cast lower)) p0.le
      linarith [(show (P.card:ℝ) ≤ cap by exact_mod_cast size)]
    obtain ⟨S,T,G,M,sU,tV,_,gp,miss,cov⟩ := k₁ U P lower req
    exact ⟨S,G,M,sU,gp,by omega,{cov with targets := cov.targets.trans tV}⟩
  · intro X xU size
    exact k₂ X (dis.mono xU (subset_union_right.trans subset_union_left)) size
  · intro u _
    have hh' : η*μ*n ≤ ((available (nd n hn) (w₀ ω) u).card:ℝ) :=
      le_of_not_gt (fun h' => h ⟨u,h'⟩)
    have eq : available (nd n hn) (w₀ ω) u =
        (bitSet (fun v => w₀ ω (.inr v))).filter (fun v => v ≠ u ∧ nd n hn u v ∈ rainbowPool (w₀ ω)) := by
      ext v
      simp only [available,bitSet,rainbowPool,mem_filter,mem_univ,true_and]; tauto
    rw [eq] at hh'
    exact_mod_cast deg.trans hh'

end KotzigFinishingLaw
