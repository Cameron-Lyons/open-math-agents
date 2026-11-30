import research.KotzigThinning
import research.KotzigFinishingEstimateFinite

/-! # Finite finishing with the original cyclic reservoirs

The large target reservoir is split into two disjoint product-marginal
reservoirs, and the small colour reservoir is thinned independently on an
enlarged space. The matchings descend to the original sample.
-/
namespace KotzigFinishingReservoirFinite
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed KotzigThinning

private theorem masked_sub {A : Type*} [Fintype A] [DecidableEq A] (b : Bool) (x y : A → Bool) :
    bitSet (masked b x y) ⊆ bitSet x := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩

/-- All densities may vary with n; the regularity and rounding gates are explicit. -/
theorem finishing {n : ℕ} (hn : 0 < n) (P r g μ η α β t ζ : ℝ)
    (p1 : P ≤ 1) (r0 : 0 < r) (r1 : r < 1) (roomP : r/2 < P)
    (η0 : 0 < η) (ηg : η ≤ g) (g1 : g ≤ 1) (μ0 : 0 < μ) (μ1 : μ ≤ 1)
    (α0 : 0 < α) (β0 : 0 < β) (β1 : β ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1)
    (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1/8)
    (ζγ : ζ ≤ KotzigNibblePolynomialMargin.tolerance (r^2/5) (β/20)/20)
    (ζβ : ζ ≤ β/10) (ζr : ζ ≤ (1-r)/2)
    (rounding : 2 ≤ β*n) (room : 10 ≤ ζ*n) (cubic : 18 ≤ ζ^3*n)
    (large : 72*(6:ℝ)^4 ≤ (KotzigNibblePolynomialMargin.tolerance (r^2/5) (β/20))^3*(5*n+2)) : ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ),
      (∀ ω, 0 ≤ ρ ω) → ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool)
        (W : Ω → Fin n ⊕ Host n → Bool),
      HasLaw ρ V (fun _ => P) → HasLaw ρ D (fun _ => r) → HasLaw ρ W (rates g μ) →
      (∀ ω, Disjoint (bitSet (V ω)) (bitSet (fun u => W ω (.inr u)))) →
      (∀ ω, Disjoint (bitSet (D ω)) (rainbowPool (W ω))) →
      ∀ a cap slack : ℕ, α*n ≤ a → a ≤ ⌊r*n⌋₊+1 → 32*(cap:ℝ) ≤ (P-r/2)*a →
        3*(⌊β*n⌋₊:ℝ) ≤ η*μ*n → (r+η+4*t)*n+(⌊β*n⌋₊:ℝ) ≤ (⌊r*n⌋₊:ℝ)+slack →
        prob ρ (fun ω => ¬completes hn
          (bitSet (V ω) ∪ bitSet (fun u => W ω (.inr u))) (bitSet (D ω) ∪ rainbowPool (W ω))
          ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack) ≤ KotzigFinishingEstimateFinite.error n (P-r/2) η μ β t ζ a := by
  classical
  have P0 : 0 < P := by linarith
  have g0 : 0 < g := η0.trans_le ηg
  let x := (r/2)/P
  let y := η/g
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have x1 : x ≤ 1 := (div_le_iff₀ P0).mpr (by linarith)
  have y0 : 0 ≤ y := by dsimp [y]; positivity
  have y1 : y ≤ 1 := (div_le_iff₀ g0).mpr (by linarith)
  have px : P*x = r/2 := by dsimp [x]; field_simp
  have gy : g*y = η := by dsimp [y]; field_simp
  intro Ω _ ρ nn V D W vl dl wl Vdis Ddis a cap slack aL aU small deg budget
  let A := Host n
  let B := Fin n ⊕ A
  let Ω₁ := Ω × (A → Bool)
  let p₁ (_ : A) := x
  let p₂ : B → ℝ := rates y 1
  let ρ₁ := extend ρ p₁
  let ρ₂ := extend ρ₁ p₂
  let v₁ (w : Ω₁) := masked false (V w.1) w.2
  let v₂ (w : Ω₁) := masked true (V w.1) w.2
  have l₁ : HasLaw ρ₁ v₁ (fun _ => P-r/2) := by
    simpa [v₁,ρ₁,p₁,mul_sub,px] using thin_law ρ V (fun _ => P) p₁ vl false
  have l₂ : HasLaw ρ₁ v₂ (fun _ => r/2) := by
    simpa [v₂,ρ₁,p₁,px] using thin_law ρ V (fun _ => P) p₁ vl true
  let w₀ (w : Ω₁ × (B → Bool)) := masked true (W w.1.1) w.2
  have l₀ : HasLaw ρ₂ w₀ (rates η μ) := by
    have l := thin_law ρ₁ (fun w : Ω₁ => W w.1) (rates g μ) p₂ (lift_law ρ p₁ W _ wl) true
    have eq : (fun i : B => rates g μ i * (if true then p₂ i else 1-p₂ i)) = rates η μ := by
      funext i; cases i <;> simp [p₂,rates,gy]
    rw [eq] at l
    exact l
  have nn₁ (w : Ω₁) : 0 ≤ ρ₁ w := mul_nonneg (nn _) (weight_nonneg p₁ (fun _ => x0) (fun _ => x1) _)
  have nn₂ (w : Ω₁ × (B → Bool)) : 0 ≤ ρ₂ w := mul_nonneg (nn₁ _)
    (weight_nonneg p₂ (fun i => by cases i <;> first | exact y0 | exact zero_le_one)
      (fun i => by cases i <;> first | exact y1 | exact le_rfl) _)
  have vs (w : Ω₁) : bitSet (v₁ w) ∪ bitSet (v₂ w) ⊆ bitSet (V w.1) :=
    union_subset (masked_sub false _ _) (masked_sub true _ _)
  have ws (w : Ω₁ × (B → Bool)) : bitSet (fun u : A => w₀ w (.inr u)) ⊆ bitSet (fun u => W w.1.1 (.inr u)) :=
    fun u hu => mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hu).2).1⟩
  have cs (w : Ω₁ × (B → Bool)) : rainbowPool (w₀ w) ⊆ rainbowPool (W w.1.1) :=
    fun d hd => mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hd).2).1⟩
  have dis (w : Ω₁ × (B → Bool)) : Disjoint (bitSet (v₁ w.1)) (bitSet (v₂ w.1)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h := (Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).2
    have q := (Bool.and_eq_true_iff.mp (mem_filter.mp hj).2).2
    cases e : w.1.2 i <;> simp [e] at h q
  have smallWorld := KotzigFinishingEstimateFinite.finishing hn (P-r/2) r η μ β t ζ
    (by linarith) (by linarith) r0 r1 η0.le (ηg.trans g1) μ0.le μ1 β0 β1 t0.le t1
    ζ0 ζ1 ζγ ζβ ζr rounding room cubic large ρ₂ nn₂ (fun w => v₁ w.1) (fun w => v₂ w.1) (fun w => D w.1.1) w₀
    (lift_law ρ₁ p₂ v₁ _ l₁) (lift_law ρ₁ p₂ v₂ _ l₂)
    (lift_law ρ₁ p₂ _ _ (lift_law ρ p₁ D _ dl)) l₀ dis
    (fun w => (Vdis _).mono (vs _) (ws w)) (fun w => (Ddis _).mono_right (cs w))
    a cap slack (by exact_mod_cast ((show (0:ℝ) < α*n by positivity).trans_le aL)) aU small deg budget
  let Fail (ω : Ω) := ¬completes hn (bitSet (V ω) ∪ bitSet (fun u => W ω (.inr u)))
    (bitSet (D ω) ∪ rainbowPool (W ω)) ⌊r*n⌋₊ cap ⌊β*n⌋₊ slack
  have transfer : prob ρ Fail = prob ρ₂ (fun w => Fail w.1.1) :=
    ((marginal ρ₁ p₂ (fun w => Fail w.1)).trans (marginal ρ p₁ Fail)).symm
  change prob ρ Fail ≤ KotzigFinishingEstimateFinite.error n (P-r/2) η μ β t ζ a
  rw [transfer]
  apply le_trans (prob_mono ρ₂ nn₂ ?_) smallWorld
  intro w fail ok
  apply fail
  intro U C clean reserve surplus sz
  have targets := union_subset_union (vs w.1) (ws w)
  obtain ⟨M,G,sub,cov⟩ := ok U C (clean.mono_right targets)
    ((union_subset_union (Subset.rfl (s:=bitSet (D w.1.1))) (cs w)).trans reserve) surplus sz
  exact ⟨M,G,sub,{cov with targets := cov.targets.trans targets}⟩

end KotzigFinishingReservoirFinite
