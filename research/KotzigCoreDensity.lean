import research.KotzigConditionalStars

/-! # Concentration of the original random core's available resources -/
namespace KotzigCoreDensity
open Finset Filter KotzigReservoir KotzigFinishingLaw KotzigCyclicPrescribed KotzigConditionalStars
variable {n : ℕ} {Ω : Type*} [Fintype Ω]

private theorem either_bound (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (E A B : Ω → Prop)
    (imp : ∀ w, E w → A w ∨ B w) : prob ρ E ≤ prob ρ A+prob ρ B := by
  classical
  unfold prob; rw [← sum_add_distrib]; apply sum_le_sum; intro w _
  have point := imp w
  by_cases e : E w <;> by_cases a : A w <;> by_cases b : B w <;> simp_all

theorem dense_failure (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (X : Ω → Host n → Bool) (Y : Ω → Fin n → Bool)
    (γ t δ : ℝ) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (small : γ+2*t ≤ δ)
    (xl : HasLaw ρ X (fun _ => γ)) (yl : HasLaw ρ Y (fun _ => γ)) :
    prob ρ (fun w => ¬Dense δ (X w) (Y w)) ≤ 2*Real.exp (-t^2*n) := by
  classical
  let bad {A : Type} [Fintype A] (w : A → Bool) := (γ+2*t)*Fintype.card A < ((bitSet w).card:ℝ)
  have v := palette_tail (A:=Host n) (bitMass γ) (bitMass_nonneg γ0 γ1) bitSet γ t γ0 γ1 t0 t1 (bit_cylinders γ)
  have c := palette_tail (A:=Fin n) (bitMass γ) (bitMass_nonneg γ0 γ1) bitSet γ t γ0 γ1 t0 t1 (bit_cylinders γ)
  have vc : prob ρ (fun w => bad (X w)) ≤ Real.exp (-t^2*(2*n+1)) := by
    rw [xl bad]; simpa [bad,KotzigCoupling.mass,prob,bitMass,KotzigCoupling.weight,Host] using v
  have cc : prob ρ (fun w => bad (Y w)) ≤ Real.exp (-t^2*n) := by
    rw [yl bad]; simpa [bad,KotzigCoupling.mass,prob,bitMass,KotzigCoupling.weight] using c
  have uni := either_bound ρ nn (fun w => ¬Dense δ (X w) (Y w)) (fun w => bad (X w)) (fun w => bad (Y w)) (by
    intro w fail; by_contra! h; apply fail
    have vcount : ((univ \ bitSet (X w)).card:ℝ)+(bitSet (X w)).card = 2*n+1 := by
      exact_mod_cast (by simpa [Host] using card_sdiff_add_card_eq_card (subset_univ (bitSet (X w))) :
        (univ \ bitSet (X w)).card + (bitSet (X w)).card = 2*n+1)
    have ccount : ((univ \ bitSet (Y w)).card:ℝ)+(bitSet (Y w)).card = n := by
      exact_mod_cast (by simpa using card_sdiff_add_card_eq_card (subset_univ (bitSet (Y w))) :
        (univ \ bitSet (Y w)).card + (bitSet (Y w)).card = n)
    have hv := h.1; have hc := h.2
    simp [bad,Host] at hv hc
    have extra := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    constructor
    · by_cases p : γ+2*t ≤ 1
      · linarith
      · have dn : 1 ≤ δ := (le_of_not_ge p).trans small
        exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (Nat.cast_nonneg _)
    · linarith)
  have monot : -t^2*(2*n+1) ≤ -t^2*n := mul_le_mul_of_nonpos_left (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (neg_nonpos.mpr (sq_nonneg t))
  linarith [vc.trans (Real.exp_le_exp.mpr monot)]

/-- Transfer the conditional failure estimate to the event that an eligible
embedding fails, allowing the original core density event to fail. -/
theorem remove_dense {Z : Type*} [Fintype Z] (θ : Z → ℝ) (nn : ∀ z, 0 ≤ θ z)
    (old rich fail : Z → Prop) :
    prob θ (fun w => old w ∧ fail w) ≤ prob θ (fun w => (old w ∧ rich w) ∧ fail w)+prob θ (fun w => ¬rich w) :=
  either_bound θ nn _ _ _ (by rintro w ⟨o,f⟩; by_cases e : rich w
                              · exact .inl ⟨⟨o,e⟩,f⟩
                              · exact .inr e)

end KotzigCoreDensity

