import research.KotzigReservoirEnlargement

/-! # Raising the two product marginals to the requested final density -/
namespace KotzigRaiseBothPools
open Finset KotzigCoupling KotzigReservoir KotzigThinning KotzigFinishingLaw KotzigReservoirEnlargement
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem raise (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (V : Ω → A → Bool) (C : Ω → B → Bool) (s h : ℝ)
    (sh : s ≤ h) (h1 : h < 1) (vl : HasLaw ρ V (fun _ => s)) (cl : HasLaw ρ C (fun _ => s)) :
    ∃ (θ : (Ω × (A → Bool)) × (B → Bool) → ℝ) (V' : (Ω × (A → Bool)) × (B → Bool) → A → Bool)
      (C' : (Ω × (A → Bool)) × (B → Bool) → B → Bool),
      (∀ z, 0 ≤ θ z) ∧ (∀ E, prob θ (fun z => E z.1.1)=prob ρ E) ∧
      HasLaw θ V' (fun _ => h) ∧ HasLaw θ C' (fun _ => h) ∧
      (∀ z, bitSet (V z.1.1) ⊆ bitSet (V' z)) ∧ ∀ z, bitSet (C z.1.1) ⊆ bitSet (C' z) := by
  let t := (h-s)/(1-s)
  have den : 0 < 1-s := by linarith
  have t0 : 0 ≤ t := div_nonneg (by linarith) den.le
  have t1 : t ≤ 1 := (div_le_one den).mpr (by linarith)
  have eq : s+(1-s)*t=h := by dsimp [t]; field_simp; ring
  let ρ₁ := extend ρ (fun _ : A => t)
  let θ := extend ρ₁ (fun _ : B => t)
  let VF (w : Ω × (A → Bool)) := addField (V w.1) w.2
  let CF (w : (Ω × (A → Bool)) × (B → Bool)) := addField (C w.1.1) w.2
  have Vl : HasLaw ρ₁ VF (fun _ => h) := by simpa [eq] using (supplement ρ V (fun _ => s) (fun _ => t) vl).2
  have Cl := lift_law ρ (fun _ : A => t) C _ cl
  have nn₁ w : 0 ≤ ρ₁ w := mul_nonneg (nn _) (weight_nonneg _ (fun _ => t0) (fun _ => t1) _)
  refine ⟨θ,fun z => VF z.1,CF,fun w => mul_nonneg (nn₁ _) (weight_nonneg _ (fun _ => t0) (fun _ => t1) _),
    fun E => (marginal ρ₁ (fun _ : B => t) _).trans (marginal ρ (fun _ : A => t) E),
    lift_law ρ₁ _ VF _ Vl,by simpa [eq] using (supplement ρ₁ _ _ (fun _ : B => t) Cl).2,?_,?_⟩
  · intro w a ha; exact mem_filter.mpr ⟨mem_univ _,by simp [VF,addField,(mem_filter.mp ha).2]⟩
  · intro w a ha; exact mem_filter.mpr ⟨mem_univ _,by simp [CF,addField,(mem_filter.mp ha).2]⟩

end KotzigRaiseBothPools

