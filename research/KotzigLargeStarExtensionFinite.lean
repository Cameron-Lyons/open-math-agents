import research.KotzigConditionalStarsFinite
import research.KotzigLargeStarExtension

/-! # A quantitative randomized large-star extension
The allowed initial density and host-size condition are polynomial in beta.
The original law and exact enlarged-pool laws are preserved. -/
namespace KotzigLargeStarExtensionFinite
open Finset KotzigCyclicPrescribed KotzigFinishingLaw KotzigReservoir KotzigStarCore
  KotzigConditionalStars KotzigCoreDensity KotzigLargeStarExtension

theorem extension (p β : ℝ) (p1 : p < 1) (β0 : 0 < β) (βp : β < p)
    {n : ℕ} (hn : 0 < n) (large : 65536 ≤ β^2*n) :
      ∀ {I J : Type*} [Fintype I] [Fintype J] (R : I → I → Prop) (P : J ↪ I) (deg : J → ℕ) (D : ℕ),
      (∑ j, (deg j:ℝ)) ≤ (1-p)*n → (∀ j, D ≤ deg j) →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) → ∀ (f : Ω → I ↪ Host n)
      (X : Ω → Host n → Bool) (Y : Ω → Fin n → Bool) (γ : ℝ), 0 ≤ γ → γ ≤ β^2/1048576 →
      HasLaw ρ X (fun _ => γ) → HasLaw ρ Y (fun _ => γ) →
      ∃ (θ : Space Ω n → ℝ) (V : Space Ω n → Host n → Bool) (C : Space Ω n → Fin n → Bool),
        (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E (original w))=prob ρ E) ∧
        HasLaw θ V (fun _ => 1-p+β) ∧ HasLaw θ C (fun _ => 1-p+β) ∧
        (∀ w, bitSet (X (original w)) ⊆ bitSet (V w)) ∧ (∀ w, bitSet (Y (original w)) ⊆ bitSet (C w)) ∧
        prob θ (fun w => Core hn (f (original w)) R (bitSet (X (original w))) (bitSet (Y (original w))) ∧
          ¬Extended hn (f (original w)) R P deg (bitSet (V w)) (bitSet (C w)) (bitSet (X (original w))) (bitSet (Y (original w)))) ≤
          2*Real.exp (-(β^2/1048576)^2*n) + Fintype.card J * Real.exp (-(β/16)^2*D) := by
  let α := β/(2*p)
  have p0 := β0.trans βp
  have β1 : β ≤ 1 := (βp.trans p1).le
  have α0 : 0 < α := by dsimp [α]; positivity
  have α1 : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have rate : α*p=β/2 := by dsimp [α]; field_simp
  let δ := (α*p/8)^2/512
  have δeq : δ = β^2/131072 := by dsimp [δ]; rw [rate]; ring
  let t := β^2/1048576
  have t0 : 0 < t := by dsimp [t]; positivity
  have t8 : t ≤ 1/8 := by dsimp [t]; linarith [pow_le_one₀ β0.le β1 (n:=2)]
  have td : t ≤ δ/8 := by rw [δeq]; dsimp [t]; norm_num [div_div]
  have gate : 256 ≤ (α*p/8)^2*n := by rw [rate]; nlinarith only [large]
  intro I J _ _ R P deg D size minDeg Ω _ ρ nn f X Y γ γ0 γsmall xl yl
  have γt : γ ≤ t := γsmall
  have γα : γ ≤ α := by
    have h := mul_le_mul_of_nonneg_left p1.le α0.le
    have sq : β^2 ≤ β := by simpa using pow_le_pow_of_le_one β0.le β1 (show 1 ≤ 2 by norm_num)
    rw [rate] at h
    dsimp [t] at γt
    nlinarith only [h,sq,γt,β0]
  obtain ⟨τ,V,C,τ0,left,vl,cl,subV,subC,bound⟩ :=
    KotzigConditionalStarsFinite.extension p α p0 p1 α0 α1 hn gate R P deg D size minDeg ρ nn f X Y γ xl yl
  let s := 1-(1-γ)*((1-α)*p)
  have sh : s ≤ 1-p+β := by
    have cp := mul_le_mul_of_nonneg_right γα p0.le
    have pos := mul_nonneg γ0 (mul_nonneg α0.le p0.le)
    dsimp [s]; nlinarith
  obtain ⟨θ,V',C',θ0,keep,vl',cl',vv,cc⟩ := KotzigRaiseBothPools.raise τ τ0 V C s (1-p+β) sh (by linarith) vl cl
  refine ⟨θ,V',C',θ0,fun E => (keep _).trans (left E),vl',cl',fun w => (subV w.1.1).trans (vv w),
    fun w => (subC w.1.1).trans (cc w),?_⟩
  let old w := Core hn (f w) R (bitSet (X w)) (bitSet (Y w))
  let fail (w : Ω × (Fin n ⊕ Host n → Bool)) := ¬Extended hn (f w.1) R P deg (bitSet (V w)) (bitSet (C w)) (bitSet (X w.1)) (bitSet (Y w.1))
  have rich := dense_failure ρ nn X Y γ t δ γ0 (by linarith) t0.le (by linarith) (by linarith) xl yl
  have both := remove_dense τ τ0 (fun w => old w.1) (fun w => Dense δ (X w.1) (Y w.1)) fail
  rw [left (fun w => ¬Dense δ (X w) (Y w))] at both
  have first := prob_mono θ θ0 (E:=fun w => old (original w) ∧
    ¬Extended hn (f (original w)) R P deg (bitSet (V' w)) (bitSet (C' w)) (bitSet (X (original w))) (bitSet (Y (original w))))
    (F:=fun w => old w.1.1.1 ∧ fail w.1.1) (by
      rintro w ⟨o,no⟩; exact ⟨o,fun h => no (enlarge h (vv w) (cc w))⟩)
  rw [keep (fun w => old w.1 ∧ fail w)] at first
  have coeff : α*p/8=β/16 := by rw [rate]; ring
  change prob τ (fun w => (old w.1 ∧ Dense δ (X w.1) (Y w.1)) ∧ fail w) ≤
    Fintype.card J * Real.exp (-(α*p/8)^2*D) at bound
  rw [coeff] at bound
  exact first.trans (both.trans ((add_le_add bound rich).trans_eq (add_comm ..)))

end KotzigLargeStarExtensionFinite
