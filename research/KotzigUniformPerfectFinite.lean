import research.KotzigPerfectMatchingFinite

/-! # A finite perfect-matching estimate uniform in the main density
The reserve density and regularity scale may vary with host size. -/
namespace KotzigUniformPerfectFinite
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigPerfectMatching KotzigExactRequest KotzigRandomSwitcher KotzigNibblePolynomialMargin

theorem perfect (γ η : ℝ) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1/8)
    (ηγ : η ≤ tolerance ((γ^2/16)^2/5) ((γ^2/16)/20)/20)
    (ηδ : η ≤ (γ^2/16)/10)
    {n : ℕ} (hn : 0 < n) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance ((γ^2/16)^2/5) ((γ^2/16)/20))^3*(5*n+2))
    (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n)
    (vl : HasLaw ρ V (fun _ => p/2)) (dl : HasLaw ρ D (fun _ => p))
    (wl : HasLaw ρ W (rates γ γ))
    (dv : ∀ w, Disjoint (bitSet (V w)) (verts (W w)))
    (dc : ∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) :
    prob ρ (fun w => ¬Perfect hn (bitSet (V w) ∪ verts (W w))
      (bitSet (D w) ∪ rainbowPool (W w)) ⌊p*n⌋₊) ≤
      (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))+
        (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8)) := by
  classical
  let δ := γ^2/16
  let τ := tolerance (δ^2/5) (δ/20)
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have δ1 : δ ≤ 1 := by dsimp [δ]; linarith [pow_le_one₀ γ0.le γ1 (n:=2)]
  have grow : 100 ≤ δ*n := by
    have h := mul_le_mul_of_nonneg_right ηδ (Nat.cast_nonneg n)
    change η*(n:ℝ) ≤ δ/10*n at h
    linarith
  have τ0 : 0 < τ := by dsimp [τ,tolerance]; positivity
  by_cases small : p ≤ 2*δ
  · have budget : 3*((p-0+0)*n+1) ≤ γ*γ*n := by
      have h := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)
      dsimp [δ] at grow h
      nlinarith only [grow,h]
    have near : prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊(0:ℝ)*n⌋₊ ⌊(0:ℝ)*n⌋₊) ≤ 0 := by
      simp [prob,zero_middle]
    have bound := KotzigPerfectMatchingFinite.finish_failure p 0 0 γ 0 (by norm_num) p0
      (by norm_num) γ0.le γ1 hn budget ρ nn V D W wl dv dc near
    apply bound.trans
    have positive : 0 ≤ (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576)) := by positivity
    linarith
  · let s := p-δ
    have δs : δ ≤ s := by dsimp [s]; linarith
    have s0 : 0 < s := δ0.trans_le δs
    have s1 : s < 1 := by dsimp [s]; linarith
    have sp : s ≤ p := by dsimp [s]; linarith
    have density : τ ≤ tolerance (s^2/5) (δ/20) := by
      have sq : δ^2 ≤ s^2 := pow_le_pow_left₀ δ0.le δs 2
      dsimp [τ,tolerance]
      gcongr
    have eta : η ≤ tolerance (s^2/5) (δ/20)/20 :=
      ηγ.trans (div_le_div_of_nonneg_right density (by norm_num))
    have gap : η ≤ (1-s)/2 := by
      change η ≤ δ/10 at ηδ
      dsimp [s]
      linarith
    have gate : 72*(6:ℝ)^4 ≤ (tolerance (s^2/5) (δ/20))^3*(5*n+2) := by
      apply large.trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ τ0.le density 3) (by positivity)
    have near := KotzigPerfectMatchingFinite.lower_density s δ η s0 s1 δ0 δ1 η0 η1 eta ηδ gap
      hn room cubic gate p sp ρ nn V D vl dl
    apply KotzigPerfectMatchingFinite.finish_failure p s δ γ _ s0.le sp δ0.le γ0.le γ1 hn _ ρ nn V D W wl dv dc near
    dsimp [s,δ] at grow ⊢
    nlinarith only [grow]

end KotzigUniformPerfectFinite
