import research.KotzigStarThinning

/-! # The randomized cyclic star-forest lemma with integral degrees -/
namespace KotzigRandomStars
open Filter Finset KotzigCyclicPrescribed KotzigReservoir KotzigFinishingLaw KotzigStarThinning

/-- MPS 3.24 on a cyclic host. The minimum requested degree D controls the
finite failure bound. Restricting each output field to its indicated input
set gives exactly the unused product-random subsets in the paper. -/
theorem lemma_3_24 (p α : ℝ) (p0 : 0 < p) (p1 : p < 1) (α0 : 0 < α) (α1 : α ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {J : Type*} [Fintype J] (center : J ↪ Host n)
      (V : Finset (Host n)) (C : Finset (Fin n)) (deg : J → ℕ) (D : ℕ), (∀ j, center j ∉ V) →
      (1-γ)*(2*n) ≤ (V.card:ℝ) → (1-γ)*n ≤ (C.card:ℝ) → (∑ j, (deg j:ℝ)) ≤ (1-p)*n → (∀ j, D ≤ deg j) →
      ∃ (U : (Fin n ⊕ Host n → Bool) → Host n → Bool) (B : (Fin n ⊕ Host n → Bool) → Fin n → Bool),
        HasLaw (bitMass ((1-α)*p)) U (fun _ => (1-α)*p) ∧ HasLaw (bitMass ((1-α)*p)) B (fun _ => (1-α)*p) ∧
        prob (bitMass ((1-α)*p)) (fun w => ¬Fits hn center deg (V \ bitSet (U w)) (C \ bitSet (B w))) ≤
          Fintype.card J * Real.exp (-(α*p/8)^2*D) := by
  classical
  let b := α*p
  let s := 1-p+b/2
  let η := b/8
  have b0 : 0 < b := mul_pos α0 p0
  have bp : b ≤ p := by simpa [b] using mul_le_mul_of_nonneg_right α1 p0.le
  have s0 : 0 < s := by dsimp [s]; linarith
  have s1 : s ≤ 1 := by dsimp [s]; linarith
  have η0 : 0 < η := by dsimp [η]; positivity
  obtain ⟨γ₀,g0,embed⟩ := KotzigDenseStars.lemma_3_23 η η0
  let γ := min γ₀ (η/4)
  obtain ⟨N,large⟩ := exists_nat_gt (2/η)
  refine ⟨γ,lt_min g0 (by positivity),?_⟩
  filter_upwards [embed,eventually_ge_atTop N] with n emb ge
  intro hn J _ center V C deg D outside size pal total minDeg
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have jr : Fintype.card J + V.card ≤ 2*n+1 := by
    have sub : univ.image center ⊆ univ \ V := by
      intro v h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact mem_sdiff.mpr ⟨mem_univ _,outside j⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ center.injective,card_univ] at le
    have sum := card_sdiff_add_card_eq_card (subset_univ V)
    simpa [Host] using (Nat.add_le_add_right le V.card).trans_eq sum
  have js : (Fintype.card J:ℝ) ≤ η*n := by
    have eq : (Fintype.card J:ℝ) + V.card ≤ 2*n+1 := by exact_mod_cast jr
    have left := mul_le_mul_of_nonneg_right (min_le_right γ₀ (η/4)) nn
    have big := (div_lt_iff₀ η0).mp (large.trans_le (Nat.cast_le.mpr ge))
    dsimp [γ] at size; nlinarith
  let k (j : J) := ⌈(deg j:ℝ)/s⌉₊
  have ceilL (j) : (deg j:ℝ)/s ≤ k j := Nat.le_ceil _
  have ceilU (j) : (k j:ℝ) ≤ (deg j:ℝ)/s+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have alloc : (∑ j, (k j:ℝ)) ≤ (1-η)*n := by
    have bound := sum_le_sum (s:=univ) (fun j _ => ceilU j)
    rw [sum_add_distrib] at bound
    simp only [div_eq_mul_inv,← sum_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at bound
    have step := mul_le_mul_of_nonneg_right total (inv_nonneg.mpr s0.le)
    have spare : (1-p)/s ≤ 1-2*η := by
      apply (div_le_iff₀ s0).mpr
      have cost := mul_le_mul_of_nonneg_left s1 η0.le
      dsimp [s,η] at *; nlinarith
    have ratio := mul_le_mul_of_nonneg_right spare nn
    rw [div_eq_mul_inv] at ratio
    linarith only [bound,step,js,ratio]
  have loss := mul_le_mul_of_nonneg_right (min_le_left γ₀ (η/4)) nn
  have big : Fits hn center k V C := emb hn center V C k outside (by dsimp [γ] at size; linarith)
    (by dsimp [γ] at pal; linarith) alloc
  have r0 : 0 ≤ (1-α)*p := mul_nonneg (by linarith) p0.le
  have r1 : (1-α)*p ≤ 1 := by nlinarith
  apply thin hn center k deg V C big ((1-α)*p) (α*p/8) r0 r1 η0.le (by change η ≤ 1; dsimp [η]; linarith) D
  · intro j
    have c := (div_le_iff₀ s0).mp (ceilL j)
    have mul := mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg (k j) : (0:ℝ) ≤ k j)
    exact (minDeg j).trans (by exact_mod_cast (show (deg j:ℝ) ≤ k j by linarith))
  · intro j
    have c := (div_le_iff₀ s0).mp (ceilL j)
    have extra := mul_nonneg b0.le (Nat.cast_nonneg (k j) : (0:ℝ) ≤ k j)
    dsimp [s,b] at *; nlinarith

end KotzigRandomStars

