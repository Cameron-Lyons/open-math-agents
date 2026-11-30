import research.KotzigStarThinning
import research.KotzigDenseStarsFinite

/-! # A finite randomized star-forest estimate -/
namespace KotzigRandomStarsFinite
open Finset KotzigCyclicPrescribed KotzigReservoir KotzigFinishingLaw KotzigStarThinning

theorem build (p α : ℝ) (p0 : 0 < p) (p1 : p < 1) (α0 : 0 < α) (α1 : α ≤ 1)
    {n : ℕ} (hn : 0 < n) (large : 256 ≤ (α*p/8)^2*n)
    {J : Type*} [Fintype J] (center : J ↪ Host n)
    (V : Finset (Host n)) (C : Finset (Fin n)) (deg : J → ℕ) (D : ℕ)
    (outside : ∀ j, center j ∉ V)
    (size : (1-(α*p/8)^2/512)*(2*n) ≤ (V.card:ℝ))
    (pal : (1-(α*p/8)^2/512)*n ≤ (C.card:ℝ))
    (total : (∑ j, (deg j:ℝ)) ≤ (1-p)*n) (minDeg : ∀ j, D ≤ deg j) :
    ∃ (U : (Fin n ⊕ Host n → Bool) → Host n → Bool)
      (B : (Fin n ⊕ Host n → Bool) → Fin n → Bool),
      HasLaw (bitMass ((1-α)*p)) U (fun _ => (1-α)*p) ∧
      HasLaw (bitMass ((1-α)*p)) B (fun _ => (1-α)*p) ∧
      prob (bitMass ((1-α)*p)) (fun w => ¬Fits hn center deg (V \ bitSet (U w)) (C \ bitSet (B w))) ≤
        Fintype.card J * Real.exp (-(α*p/8)^2*D) := by
  classical
  let b := α*p
  let s := 1-p+b/2
  let η := b/8
  change 256 ≤ η^2*n at large
  have b0 : 0 < b := mul_pos α0 p0
  have bp : b ≤ p := by simpa [b] using mul_le_mul_of_nonneg_right α1 p0.le
  have s0 : 0 < s := by dsimp [s]; linarith
  have s1 : s ≤ 1 := by dsimp [s]; linarith
  have η0 : 0 < η := by dsimp [η]; positivity
  have η1 : η ≤ 1 := by dsimp [η]; linarith
  let γ := η^2/512
  have γsmall : γ ≤ η/4 := by
    have h : η^2 ≤ η := by simpa using pow_le_pow_of_le_one η0.le η1 (show 1 ≤ 2 by norm_num)
    dsimp [γ]; linarith
  have host : 2 < η*n := by
    have h := mul_le_mul_of_nonneg_right
      (show η^2 ≤ η by simpa using pow_le_pow_of_le_one η0.le η1 (show 1 ≤ 2 by norm_num))
      (Nat.cast_nonneg n)
    linarith
  change (1-γ)*(2*n) ≤ (V.card:ℝ) at size
  change (1-γ)*n ≤ (C.card:ℝ) at pal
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
    have left := mul_le_mul_of_nonneg_right γsmall nn
    nlinarith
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
  have big : Fits hn center k V C := KotzigDenseStarsFinite.embed η η0 η1 hn large center V C k outside size pal alloc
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

end KotzigRandomStarsFinite
