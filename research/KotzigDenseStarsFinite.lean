import research.KotzigCyclicStarForest

/-! # A polynomial finite gate for dense cyclic star forests -/
namespace KotzigDenseStarsFinite
open Finset KotzigCyclicPrescribed KotzigRandomSwitcher

theorem embed (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) {n : ℕ} (hn : 0 < n)
    (large : 256 ≤ η^2*n) {J : Type*} [Fintype J] (center : J ↪ Host n)
    (V : Finset (Host n)) (C : Finset (Fin n)) (deg : J → ℕ)
    (outside : ∀ j, center j ∉ V)
    (size : (1-η^2/512)*(2*n) ≤ (V.card:ℝ))
    (palette : (1-η^2/512)*n ≤ (C.card:ℝ))
    (demand : (∑ j, (deg j:ℝ)) ≤ (1-η)*n) :
    ∃ leaf : (Σ j, Fin (deg j)) ↪ Host n, (∀ a, leaf a ∈ V) ∧
      (∀ a, nd n hn (center a.1) (leaf a) ∈ C) ∧
      Function.Injective (fun a => nd n hn (center a.1) (leaf a)) := by
  classical
  let m := ⌈16/η⌉₊
  have mL : 16/η ≤ (m:ℝ) := Nat.le_ceil _
  have mU : (m:ℝ) ≤ 16/η+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have ml : 8 < (m:ℝ)*η := by have h := (div_le_iff₀ η0).mp mL; linarith
  have mp : (0:ℝ) < m := (by positivity : (0:ℝ) < 16/η).trans_le mL
  have mu : (m:ℝ)*η ≤ 16+η := by
    have h := mul_le_mul_of_nonneg_right mU η0.le
    rw [add_mul,div_mul_cancel₀ _ η0.ne'] at h
    simpa using h
  let γ := η^2/512
  change (1-γ)*(2*n) ≤ (V.card:ℝ) at size
  change (1-γ)*n ≤ (C.card:ℝ) at palette
  have γ0 : 0 < γ := by dsimp [γ]; positivity
  have γeq : γ*(16*((m:ℝ)+2)) ≤ η := by
    have h := mul_le_mul_of_nonneg_right mu η0.le
    dsimp [γ]
    nlinarith only [h,η0,η1,mul_le_mul_of_nonneg_right η1 η0.le]
  have base : 8*((m:ℝ)+2) < η*n := by
    apply (mul_lt_mul_iff_right₀ η0).mp
    nlinarith only [mu,η1,large]
  let B := (univ : Finset (Host n)) \ V
  let E := (univ : Finset (Fin n)) \ C
  have bj : Fintype.card J ≤ B.card := by
    have sub : univ.image center ⊆ B := by
      intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact mem_sdiff.mpr ⟨mem_univ _,outside j⟩
    simpa [card_image_of_injective _ center.injective] using card_le_card sub
  have bv : B.card + V.card = 2*n+1 := by
    have z := card_sdiff_add_card_eq_card (subset_univ V)
    simpa [B,Host] using z
  have ec : E.card + C.card = n := by
    have z := card_sdiff_add_card_eq_card (subset_univ C)
    simpa [E] using z
  have Vcount : (B.card:ℝ) + V.card = 2*n+1 := by exact_mod_cast bv
  have Ccount : (E.card:ℝ) + C.card = n := by exact_mod_cast ec
  have berr : (B.card:ℝ) ≤ 2*γ*n+1 := by linarith
  have eerr : (E.card:ℝ) ≤ γ*n := by linarith
  have jerr : (Fintype.card J:ℝ) ≤ 2*γ*n+1 := (Nat.cast_le.mpr bj).trans berr
  have prod := mul_le_mul_of_nonneg_right γeq (Nat.cast_nonneg n)
  have gn : 0 ≤ γ*n := mul_nonneg γ0.le (Nat.cast_nonneg n)
  let d := ⌊η*n/4⌋₊
  have dU : (d:ℝ) ≤ η*n/4 := Nat.floor_le (by positivity)
  have dL : η*n/4 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  apply KotzigCyclicStarForest.finite hn center V C deg d m
  · change (∑ j, (deg j+m))+d+B.card+E.card ≤ n
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    have term := mul_le_mul_of_nonneg_right jerr mp.le
    exact_mod_cast (show (∑ j, (deg j:ℝ))+(Fintype.card J:ℝ)*m+d+B.card+E.card ≤ n by nlinarith)
  · have high : η*n/8 < d := by linarith
    have step := mul_lt_mul_of_pos_left high mp
    have a := mul_lt_mul_of_pos_right ml (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    exact_mod_cast (show (n:ℝ) < m*d by nlinarith)

end KotzigDenseStarsFinite
