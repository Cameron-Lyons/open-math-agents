import research.KotzigCyclicStarForest

/-! # The dense-set cyclic star-forest lemma -/
namespace KotzigDenseStars
open Filter Finset KotzigCyclicPrescribed KotzigRandomSwitcher

/-- MPS 3.23. Every permitted vertex set, palette, system of centres and
degree list works for the same thresholds. All leaves and all edge colours
are distinct. Centres lie outside the permitted set of leaves. -/
theorem lemma_3_23 (η : ℝ) (η0 : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {J : Type*} [Fintype J] (center : J ↪ Host n)
      (V : Finset (Host n)) (C : Finset (Fin n)) (deg : J → ℕ), (∀ j, center j ∉ V) →
      (1-γ)*(2*n) ≤ (V.card:ℝ) → (1-γ)*n ≤ (C.card:ℝ) → (∑ j, (deg j:ℝ)) ≤ (1-η)*n →
      ∃ leaf : (Σ j, Fin (deg j)) ↪ Host n, (∀ a, leaf a ∈ V) ∧
        (∀ a, nd n hn (center a.1) (leaf a) ∈ C) ∧ Function.Injective (fun a => nd n hn (center a.1) (leaf a)) := by
  classical
  obtain ⟨m,ml⟩ := exists_nat_gt (8/η)
  have mp : (0:ℝ) < m := (by positivity : (0:ℝ) < 8/η).trans ml
  let γ := η/(16*((m:ℝ)+2))
  have γ0 : 0 < γ := by dsimp [γ]; positivity
  have γeq : γ*(16*((m:ℝ)+2))=η := by dsimp [γ]; field_simp
  obtain ⟨N,large⟩ := exists_nat_gt ((8*((m:ℝ)+2))/η)
  refine ⟨γ,γ0,?_⟩
  filter_upwards [eventually_ge_atTop N] with n big
  intro hn J _ center V C deg outside size palette demand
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
  have base := (div_lt_iff₀ η0).mp (large.trans_le (Nat.cast_le.mpr big))
  have prod := congrArg (fun x : ℝ => x*n) γeq
  change γ*(16*((m:ℝ)+2))*n=η*n at prod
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
    have a := mul_lt_mul_of_pos_right ((div_lt_iff₀ η0).mp ml) (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    exact_mod_cast (show (n:ℝ) < m*d by nlinarith)

end KotzigDenseStars

