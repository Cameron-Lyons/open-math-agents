import OMAReductions.R_mo_374016_R1
import Mathlib

/-!
# Proof of `mo-374016.R1.H2`

Rainbow-coloring transfer from `k`-uniform sunflower-free set families `F` to word families
`W ⊆ (Fin k → Fin m)`.

Given a `k`-uniform family `F` (`k > 0`) containing no `r`-petal sunflower, let `m` strictly
exceed all elements occurring in `F`. Each `A ∈ F` is rainbow under exactly `k! · k^(m - k)`
of the `k^m` colorings `χ : Fin m → Fin k`. By averaging, some coloring `χ` makes a subfamily
`F' ⊆ F` rainbow with `|F| · k! ≤ k^k · |F'|`, and since `k^k ≤ 3^k · k!` (`exp 1 < 3`),
`|F| ≤ 3^k · |F'|`. Encoding each `A ∈ F'` as the word `w_A : Fin k → Fin m` listing the unique
element of `A` of each color gives `W` with `|W| = |F'|` and no nontrivial `r`-tuple of words
whose coordinates are each constant or injective (any such tuple would yield an `r`-petal
sunflower in `F`).
-/

namespace OMA.P_mo_374016_R1_H2

open OMA.R_mo_374016_R1

/-- Elementary inequality `k ^ k ≤ 3 ^ k * k!` for all `k : ℕ`. -/
private lemma pow_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have hreal : ((k ^ k : ℕ) : ℝ) ≤ ((3 ^ k * k.factorial : ℕ) : ℝ) := by
    push_cast
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
      Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have h2 : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp (k : ℝ) = Real.exp ((k : ℝ) * 1) := by rw [mul_one]
        _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
        _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 k
    have h3 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ 3 ^ k := h1.trans h2
    exact (div_le_iff₀ hfac_pos).mp h3
  exact_mod_cast hreal

/-- The number of colorings `χ : Fin m → Fin k` that are injective on a subset `S ⊆ Fin m`
of cardinality `k` equals `k! * k ^ (m - k)`. -/
private lemma card_rainbow_colorings {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) :
    (Finset.univ.filter (fun χ : Fin m → Fin k => Set.InjOn χ (S : Set (Fin m)))).card =
      k.factorial * k ^ (m - k) := by
  classical
  let e : (Fin m → Fin k) ≃ ((S → Fin k) × ({x : Fin m // x ∉ S} → Fin k)) :=
    Equiv.piEquivPiSubtypeProd (fun x : Fin m => x ∈ S) (fun _ => Fin k)
  have hmem : ∀ χ : Fin m → Fin k,
      Set.InjOn χ (S : Set (Fin m)) ↔ Function.Injective (e χ).1 := by
    intro χ
    constructor
    · intro hinj a b hab
      exact Subtype.ext (hinj a.property b.property hab)
    · intro hinj a ha b hb hab
      exact congrArg Subtype.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  let T : Finset ((S → Fin k) × ({x : Fin m // x ∉ S} → Fin k)) :=
    (Finset.univ.filter (fun f : S → Fin k => Function.Injective f)) ×ˢ Finset.univ
  have hbij : (Finset.univ.filter (fun χ : Fin m → Fin k => Set.InjOn χ (S : Set (Fin m)))).card =
      T.card := by
    refine Finset.card_bij (fun χ _ => e χ) ?_ ?_ ?_
    · intro χ hχ
      rw [Finset.mem_filter] at hχ
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (hmem χ).mp hχ.2⟩, Finset.mem_univ _⟩
    · intro χ1 _ χ2 _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hmem (e.symm p)).mpr ?_⟩
      rw [e.apply_symm_apply]
      rw [Finset.mem_product, Finset.mem_filter] at hp
      exact hp.1.2
  rw [hbij, Finset.card_product]
  have hcard1 : (Finset.univ.filter (fun f : S → Fin k => Function.Injective f)).card = k.factorial := by
    have hcard_emb : Fintype.card (S ↪ Fin k) = k.factorial := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, hS, Fintype.card_fin,
        Nat.descFactorial_self]
    rw [← hcard_emb]
    refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 _ f2 _ h; exact congrArg DFunLike.coe h
    · intro g _
      exact ⟨g.toFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.inj'⟩, rfl⟩
  have hcard2 : (Finset.univ : Finset ({x : Fin m // x ∉ S} → Fin k)).card = k ^ (m - k) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hcomp : Fintype.card {x : Fin m // x ∉ S} = (Sᶜ : Finset (Fin m)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hS]
  rw [hcard1, hcard2]

theorem proof_H2 : OMA.R_mo_374016_R1.H2 := by
  intro r k hk F hUnif hNoSF
  classical
  -- Handle empty family directly
  by_cases hFempty : F = ∅
  · subst hFempty
    refine ⟨0, ∅, by simp, fun w hw => ?_⟩
    by_cases hr0 : r = 0
    · subst hr0; intro _ a; exact Fin.elim0 a
    · exact absurd (hw ⟨0, Nat.pos_of_ne_zero hr0⟩) (Finset.notMem_empty _)
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
  -- Choose m strictly larger than all elements of sets in F
  let U : Finset ℕ := F.biUnion id
  let m : ℕ := U.sup id + 1
  have hlt_m : ∀ A ∈ F, ∀ x ∈ A, x < m := by
    intro A hA x hx
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    have hle : x ≤ U.sup id := Finset.le_sup (f := id) hxU
    dsimp [m]; omega
  -- Embed each A ∈ F into Finset (Fin m)
  let emb : Finset ℕ → Finset (Fin m) := fun A => Finset.univ.filter (fun x : Fin m => x.val ∈ A)
  have hemb_card : ∀ A ∈ F, (emb A).card = k := by
    intro A hA
    have hbij : (emb A).card = A.card := by
      refine Finset.card_bij (fun (x : Fin m) _ => x.val) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact Fin.ext h
      · intro a ha
        exact ⟨⟨a, hlt_m A hA a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    rw [hbij, hUnif A hA]
  have hkm : k ≤ m := by
    obtain ⟨A, hA⟩ := hFne
    have h1 := Finset.card_le_univ (emb A)
    rw [hemb_card A hA, Fintype.card_fin] at h1
    exact h1
  -- Double counting over all colorings χ : Fin m → Fin k
  let rainbow (χ : Fin m → Fin k) : Finset (Finset ℕ) :=
    F.filter (fun A => Set.InjOn χ (emb A : Set (Fin m)))
  have hsum : ∑ χ : Fin m → Fin k, (rainbow χ).card = F.card * (k.factorial * k ^ (m - k)) := by
    have h1 : ∑ χ : Fin m → Fin k, (rainbow χ).card =
        ∑ χ : Fin m → Fin k, ∑ A ∈ F, if Set.InjOn χ (emb A : Set (Fin m)) then 1 else 0 := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      dsimp [rainbow]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ A ∈ F, ∑ χ : Fin m → Fin k, (if Set.InjOn χ (emb A : Set (Fin m)) then 1 else 0) =
        ∑ A ∈ F, k.factorial * k ^ (m - k) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [← Finset.card_filter]
      exact card_rainbow_colorings (emb A) (hemb_card A hA)
    rw [h2, Finset.sum_const, smul_eq_mul]
  -- Pick a coloring χ maximizing (rainbow χ).card
  have huniv_ne : (Finset.univ : Finset (Fin m → Fin k)).Nonempty :=
    ⟨fun _ => ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨χ, -, hχ_max⟩ := Finset.exists_max_image Finset.univ (fun χ => (rainbow χ).card) huniv_ne
  have havg : F.card * (k.factorial * k ^ (m - k)) ≤ k ^ m * (rainbow χ).card := by
    calc F.card * (k.factorial * k ^ (m - k))
        = ∑ χ' : Fin m → Fin k, (rainbow χ').card := hsum.symm
      _ ≤ ∑ _χ' : Fin m → Fin k, (rainbow χ).card :=
          Finset.sum_le_sum fun χ' _ => hχ_max χ' (Finset.mem_univ _)
      _ = k ^ m * (rainbow χ).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
  have hF_le_rain : F.card ≤ 3 ^ k * (rainbow χ).card := by
    have hkm_pow : k ^ m = k ^ k * k ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [hkm_pow] at havg
    have hpos1 : 0 < k ^ (m - k) := pow_pos hk _
    have hstep : F.card * k.factorial ≤ k ^ k * (rainbow χ).card := by
      have h1 : (F.card * k.factorial) * k ^ (m - k) ≤ (k ^ k * (rainbow χ).card) * k ^ (m - k) := by
        linarith
      exact Nat.le_of_mul_le_mul_right h1 hpos1
    have hstep2 : F.card * k.factorial ≤ (3 ^ k * (rainbow χ).card) * k.factorial := by
      calc F.card * k.factorial
          ≤ k ^ k * (rainbow χ).card := hstep
        _ ≤ (3 ^ k * k.factorial) * (rainbow χ).card :=
            Nat.mul_le_mul_right _ (pow_le_three_pow_mul_factorial k)
        _ = (3 ^ k * (rainbow χ).card) * k.factorial := by ring
    exact Nat.le_of_mul_le_mul_right hstep2 (Nat.factorial_pos k)
  -- For each rainbow set A ∈ rainbow χ, χ restricted to emb A is a bijection onto Fin k
  have hbij_rain : ∀ A ∈ rainbow χ, ∀ j : Fin k, ∃! x : Fin m, x ∈ emb A ∧ χ x = j := by
    intro A hA
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hinj : Set.InjOn χ (emb A : Set (Fin m)) := (Finset.mem_filter.mp hA).2
    have hcard_img : ((emb A).image χ).card = (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_image_of_injOn hinj, hemb_card A hAF, Finset.card_univ, Fintype.card_fin]
    have himg_eq : (emb A).image χ = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard_img)
    intro j
    have hj : j ∈ (emb A).image χ := by rw [himg_eq]; exact Finset.mem_univ j
    obtain ⟨x, hx, hχx⟩ := Finset.mem_image.mp hj
    exact ⟨x, ⟨hx, hχx⟩, fun y ⟨hy, hχy⟩ => hinj hy hx (hχy.trans hχx.symm)⟩
  -- Encode each A ∈ rainbow χ as a word wordOf A : Fin k → Fin m
  let wordOf : Finset ℕ → (Fin k → Fin m) := fun A j =>
    if hA : A ∈ rainbow χ then Classical.choose (hbij_rain A hA j) else ⟨0, Nat.succ_pos _⟩
  have hword_spec : ∀ A (hA : A ∈ rainbow χ) (j : Fin k),
      wordOf A j ∈ emb A ∧ χ (wordOf A j) = j := by
    intro A hA j
    simp only [wordOf, dif_pos hA]
    exact (Classical.choose_spec (hbij_rain A hA j)).1
  have hword_unique : ∀ A (hA : A ∈ rainbow χ) (x : Fin m),
      x ∈ emb A → wordOf A (χ x) = x := by
    intro A hA x hx
    simp only [wordOf, dif_pos hA]
    exact ((Classical.choose_spec (hbij_rain A hA (χ x))).2 x ⟨hx, rfl⟩).symm
  have hword_mem_A : ∀ A ∈ rainbow χ, ∀ x : ℕ,
      x ∈ A ↔ ∃ j : Fin k, (wordOf A j).val = x := by
    intro A hA x
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    constructor
    · intro hx
      have hxemb : (⟨x, hlt_m A hAF x hx⟩ : Fin m) ∈ emb A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact ⟨χ ⟨x, hlt_m A hAF x hx⟩, congrArg Fin.val (hword_unique A hA _ hxemb)⟩
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp (hword_spec A hA j).1).2
  have hword_inj : Set.InjOn wordOf (rainbow χ : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    ext x
    rw [hword_mem_A A hA x, hword_mem_A B hB x, hAB]
  let W : Finset (Fin k → Fin m) := (rainbow χ).image wordOf
  have hW_card : W.card = (rainbow χ).card := Finset.card_image_of_injOn hword_inj
  refine ⟨m, W, by rw [hW_card]; exact hF_le_rain, ?_⟩
  -- Show W has no nontrivial word-sunflower
  intro w hwW hcoord
  by_contra hnot
  push Not at hnot
  obtain ⟨a0, b0, hne0⟩ := hnot
  have hr_pos : 0 < r := Fin.pos a0
  have hex_j : ∃ j0 : Fin k, w a0 j0 ≠ w b0 j0 := by
    by_contra hall
    push Not at hall
    exact hne0 (funext hall)
  obtain ⟨j0, hj0⟩ := hex_j
  have hj0_inj : Function.Injective (fun i : Fin r => w i j0) :=
    (hcoord j0).resolve_left fun hconst => hj0 (hconst a0 b0)
  have hw_inj : Function.Injective w := by
    intro i1 i2 h12
    exact hj0_inj (congrFun h12 j0)
  -- Recover the underlying rainbow sets A i ∈ rainbow χ with wordOf (A i) = w i
  have hexA : ∀ i : Fin r, ∃ A ∈ rainbow χ, wordOf A = w i := fun i =>
    Finset.mem_image.mp (hwW i)
  let A : Fin r → Finset ℕ := fun i => Classical.choose (hexA i)
  have hA_rain : ∀ i : Fin r, A i ∈ rainbow χ := fun i => (Classical.choose_spec (hexA i)).1
  have hA_word : ∀ i : Fin r, wordOf (A i) = w i := fun i => (Classical.choose_spec (hexA i)).2
  have hA_inj : Function.Injective A := by
    intro i1 i2 h12
    exact hw_inj ((hA_word i1).symm.trans ((congrArg wordOf h12).trans (hA_word i2)))
  let G : Finset (Finset ℕ) := Finset.univ.image A
  have hGF : G ⊆ F := by
    intro S hS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    exact (Finset.mem_filter.mp (hA_rain i)).1
  have hGcard : G.card = r := by
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin]
  let constJ : Finset (Fin k) := Finset.univ.filter (fun j => ∀ a b : Fin r, w a j = w b j)
  let i0 : Fin r := ⟨0, hr_pos⟩
  let K : Finset ℕ := constJ.image (fun j => (w i0 j).val)
  apply hNoSF
  refine ⟨G, hGF, hGcard, K, ?_⟩
  intro S1 hS1 S2 hS2 hS12
  obtain ⟨i1, -, rfl⟩ := Finset.mem_image.mp hS1
  obtain ⟨i2, -, rfl⟩ := Finset.mem_image.mp hS2
  have hi12 : i1 ≠ i2 := fun h => hS12 (congrArg A h)
  ext x
  simp only [Finset.mem_inter, K, Finset.mem_image, constJ, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨j1, hj1⟩ := (hword_mem_A (A i1) (hA_rain i1) x).mp hx1
    obtain ⟨j2, hj2⟩ := (hword_mem_A (A i2) (hA_rain i2) x).mp hx2
    have hval_eq : wordOf (A i1) j1 = wordOf (A i2) j2 := Fin.ext (hj1.trans hj2.symm)
    have hj_eq : j1 = j2 := by
      have hc1 := (hword_spec (A i1) (hA_rain i1) j1).2
      have hc2 := (hword_spec (A i2) (hA_rain i2) j2).2
      rw [← hc1, hval_eq, hc2]
    subst hj_eq
    have hw_eq : w i1 j1 = w i2 j1 := by
      rw [← hA_word i1, ← hA_word i2, hval_eq]
    have hconst : ∀ a b : Fin r, w a j1 = w b j1 :=
      (hcoord j1).resolve_right fun hinj => hi12 (hinj hw_eq)
    refine ⟨j1, hconst, ?_⟩
    rw [hconst i0 i1, ← hA_word i1]
    exact hj1
  · rintro ⟨j, hconst, rfl⟩
    constructor
    · rw [hword_mem_A (A i1) (hA_rain i1)]
      exact ⟨j, by rw [hA_word i1, hconst i1 i0]⟩
    · rw [hword_mem_A (A i2) (hA_rain i2)]
      exact ⟨j, by rw [hA_word i2, hconst i2 i0]⟩

end OMA.P_mo_374016_R1_H2

theorem OMA.solution : OMA.R_mo_374016_R1.H2 :=
  OMA.P_mo_374016_R1_H2.proof_H2
