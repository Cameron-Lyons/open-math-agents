import OMAStatements.S_mo_253704
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open OMA.S_mo_253704

universe u v w

theorem oma253704_scal {k : Type v} [Field k] {M : Type w} [AddCommGroup M] [Module k M]
    (h : M ≃ₗ[k] k) (x₀ : M) (hx₀ : x₀ ≠ 0) (x : M) : ∃ c : k, x = c • x₀ := by
  have h0 : h x₀ ≠ 0 := fun h1 => hx₀ (h.map_eq_zero_iff.mp h1)
  refine ⟨h x / h x₀, h.injective ?_⟩
  rw [map_smul, smul_eq_mul]
  exact (div_mul_cancel₀ (h x) h0).symm

theorem oma253704_p1 {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] (S : C ⥤ C) (g : ℤ) (hS : Nonempty (S ≅ shiftFunctor C g))
    (P : C) :
    IsPointLike k S P ↔
      (∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0) ∧ Nonempty ((P ⟶ P) ≃ₗ[k] k) := by
  obtain ⟨e⟩ := hS
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨g, ⟨e.app P⟩⟩, h2, h3⟩

theorem oma253704_shiftA {C : Type u} [Category.{v} C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] (P : C) (m i : ℤ) :
    (∀ f : P ⟶ P⟦i⟧, f = 0) ↔ (∀ f : P⟦m⟧ ⟶ (P⟦m⟧)⟦i⟧, f = 0) := by
  constructor
  · intro h f
    obtain ⟨f₀, hf₀⟩ := (shiftFunctor C m).map_surjective (f ≫ (shiftComm P m i).hom)
    have h1 : f ≫ (shiftComm P m i).hom = 0 := by rw [← hf₀, h f₀, CategoryTheory.Functor.map_zero]
    have h2 : f = (f ≫ (shiftComm P m i).hom) ≫ (shiftComm P m i).inv := by simp
    rw [h2, h1, zero_comp]
  · intro h f₀
    have h1 := h ((shiftFunctor C m).map f₀ ≫ (shiftComm P m i).inv)
    have h2 : (shiftFunctor C m).map f₀ = 0 := by
      have h3 : (shiftFunctor C m).map f₀ =
          ((shiftFunctor C m).map f₀ ≫ (shiftComm P m i).inv) ≫ (shiftComm P m i).hom := by simp
      rw [h3, h1, zero_comp]
    exact (shiftFunctor C m).map_injective (h2.trans (CategoryTheory.Functor.map_zero _ _ _).symm)

theorem oma253704_shiftB {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] (P : C) (m : ℤ) :
    Nonempty ((P ⟶ P) ≃ₗ[k] k) ↔ Nonempty ((P⟦m⟧ ⟶ P⟦m⟧) ≃ₗ[k] k) := by
  have E : (P ⟶ P) ≃ₗ[k] (P⟦m⟧ ⟶ P⟦m⟧) :=
    LinearEquiv.ofBijective ((shiftFunctor C m).mapLinearMap k)
      ⟨(shiftFunctor C m).map_injective, (shiftFunctor C m).map_surjective⟩
  exact ⟨fun ⟨h⟩ => ⟨E.symm.trans h⟩, fun ⟨h⟩ => ⟨E.trans h⟩⟩

theorem oma253704_p2 {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] (S : C ⥤ C) (g : ℤ)
    (hS : Nonempty (S ≅ shiftFunctor C g)) (P : C) (m : ℤ) :
    IsPointLike k S P ↔ IsPointLike k S (P⟦m⟧) := by
  rw [oma253704_p1 S g hS P, oma253704_p1 S g hS (P⟦m⟧)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => (oma253704_shiftA P m i).1 (h1 i hi), (oma253704_shiftB P m).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => (oma253704_shiftA P m i).2 (h1 i hi), (oma253704_shiftB P m).2 h2⟩

theorem oma253704_p3 {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C]
    (S : C ⥤ C) (g : ℤ) (t : TStructure C) (hS : Nonempty (S ≅ shiftFunctor C g))
    (L : C) (m : ℤ) (hLle : t.IsLE L 0) (hLge : t.IsGE L 0)
    (hL : Nonempty ((L ⟶ L) ≃ₗ[k] k)) : IsPointLike k S (L⟦m⟧) := by
  rw [← oma253704_p2 S g hS L m, oma253704_p1 S g hS L]
  refine ⟨fun i hi f => ?_, hL⟩
  exact t.zero_of_isLE_of_isGE f 0 (-i) (by omega) hLle (t.isGE_shift L 0 i (-i) (by omega))

theorem oma253704_p4 {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C]
    (S : C ⥤ C) (g : ℤ) (t : TStructure C) (hS : Nonempty (S ≅ shiftFunctor C g))
    (A B : C) (hAle : t.IsLE A 0) (hAge : t.IsGE A 0) (hBle : t.IsLE B 0) (hBge : t.IsGE B 0)
    (hA : Nonempty ((A ⟶ A) ≃ₗ[k] k)) (hB : Nonempty ((B ⟶ B) ≃ₗ[k] k))
    (hAB : ∀ f : A ⟶ B, f = 0) (hAB1 : ∀ f : A ⟶ B⟦(1 : ℤ)⟧, f = 0)
    (e : A ⟶ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) (he : e ≠ 0) :
    ∃ P : C, IsPointLike k S P ∧
      ∀ (L : C) (m : ℤ), t.IsLE L 0 → t.IsGE L 0 → IsEmpty (P ≅ L⟦m⟧) := by
  obtain ⟨hA⟩ := hA
  obtain ⟨hB⟩ := hB
  obtain ⟨P, f, p, hT⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle₂ e
  have hB1le : t.IsLE (B⟦(1 : ℤ)⟧) (-1) := t.isLE_shift B 0 1 (-1) (by omega)
  have hB1ge : t.IsGE (B⟦(1 : ℤ)⟧) (-1) := t.isGE_shift B 0 1 (-1) (by omega)
  have hB2le : t.IsLE ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) (-2) :=
    t.isLE_shift (B⟦(1 : ℤ)⟧) (-1) 1 (-2) (by omega)
  have h1A : 𝟙 A ≠ 0 := by
    intro h0
    apply he
    rw [← Category.id_comp e, h0, zero_comp]
  have h1B : 𝟙 B ≠ 0 := by
    intro h0
    apply he
    have h2 : 𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) = 0 := by
      rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, h0, CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero]
    rw [← Category.comp_id e, h2, comp_zero]
  have L1 : p = 0 → False := by
    intro hp
    obtain ⟨r, hr⟩ : ∃ r : (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ A, 𝟙 A = e ≫ r :=
      CategoryTheory.Pretriangulated.Triangle.yoneda_exact₃ _ hT (𝟙 A) (by
        show p ≫ 𝟙 A = 0
        rw [hp, zero_comp])
    have hr0 : r = 0 := t.zero_of_isLE_of_isGE r (-2) 0 (by omega) hB2le hAge
    apply h1A
    rw [hr, hr0, comp_zero]
  have L2 : f = 0 → False := by
    intro hf
    obtain ⟨s, hs⟩ : ∃ s : (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ A, 𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) = s ≫ e :=
      CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₁ _ hT
        (𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧)) (by
        show 𝟙 _ ≫ (shiftFunctor C (1 : ℤ)).map f = 0
        rw [hf, CategoryTheory.Functor.map_zero, comp_zero])
    have hs0 : s = 0 := t.zero_of_isLE_of_isGE s (-2) 0 (by omega) hB2le hAge
    apply he
    have h2 : 𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) = 0 := by
      rw [hs, hs0, zero_comp]
    rw [← Category.comp_id e, h2, comp_zero]
  refine ⟨P, ?_, ?_⟩
  · rw [oma253704_p1 S g hS P]
    refine ⟨?_, ?_⟩
    · intro i hi u
      obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = -j := ⟨-i, by omega⟩
      have hj : 0 < j := by omega
      have hXle : t.IsLE ((B⟦(1 : ℤ)⟧)⟦j⟧) (-1 - j) :=
        t.isLE_shift (B⟦(1 : ℤ)⟧) (-1) j (-1 - j) (by omega)
      have hAj : t.IsLE (A⟦j⟧) (-j) := t.isLE_shift A 0 j (-j) (by omega)
      have ι : (P⟦-j⟧)⟦j⟧ ≅ P := shiftNegShift P j
      have key : ∀ {X : C} (z : X ⟶ P⟦-j⟧),
          (shiftFunctor C j).map z ≫ ι.hom = 0 → z = 0 := by
        intro X z hz
        have h1 : (shiftFunctor C j).map z = 0 := by
          have h2 : (shiftFunctor C j).map z =
              ((shiftFunctor C j).map z ≫ ι.hom) ≫ ι.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [h2, hz, zero_comp]
        exact (shiftFunctor C j).map_injective (h1.trans (CategoryTheory.Functor.map_zero _ _ _).symm)
      have hfu : f ≫ u = 0 := by
        apply key
        obtain ⟨v, hv⟩ : ∃ v : (B⟦(1 : ℤ)⟧)⟦j⟧ ⟶ B⟦(1 : ℤ)⟧,
            (shiftFunctor C j).map (f ≫ u) ≫ ι.hom = v ≫ f :=
          CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂ _ hT
            ((shiftFunctor C j).map (f ≫ u) ≫ ι.hom)
            (t.zero_of_isLE_of_isGE _ (-1 - j) 0 (by omega) hXle hAge)
        have hv0 : v = 0 := t.zero_of_isLE_of_isGE v (-1 - j) (-1) (by omega) hXle hB1ge
        rw [hv, hv0, zero_comp]
      obtain ⟨w, hw⟩ : ∃ w : A ⟶ P⟦-j⟧, u = p ≫ w :=
        CategoryTheory.Pretriangulated.Triangle.yoneda_exact₂ _ hT u hfu
      have hw0 : w = 0 := by
        apply key
        obtain ⟨y, hy⟩ : ∃ y : A⟦j⟧ ⟶ B⟦(1 : ℤ)⟧,
            (shiftFunctor C j).map w ≫ ι.hom = y ≫ f :=
          CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂ _ hT
            ((shiftFunctor C j).map w ≫ ι.hom)
            (t.zero_of_isLE_of_isGE _ (-j) 0 (by omega) hAj hAge)
        have hy0 : y = 0 := by
          by_cases hj1 : 1 < j
          · exact t.zero_of_isLE_of_isGE y (-j) (-1) (by omega) hAj hB1ge
          · obtain rfl : j = 1 := by omega
            obtain ⟨y₀, hy₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective y
            rw [← hy₀, hAB y₀, CategoryTheory.Functor.map_zero]
        rw [hy, hy0, zero_comp]
      rw [hw, hw0, comp_zero]
    · have h1P : 𝟙 P ≠ 0 := by
        intro h0
        apply L1
        rw [← Category.id_comp p, h0, zero_comp]
      have hscal : ∀ u : P ⟶ P, ∃ c : k, u = c • 𝟙 P := by
        intro u
        obtain ⟨v, hv⟩ : ∃ v : B⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧, f ≫ u = v ≫ f :=
          CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂ _ hT (f ≫ u)
            (t.zero_of_isLE_of_isGE _ (-1) 0 (by omega) hB1le hAge)
        obtain ⟨v₀, hv₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective v
        obtain ⟨c, hc⟩ := oma253704_scal hB (𝟙 B) h1B v₀
        have hv2 : v = c • 𝟙 (B⟦(1 : ℤ)⟧) := by
          rw [← hv₀, hc, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
        have h4 : f ≫ (u - c • 𝟙 P) = 0 := by
          rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, hv, hv2,
            Linear.smul_comp, Category.id_comp, sub_self]
        obtain ⟨w, hw⟩ : ∃ w : A ⟶ P, u - c • 𝟙 P = p ≫ w :=
          CategoryTheory.Pretriangulated.Triangle.yoneda_exact₂ _ hT (u - c • 𝟙 P) h4
        obtain ⟨a, ha⟩ := oma253704_scal hA (𝟙 A) h1A (w ≫ p)
        have ha0 : a = 0 := by
          have h6 : p ≫ e = 0 := CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₂₃ _ hT
          have h5 : (w ≫ p) ≫ e = 0 := by
            rw [Category.assoc, h6, comp_zero]
          rw [ha, Linear.smul_comp, Category.id_comp] at h5
          rcases smul_eq_zero.mp h5 with h7 | h7
          · exact h7
          · exact absurd h7 he
        have hwp : w ≫ p = 0 := by rw [ha, ha0, zero_smul]
        obtain ⟨w2, hw2⟩ : ∃ w2 : A ⟶ B⟦(1 : ℤ)⟧, w = w2 ≫ f :=
          CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂ _ hT w hwp
        have hw0 : w = 0 := by rw [hw2, hAB1 w2, zero_comp]
        refine ⟨c, ?_⟩
        have h8 : u - c • 𝟙 P = 0 := by rw [hw, hw0, comp_zero]
        exact sub_eq_zero.mp h8
      refine ⟨(LinearEquiv.ofBijective
        ({ toFun := fun c => c • 𝟙 P
           map_add' := fun a b => add_smul a b _
           map_smul' := fun a b => mul_smul a b _ } : k →ₗ[k] (P ⟶ P)) ⟨?_, ?_⟩).symm⟩
      · intro a b hab
        have hab2 : a • 𝟙 P = b • 𝟙 P := hab
        have h9 : (a - b) • 𝟙 P = 0 := by rw [sub_smul, hab2, sub_self]
        rcases smul_eq_zero.mp h9 with h10 | h10
        · exact sub_eq_zero.mp h10
        · exact absurd h10 h1P
      · intro u
        obtain ⟨c, hc⟩ := hscal u
        exact ⟨c, hc.symm⟩
  · intro L m hLle hLge
    refine ⟨fun ι => ?_⟩
    have h1 : t.IsLE (L⟦m⟧) (-m) := t.isLE_shift L 0 m (-m) (by omega)
    have h2 : t.IsGE (L⟦m⟧) (-m) := t.isGE_shift L 0 m (-m) (by omega)
    have h3 : t.IsLE P (-m) := t.isLE_of_iso ι.symm (-m)
    have h4 : t.IsGE P (-m) := t.isGE_of_iso ι.symm (-m)
    by_cases hm : 1 ≤ m
    · exact L1 (t.zero_of_isLE_of_isGE p (-m) 0 (by omega) h3 hAge)
    · exact L2 (t.zero_of_isLE_of_isGE f (-1) (-m) (by omega) hB1le h4)

theorem OMA.solution : type_of% @OMA.S_mo_253704.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ C _ _ _ _ S g hS P
    exact oma253704_p1 S g hS P
  · intro k _ C _ _ _ _ _ _ S g hS P m
    exact oma253704_p2 S g hS P m
  · intro k _ C _ _ _ _ _ _ _ _ S g t hS L m hLle hLge hL
    exact oma253704_p3 S g t hS L m hLle hLge hL
  · intro k _ C _ _ _ _ _ _ _ _ S g t hS A B hAle hAge hBle hBge hA hB hAB hAB1 e he
    exact oma253704_p4 S g t hS A B hAle hAge hBle hBge hA hB hAB hAB1 e he
