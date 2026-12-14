import OMAStatements.S_mo_214931
import Mathlib

namespace OMA.S_mo_214931

theorem hrel {G H : Type} [Group G] [Group H] (α β : H →* G) (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  have key : ((QuotientGroup.mk (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
        Monoid.Coprod.inl (α h) *
        (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
        (Monoid.Coprod.inl (β h))⁻¹) : HNNExt α β)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨h, rfl⟩)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at key
  exact mul_inv_eq_one.1 key

theorem huniv {G H : Type} [Group G] [Group H] (α β : H →* G) (K : Type) [Group K]
    (f : G →* K) (t : K) (hft : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    ∃ Φ : HNNExt α β →* K, Φ.comp (hnnInl α β) = f ∧ Φ (hnnStable α β) = t := by
  have hker : hnnRel α β ≤ (Monoid.Coprod.lift f (zpowersHom K t)).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨h, rfl⟩
    show (Monoid.Coprod.lift f (zpowersHom K t))
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) * Monoid.Coprod.inl (α h) *
        (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ * (Monoid.Coprod.inl (β h))⁻¹) = 1
    have e : (Monoid.Coprod.lift f (zpowersHom K t))
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) * Monoid.Coprod.inl (α h) *
        (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ * (Monoid.Coprod.inl (β h))⁻¹)
        = t * f (α h) * t⁻¹ * (f (β h))⁻¹ := by
      simp
    rw [e, hft h, mul_inv_cancel]
  refine ⟨QuotientGroup.lift (hnnRel α β) (Monoid.Coprod.lift f (zpowersHom K t)) hker, ?_, ?_⟩
  · ext g
    show (Monoid.Coprod.lift f (zpowersHom K t)) (Monoid.Coprod.inl g) = f g
    simp
  · show (Monoid.Coprod.lift f (zpowersHom K t))
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) = t
    simp

theorem hext {G H : Type} [Group G] [Group H] (α β : H →* G) (K : Type) [Group K]
    (Φ Φ' : HNNExt α β →* K) (h1 : Φ.comp (hnnInl α β) = Φ'.comp (hnnInl α β))
    (h2 : Φ (hnnStable α β) = Φ' (hnnStable α β)) : Φ = Φ' := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · ext g
    exact DFunLike.congr_fun h1 g
  · apply MonoidHom.ext_mint
    exact h2

theorem part1 (G H : Type) [Group G] [Group H] (α β : H →* G) :
    (∀ h : H, hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h)) ∧
      (∀ (K : Type) [Group K] (f : G →* K) (t : K),
        (∀ h : H, t * f (α h) * t⁻¹ = f (β h)) →
        ∃! Φ : HNNExt α β →* K,
          Φ.comp (hnnInl α β) = f ∧ Φ (hnnStable α β) = t) := by
  refine ⟨hrel α β, ?_⟩
  intro K _ f t hft
  obtain ⟨Φ, h1, h2⟩ := huniv α β K f t hft
  refine ⟨Φ, ⟨h1, h2⟩, ?_⟩
  rintro Φ' ⟨h1', h2'⟩
  exact hext α β K Φ' Φ (h1'.trans h1.symm) (h2'.trans h2.symm)

def conv {G : Type} (x : Bool × G) : ℤˣ × G := (cond x.1 1 (-1), x.2)

theorem conv_true {G : Type} (g : G) : conv (true, g) = (1, g) := rfl

theorem conv_false {G : Type} (g : G) : conv (false, g) = (-1, g) := rfl

theorem chain_of_pinchFree {G H : Type} [Group G] [Group H] (α β : H →* G) :
    ∀ w : List (Bool × G), IsPinchFree α β w →
      (w.map conv).IsChain
        (fun a b => a.2 ∈ HNNExtension.toSubgroup α.range β.range a.1 → a.1 = b.1) := by
  intro w
  induction w with
  | nil => intro _; exact List.IsChain.nil
  | cons x rest ih =>
    intro hw
    cases rest with
    | nil => exact List.isChain_singleton _
    | cons y rest' =>
      obtain ⟨b, g⟩ := x
      obtain ⟨b', g'⟩ := y
      simp only [List.map_cons] at ih ⊢
      rw [List.isChain_cons_cons]
      cases b <;> cases b' <;> simp only [IsPinchFree] at hw <;>
        simp only [conv_true, conv_false, HNNExtension.toSubgroup_one,
          HNNExtension.toSubgroup_neg_one] at ih ⊢ <;>
        first
          | exact ⟨fun hmem => absurd hmem hw.1, ih hw.2⟩
          | exact ⟨fun _ => trivial, ih hw⟩
          | exact ⟨trivial, ih hw⟩
          | exact ⟨fun _ => rfl, ih hw⟩

theorem map_eval {G H : Type} [Group G] [Group H] (α β : H →* G) {A B : Subgroup G}
    {φ : A ≃* B} (Ψ : HNNExt α β →* HNNExtension G A B φ)
    (h1 : ∀ g, Ψ (hnnInl α β g) = HNNExtension.of g)
    (h2 : Ψ (hnnStable α β) = HNNExtension.t) :
    ∀ w : List (Bool × G), Ψ (evalHNNTail α β w) =
      ((w.map conv).map (fun x => (HNNExtension.t : HNNExtension G A B φ) ^ (x.1 : ℤ) *
        HNNExtension.of x.2)).prod := by
  intro w
  induction w with
  | nil => simp [evalHNNTail]
  | cons x rest ih =>
    obtain ⟨b, g⟩ := x
    cases b
    · simp [evalHNNTail, h1, h2, ih, conv_false, mul_assoc]
    · simp [evalHNNTail, h1, h2, ih, conv_true, mul_assoc]

theorem part2 (G H : Type) [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    Function.Injective (hnnInl α β) ∧
      (∀ (g₀ : G) (w : List (Bool × G)),
        w ≠ [] → IsPinchFree α β w →
        hnnInl α β g₀ * evalHNNTail α β w ∉ (hnnInl α β).range) := by
  have hmemα : ∀ h : H, α h ∈ α.range := fun h => MonoidHom.mem_range.2 ⟨h, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : α.range ≃* β.range,
      ∀ h : H, ((φ ⟨α h, hmemα h⟩ : β.range) : G) = β h := by
    refine ⟨(MonoidHom.ofInjective hα).symm.trans (MonoidHom.ofInjective hβ), fun h => ?_⟩
    have e : (⟨α h, hmemα h⟩ : α.range) = MonoidHom.ofInjective hα h := Subtype.ext rfl
    rw [e, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl
  have hrel' : ∀ h : H, (HNNExtension.t : HNNExtension G α.range β.range φ) *
      HNNExtension.of (α h) * HNNExtension.t⁻¹ = HNNExtension.of (β h) := by
    intro h
    have key := HNNExtension.t_mul_of (φ := φ) ⟨α h, hmemα h⟩
    rw [hφ h] at key
    rw [mul_inv_eq_iff_eq_mul]
    exact key
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := huniv α β (HNNExtension G α.range β.range φ)
    HNNExtension.of HNNExtension.t hrel'
  have hΨ1' : ∀ g, Ψ (hnnInl α β g) = HNNExtension.of g := fun g => DFunLike.congr_fun hΨ1 g
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply HNNExtension.of_injective (φ := φ)
    rw [← hΨ1' x, ← hΨ1' y, hxy]
  · intro g₀ w hw hpf hmem0
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hmem0
    have hmem : (HNNExtension.NormalWord.ReducedWord.prod φ
        ⟨g₀, w.map conv, chain_of_pinchFree α β w hpf⟩) ∈
        (HNNExtension.of : G →* HNNExtension G α.range β.range φ).range := by
      refine MonoidHom.mem_range.2 ⟨g, ?_⟩
      have key := congrArg Ψ hg
      simp only [map_mul, hΨ1', map_eval α β Ψ hΨ1' hΨ2 w] at key
      exact key
    have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ _ hmem
    exact hw (List.map_eq_nil_iff.1 hnil)

theorem part3 (G H : Type) [Group G] [Group H] (α β : H →* G) :
    (∃ π : HNNExt α β →* Multiplicative ℤ,
        Function.Surjective π ∧
        (∀ g : G, π (hnnInl α β g) = 1) ∧
        π (hnnStable α β) = Multiplicative.ofAdd (1 : ℤ)) ∧
      (Function.Injective α → Function.Injective β →
        ∀ n : ℤ, (hnnStable α β) ^ n ∈ (hnnInl α β).range ↔ n = 0) := by
  obtain ⟨π, hπ1, hπ2⟩ := huniv α β (Multiplicative ℤ) 1 (Multiplicative.ofAdd (1 : ℤ))
    (by intro h; simp)
  have hπ1' : ∀ g, π (hnnInl α β g) = 1 := fun g => DFunLike.congr_fun hπ1 g
  have hpow : ∀ n : ℤ, π ((hnnStable α β) ^ n) = Multiplicative.ofAdd n := by
    intro n
    rw [map_zpow, hπ2, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨⟨π, ?_, hπ1', hπ2⟩, ?_⟩
  · intro n
    exact ⟨(hnnStable α β) ^ (Multiplicative.toAdd n), by rw [hpow]; rfl⟩
  · intro _ _ n
    constructor
    · intro hmem
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hmem
      have key := congrArg π hg
      rw [hπ1', hpow] at key
      exact ofAdd_eq_one.1 key.symm
    · rintro rfl
      exact MonoidHom.mem_range.2 ⟨1, by simp⟩

theorem part4 (G : Type) [Group G] :
    Nonempty (HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ) := by
  obtain ⟨Φ, hΦ1, hΦ2⟩ := huniv (MonoidHom.id G) (MonoidHom.id G) (G × Multiplicative ℤ)
    (MonoidHom.inl G (Multiplicative ℤ)) ((1 : G), Multiplicative.ofAdd (1 : ℤ))
    (by intro h; refine Prod.ext ?_ ?_ <;> simp)
  have hΦ1' : ∀ g, Φ (hnnInl (MonoidHom.id G) (MonoidHom.id G) g) = (g, 1) :=
    fun g => DFunLike.congr_fun hΦ1 g
  have hcomm : ∀ (g : G) (n : Multiplicative ℤ),
      Commute (hnnInl (MonoidHom.id G) (MonoidHom.id G) g)
        (zpowersHom _ (hnnStable (MonoidHom.id G) (MonoidHom.id G)) n) := by
    intro g n
    have h := hrel (MonoidHom.id G) (MonoidHom.id G) g
    have h' : Commute (hnnStable (MonoidHom.id G) (MonoidHom.id G))
        (hnnInl (MonoidHom.id G) (MonoidHom.id G) g) := mul_inv_eq_iff_eq_mul.1 h
    rw [zpowersHom_apply]
    exact (h'.zpow_left _).symm
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : G × Multiplicative ℤ →* HNNExt (MonoidHom.id G) (MonoidHom.id G),
      ∀ g n, Ψ (g, n) = hnnInl (MonoidHom.id G) (MonoidHom.id G) g *
        hnnStable (MonoidHom.id G) (MonoidHom.id G) ^ (Multiplicative.toAdd n) :=
    ⟨MonoidHom.noncommCoprod _ _ hcomm, fun g n => rfl⟩
  refine ⟨MonoidHom.toMulEquiv Φ Ψ ?_ ?_⟩
  · apply hext
    · ext g
      show Ψ (Φ (hnnInl (MonoidHom.id G) (MonoidHom.id G) g)) =
        hnnInl (MonoidHom.id G) (MonoidHom.id G) g
      rw [hΦ1', hΨ]
      simp
    · show Ψ (Φ (hnnStable (MonoidHom.id G) (MonoidHom.id G))) =
        hnnStable (MonoidHom.id G) (MonoidHom.id G)
      rw [hΦ2, hΨ]
      simp
  · apply MonoidHom.ext
    rintro ⟨g, n⟩
    show Φ (Ψ (g, n)) = (g, n)
    rw [hΨ, map_mul, map_zpow, hΦ1', hΦ2]
    have e1 : ((1 : G), Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd n) =
        ((1 : G), n) := by
      refine Prod.ext ?_ ?_
      · show (1 : G) ^ (Multiplicative.toAdd n) = 1
        exact one_zpow _
      · show (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd n) = n
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
        rfl
    rw [e1]
    show (g * 1, 1 * n) = (g, n)
    rw [mul_one, one_mul]

end OMA.S_mo_214931

theorem OMA.solution : type_of% @OMA.S_mo_214931.main :=
  ⟨OMA.S_mo_214931.part1, OMA.S_mo_214931.part2, OMA.S_mo_214931.part3,
    OMA.S_mo_214931.part4⟩
