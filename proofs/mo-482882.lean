import OMAStatements.S_mo_482882
import Mathlib

open OMA.S_mo_482882
open scoped commutatorElement

theorem oma482882_comm_top {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (h : commutator A = ⊤) : commutator B = ⊤ := by
  have h1 : Subgroup.map f ⁅(⊤ : Subgroup A), ⊤⁆ = ⁅Subgroup.map f ⊤, Subgroup.map f ⊤⁆ :=
    Subgroup.map_commutator ⊤ ⊤ f
  have hA : ⁅(⊤ : Subgroup A), ⊤⁆ = ⊤ := h
  rw [hA, Subgroup.map_top_of_surjective f hf] at h1
  exact h1.symm

theorem oma482882_top_center {G : Type} [Group G] (f : (⊤ : Subgroup G) →* G)
    (hf : ∀ y, f y = (y : G)) :
    (Subgroup.center (⊤ : Subgroup G)).map f = Subgroup.center G := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy2 : y ∈ Subgroup.center (⊤ : Subgroup G) := hy
    rw [Subgroup.mem_center_iff] at hy2
    rw [Subgroup.mem_center_iff]
    intro g
    rw [hf]
    exact congrArg Subtype.val (hy2 ⟨g, Subgroup.mem_top g⟩)
  · intro h
    rw [Subgroup.mem_center_iff] at h
    have hx2 : (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup G)) ∈ Subgroup.center (⊤ : Subgroup G) := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subtype.ext (h g)
    exact ⟨⟨x, Subgroup.mem_top x⟩, hx2, hf _⟩

theorem oma482882_key {G : Type} [Group G] (G₀ Z : Subgroup G) [hZ : Z.Normal] (h1 : G₀.Normal)
    (h2 : commutator G₀ = ⊤) (h3 : Subgroup.centralizer (G₀ : Set G) = Z)
    (h4 : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀)) : IsAlmostSimpleGroup (G ⧸ Z) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : G₀ →* G ⧸ Z, ∀ g : G₀, φ g = ((g : G) : G ⧸ Z) :=
    ⟨(QuotientGroup.mk' Z).comp G₀.subtype, fun g => rfl⟩
  have hker : φ.ker = Subgroup.center G₀ := by
    ext g
    rw [MonoidHom.mem_ker, hφ, QuotientGroup.eq_one_iff, ← h3, Subgroup.mem_centralizer_iff,
      Subgroup.mem_center_iff]
    constructor
    · intro h x
      exact Subtype.ext (h x x.2)
    · intro h x hx
      exact congrArg Subtype.val (h ⟨x, hx⟩)
  refine ⟨φ.range, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rintro _ ⟨g0, rfl⟩ q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine MonoidHom.mem_range.mpr ⟨⟨g * g0 * g⁻¹, h1.conj_mem _ g0.2 g⟩, ?_⟩
    rw [hφ, hφ]
    rfl
  · have e1 : G₀ ⧸ φ.ker ≃* G₀ ⧸ Subgroup.center G₀ := QuotientGroup.quotientMulEquivOfEq hker
    have e2 : G₀ ⧸ φ.ker ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
    have := h4
    exact (e2.symm.trans e1).isSimpleGroup
  · exact oma482882_comm_top φ.rangeRestrict φ.rangeRestrict_surjective h2
  · rw [eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨K, hK⟩ : ∃ K : Subgroup G,
        K = (Subgroup.centralizer (φ.range : Set (G ⧸ Z))).comap (QuotientGroup.mk' Z) := ⟨_, rfl⟩
    have hgK : g ∈ K := by
      rw [hK]
      exact Subgroup.mem_comap.mpr hq
    have hKG : ⁅K, G₀⁆ ≤ Subgroup.centralizer (G₀ : Set G) := by
      rw [Subgroup.commutator_le]
      intro k hk g0 hg0
      rw [hK] at hk
      have hk2 : (QuotientGroup.mk' Z) k ∈ Subgroup.centralizer (φ.range : Set (G ⧸ Z)) :=
        Subgroup.mem_comap.mp hk
      rw [Subgroup.mem_centralizer_iff] at hk2
      have hk3 := hk2 (φ ⟨g0, hg0⟩) (MonoidHom.mem_range.mpr ⟨⟨g0, hg0⟩, rfl⟩)
      rw [hφ] at hk3
      have hk4 : (QuotientGroup.mk' Z) ⁅k, g0⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact hk3.symm
      rw [h3]
      exact (QuotientGroup.eq_one_iff _).mp hk4
    have hc1 : ⁅⁅G₀, K⁆, G₀⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_comm]
      exact hKG
    have hc2 : ⁅⁅K, G₀⁆, G₀⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact hKG
    have hc3 : ⁅⁅G₀, G₀⁆, K⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate hc1 hc2
    have hperf : ⁅G₀, G₀⁆ = G₀ := by
      rw [← Subgroup.map_subtype_commutator, h2, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [hperf, Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.le_centralizer_iff] at hc3
    have hgZ : g ∈ Z := by
      rw [← h3]
      exact hc3 hgK
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hgZ)

theorem oma482882_part1 (G : Type) [Group G] :
    IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  have he : (Subgroup.center (⊤ : Subgroup G)).map
      ((Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) : (⊤ : Subgroup G) →* G) =
        Subgroup.center G :=
    oma482882_top_center _ (fun _ => rfl)
  have e : (⊤ : Subgroup G) ⧸ Subgroup.center (⊤ : Subgroup G) ≃* G ⧸ Subgroup.center G :=
    QuotientGroup.congr _ _ Subgroup.topEquiv he
  constructor
  · rintro ⟨-, h2, -, h4⟩
    refine ⟨oma482882_comm_top (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).surjective h2, ?_⟩
    have := h4
    exact e.symm.isSimpleGroup
  · rintro ⟨h2, h4⟩
    refine ⟨inferInstance, oma482882_comm_top
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.surjective h2, ?_, ?_⟩
    · show Subgroup.centralizer ((⊤ : Subgroup G) : Set G) =
        (Subgroup.center (⊤ : Subgroup G)).map (⊤ : Subgroup G).subtype
      rw [oma482882_top_center (⊤ : Subgroup G).subtype (fun _ => rfl), Subgroup.coe_top,
        Subgroup.centralizer_univ]
    · have := h4
      exact e.isSimpleGroup

theorem oma482882_part2 {G : Type} [Group G] (G₀ : Subgroup G) (hc : Subgroup.center G₀ = ⊥) :
    IsNearlySimple G₀ ↔ G₀.Normal ∧ IsSimpleGroup G₀ ∧ commutator G₀ = ⊤ ∧
      Subgroup.centralizer (G₀ : Set G) = ⊥ := by
  have hz : centerSubgroup G₀ = ⊥ := by
    show (Subgroup.center G₀).map G₀.subtype = ⊥
    rw [hc, Subgroup.map_bot]
  have e : G₀ ⧸ Subgroup.center G₀ ≃* G₀ :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have := h4
    exact ⟨h1, e.symm.isSimpleGroup, h2, h3.trans hz⟩
  · rintro ⟨h1, h4, h2, h3⟩
    have := h4
    exact ⟨h1, h2, h3.trans hz.symm, e.isSimpleGroup⟩

theorem oma482882_part3 {G : Type} [Group G] (G₀ : Subgroup G) (h : IsNearlySimple G₀) :
    (centerSubgroup G₀).Normal ∧ Subgroup.center G ≤ centerSubgroup G₀ ∧
      ∀ [hN : (centerSubgroup G₀).Normal], IsAlmostSimpleGroup (G ⧸ centerSubgroup G₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← h3]
    have := h1
    infer_instance
  · rw [← h3]
    exact Subgroup.center_le_centralizer _
  · intro hN
    exact oma482882_key G₀ (centerSubgroup G₀) h1 h2 h3 h4

theorem oma482882_part4 (G : Type) [Group G] (h : IsQuasisimple G) :
    ¬ (∀ x y : G, x * y = y * x) ∧ IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
  obtain ⟨h1, h2, h3, h4⟩ := (oma482882_part1 G).2 h
  refine ⟨?_, ?_⟩
  · intro hab
    obtain ⟨-, hs⟩ := h
    have := hs
    obtain ⟨a, b, hne⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
    apply hne
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have hx : ∀ z : G, (z : G ⧸ Subgroup.center G) = 1 := fun z =>
      (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_center_iff.mpr (fun g => hab g z))
    rw [hx x, hx y]
  · exact oma482882_key ⊤ (Subgroup.center G) h1 h2
      (by rw [Subgroup.coe_top, Subgroup.centralizer_univ]) h4

theorem OMA.solution : type_of% @OMA.S_mo_482882.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    exact oma482882_part1 G
  · intro G _ G₀ hc
    exact oma482882_part2 G₀ hc
  · intro G _ G₀ h
    exact oma482882_part3 G₀ h
  · intro G _ h
    exact oma482882_part4 G h
