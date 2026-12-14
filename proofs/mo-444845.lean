import OMAStatements.S_mo_444845
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T T₁ T₂ u₁ u₂ h₁ h₂
    obtain ⟨f, hf⟩ := (h₁ T₂).2 u₂
    obtain ⟨g, hg⟩ := (h₂ T₁).2 u₁
    have hf' : u₁ ≫ ι.map f = u₂ := hf
    have hg' : u₂ ≫ ι.map g = u₁ := hg
    have e1 : f ≫ g = 𝟙 T₁ := by
      apply (h₁ T₁).1
      show u₁ ≫ ι.map (f ≫ g) = u₁ ≫ ι.map (𝟙 T₁)
      rw [ι.map_comp, ← Category.assoc, hf', hg', ι.map_id, Category.comp_id]
    have e2 : g ≫ f = 𝟙 T₂ := by
      apply (h₂ T₂).1
      show u₂ ≫ ι.map (g ≫ f) = u₂ ≫ ι.map (𝟙 T₂)
      rw [ι.map_comp, ← Category.assoc, hg', hf', ι.map_id, Category.comp_id]
    exact ⟨⟨f, g, e1, e2⟩, hf', hg'⟩
  · intro C D _ _ ι _ _ X A
    constructor
    · intro f g h
      have h' : 𝟙 (ι.obj X) ≫ ι.map f = 𝟙 (ι.obj X) ≫ ι.map g := h
      rw [Category.id_comp, Category.id_comp] at h'
      exact ι.map_injective h'
    · intro g
      obtain ⟨f, hf⟩ := ι.map_surjective g
      refine ⟨f, ?_⟩
      show 𝟙 (ι.obj X) ≫ ι.map f = g
      rw [Category.id_comp, hf]
  · intro C D _ _ L ι adj T A
    constructor
    · intro f g h
      have h' : adj.unit.app T ≫ ι.map f = adj.unit.app T ≫ ι.map g := h
      apply (adj.homEquiv T A).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      exact h'
    · intro g
      refine ⟨(adj.homEquiv T A).symm g, ?_⟩
      have h1 := (adj.homEquiv T A).apply_symm_apply g
      rw [Adjunction.homEquiv_unit] at h1
      exact h1
  · intro C D _ _ ι T₁ T₂ P_C j₁ j₂ hPC T₁' T₂' P_D k₁ k₂ hPD u₁ u₂ h₁ h₂
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := hPC (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)
    refine ⟨u, hu1, hu2, fun A => ⟨?_, ?_⟩⟩
    · intro f f' hff
      have hff' : u ≫ ι.map f = u ≫ ι.map f' := hff
      have e1 : k₁ ≫ f = k₁ ≫ f' := by
        apply (h₁ A).1
        show u₁ ≫ ι.map (k₁ ≫ f) = u₁ ≫ ι.map (k₁ ≫ f')
        rw [ι.map_comp, ι.map_comp, ← Category.assoc, ← Category.assoc, ← hu1,
          Category.assoc, Category.assoc, hff']
      have e2 : k₂ ≫ f = k₂ ≫ f' := by
        apply (h₂ A).1
        show u₂ ≫ ι.map (k₂ ≫ f) = u₂ ≫ ι.map (k₂ ≫ f')
        rw [ι.map_comp, ι.map_comp, ← Category.assoc, ← Category.assoc, ← hu2,
          Category.assoc, Category.assoc, hff']
      obtain ⟨w, -, hw⟩ := hPD (k₁ ≫ f) (k₂ ≫ f)
      exact (hw f ⟨rfl, rfl⟩).trans (hw f' ⟨e1.symm, e2.symm⟩).symm
    · intro h
      obtain ⟨f₁, hf₁⟩ := (h₁ A).2 (j₁ ≫ h)
      obtain ⟨f₂, hf₂⟩ := (h₂ A).2 (j₂ ≫ h)
      have hf₁' : u₁ ≫ ι.map f₁ = j₁ ≫ h := hf₁
      have hf₂' : u₂ ≫ ι.map f₂ = j₂ ≫ h := hf₂
      obtain ⟨f, ⟨hfk1, hfk2⟩, -⟩ := hPD f₁ f₂
      refine ⟨f, ?_⟩
      show u ≫ ι.map f = h
      obtain ⟨w, -, hw⟩ := hPC (j₁ ≫ h) (j₂ ≫ h)
      have a1 : j₁ ≫ (u ≫ ι.map f) = j₁ ≫ h := by
        rw [← Category.assoc, hu1, Category.assoc, ← ι.map_comp, hfk1, hf₁']
      have a2 : j₂ ≫ (u ≫ ι.map f) = j₂ ≫ h := by
        rw [← Category.assoc, hu2, Category.assoc, ← ι.map_comp, hfk2, hf₂']
      exact (hw (u ≫ ι.map f) ⟨a1, a2⟩).trans (hw h ⟨rfl, rfl⟩).symm
  · intro C D _ _ ι T T' u
    constructor
    · intro h A
      constructor
      · intro f g hfg
        have hfg' : (u ≫ ι.map f.unop).op = (u ≫ ι.map g.unop).op := hfg
        exact Quiver.Hom.unop_inj ((h A.unop).1 (Quiver.Hom.op_inj hfg'))
      · intro g
        obtain ⟨f, hf⟩ := (h A.unop).2 g.unop
        have hf' : u ≫ ι.map f = g.unop := hf
        refine ⟨f.op, ?_⟩
        show (u ≫ ι.map f).op = g
        rw [hf']
        rfl
    · intro h A
      constructor
      · intro f g hfg
        have hfg' : u ≫ ι.map f = u ≫ ι.map g := hfg
        have h2 : f.op = g.op :=
          (h (Opposite.op A)).1 (a₁ := f.op) (a₂ := g.op) (congrArg Quiver.Hom.op hfg')
        exact Quiver.Hom.op_inj h2
      · intro g
        obtain ⟨f, hf⟩ := (h (Opposite.op A)).2 g.op
        have hf' : (u ≫ ι.map f.unop).op = g.op := hf
        exact ⟨f.unop, Quiver.Hom.op_inj hf'⟩
  · rintro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hα h2 ⟨T', u, hu⟩
    obtain ⟨f, hf⟩ := (hu A).2 α
    have hf' : u ≫ ι.map f = α := hf
    have h3 : twoD T' f = zD T' := by
      apply (hu A).1
      show u ≫ ι.map (twoD T' f) = u ≫ ι.map (zD T')
      rw [htwo, hf', h2, hz]
    apply hα
    rw [← hf', htf T' f h3, hz]
