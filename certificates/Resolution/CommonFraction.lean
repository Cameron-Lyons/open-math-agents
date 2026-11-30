import AffineResolution

/-! A finite integral model embedded in the same fraction field contains a
nonzero conductor. Thus smoothness of the finite model gives a resolution. -/
namespace ResolutionOpen
open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors
universe u
variable (R S K : Type u) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Field K]
  [Algebra R S] [Algebra R K] [Algebra S K] [tower : IsScalarTower R S K]
  [fracR : IsFractionRing R K] [fracS : IsFractionRing S K] [finite : Module.Finite R S]

include fracR fracS tower finite

theorem common_conductor : ∃ d : R, d ≠ 0 ∧ ∀ x : S, ∃ a : R, algebraMap R S a = d • x := by
  obtain ⟨t,span⟩ := Module.Finite.fg_top (R := R) (M := S)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples R⁰ t (algebraMap S K)
  refine ⟨b,nonZeroDivisors.ne_zero b.property,?_⟩
  intro x
  have member : x ∈ Submodule.span R (t : Set S) := span.symm ▸ Submodule.mem_top
  induction member using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha⟩ := hb x hx
    refine ⟨a,IsFractionRing.injective S K ?_⟩
    rw [←IsScalarTower.algebraMap_apply R S K,Algebra.smul_def,map_mul,
      ←IsScalarTower.algebraMap_apply R S K]
    simpa only [Algebra.smul_def] using ha
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨a+c,by rw [map_add,ha,hc,smul_add]⟩
  | smul t x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨t*a,?_⟩
    rw [map_mul,ha]
    simp only [Algebra.smul_def]
    ring

theorem finite_smooth_model {T : Scheme.{u}} (s : Spec (.of R) ⟶ T)
    (smooth : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ s)) :
    Scheme.HasResolution s := by
  obtain ⟨d,hd,clear⟩ := common_conductor R S K
  have inj : Function.Injective (algebraMap R S) := by
    apply Function.Injective.of_comp (f := algebraMap S K)
    simpa only [←RingHom.coe_comp,←IsScalarTower.algebraMap_eq] using IsFractionRing.injective R K
  apply affine_resolution s (algebraMap R S) (RingHom.finite_algebraMap.mpr inferInstance) smooth d
  · exact fun h => hd (inj (h.trans (map_zero _).symm))
  · constructor
    · apply Localization.awayMap_injective_iff.mpr
      intro a ha
      exact ⟨0,by simp [inj (ha.trans (map_zero _).symm)]⟩
    · apply Localization.awayMap_surjective_iff.mpr
      intro x
      obtain ⟨a,ha⟩ := clear x
      exact ⟨a,1,by simpa only [pow_one,Algebra.smul_def] using ha⟩

#print axioms common_conductor
#print axioms finite_smooth_model
end ResolutionOpen
