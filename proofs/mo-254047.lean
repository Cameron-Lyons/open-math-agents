import OMAStatements.S_mo_254047

/-!
# Descent of flatness from algebras to monoids for sharp rational polyhedral cones (`mo-254047`)

Let `σ ≤ τ` be sharp rational polyhedral cones in a finite-dimensional real vector space `V` with
basis `basis`, and let `u : latticeDual basis τ →+ latticeDual basis σ` be the inclusion of dual
lattice monoids. Suppose `R[u] : R[A] →+* R[B]` is flat for some nontrivial commutative ring `R`.

1. **Group generation (`B ⊆ A - A`)**: Since `τ` is rational polyhedral and salient, the sum
   `m₀ = ∑ m ∈ normals, m` lies in `A = latticeDual basis τ` and is strictly positive on `τ \ {0}`.
   By compactness of the unit sphere in `Fin d → ℝ`, `m₀` has a strictly positive minimum on the
   unit-sphere slice of `τ`, so for every `w ∈ dualLattice basis` there exists `N : ℕ` with
   `N • m₀ + w ∈ A`, giving `w = (N • m₀ + w) - N • m₀ ∈ A - A`.
2. **Equational criterion for flatness**: Given `b, b' ∈ B`, write `b - b' = a₁ - a₂` with
   `a₁, a₂ ∈ A`, so `u a₂ + b = u a₁ + b'` and `X^{a₂} • X^b + (-X^{a₁}) • X^{b'} = 0` in `R[B]`.
   Applying `Module.Flat.isTrivialRelation_of_sum_smul_eq_zero` yields `k`, `p, q : Fin k → R[A]`,
   and `y : Fin k → R[B]` with `X^b = ∑ j, p j • y j`, `X^{b'} = ∑ j, q j • y j`, and
   `X^{a₂} * p j = X^{a₁} * q j` for all `j`. Extracting a nonzero term at `b` from the first
   identity gives `j`, `a ∈ (p j).support`, and `c ∈ (y j).support` with `u a + c = b`. Evaluating
   `X^{a₂} * p j = X^{a₁} * q j` at `a₂ + a` uses cancellativity of `A` to produce `a' ∈ A` with
   `a₁ + a' = a₂ + a`, whence `u a' + c = b'`.
3. **Equalizer condition**: Since `A` and `B` are additive submonoids of `Module.Dual ℝ V`, `u` is
   injective and `B` is cancellative, so `u a + b = u a' + b` implies `a = a'`.
-/

namespace OMA_mo_254047

open OMA.S_mo_254047
open scoped Pointwise

private lemma exists_strict_pos_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (basis : Module.Basis ι ℝ V) (τ : PointedCone ℝ V)
    (hsal : τ.toConvexCone.Salient) (hrat : IsRationalPolyhedral basis τ) :
    ∃ m₀ : Module.Dual ℝ V, m₀ ∈ dualLattice basis ∧
      (∀ v ∈ τ, 0 ≤ m₀ v) ∧ (∀ v ∈ τ, v ≠ 0 → 0 < m₀ v) := by
  obtain ⟨normals, hnorm_lat, hτ_eq⟩ := hrat
  let m₀ : Module.Dual ℝ V := ∑ m ∈ normals, m
  have hm₀_lat : m₀ ∈ dualLattice basis :=
    (dualLattice basis).sum_mem fun m hm => hnorm_lat m hm
  have hmem_iff : ∀ v : V, v ∈ τ ↔ ∀ m ∈ normals, 0 ≤ m v := by
    intro v
    rw [hτ_eq]
    rfl
  have hnonneg : ∀ v ∈ τ, 0 ≤ m₀ v := by
    intro v hv
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun m hm => (hmem_iff v).mp hv m hm
  have hpos : ∀ v ∈ τ, v ≠ 0 → 0 < m₀ v := by
    intro v hv hv0
    refine lt_of_le_of_ne (hnonneg v hv) ?_
    intro hzero
    have hsum0 : ∑ m ∈ normals, m v = 0 := by
      rw [← LinearMap.sum_apply]
      exact hzero.symm
    have hall0 : ∀ m ∈ normals, m v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m hm => (hmem_iff v).mp hv m hm).mp hsum0
    have hneg_mem : -v ∈ τ := by
      rw [hmem_iff]
      intro m hm
      rw [map_neg, hall0 m hm, neg_zero]
    exact hsal v hv hv0 hneg_mem
  exact ⟨m₀, hm₀_lat, hnonneg, hpos⟩

private lemma exists_diff_in_latticeDual {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (basis : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (τ : PointedCone ℝ V)
    (hsal : τ.toConvexCone.Salient) (hrat : IsRationalPolyhedral basis τ)
    (w : Module.Dual ℝ V) (hw : w ∈ dualLattice basis) :
    ∃ a₁ a₂ : latticeDual basis τ, (a₁ : Module.Dual ℝ V) - (a₂ : Module.Dual ℝ V) = w := by
  obtain ⟨m₀, hm₀_lat, hm₀_nn, hm₀_pos⟩ := exists_strict_pos_dual basis τ hsal hrat
  obtain ⟨normals, _, hτ_eq⟩ := hrat
  let d := Module.finrank ℝ V
  let e : V ≃ₗ[ℝ] (Fin d → ℝ) := basis.equivFun
  let S : Set (Fin d → ℝ) :=
    Metric.sphere (0 : Fin d → ℝ) 1 ∩ {u | e.symm u ∈ τ}
  have hτ_closed : IsClosed {u : Fin d → ℝ | e.symm u ∈ τ} := by
    have heq : {u : Fin d → ℝ | e.symm u ∈ τ} =
        ⋂ m ∈ normals, {u : Fin d → ℝ | 0 ≤ (m.comp e.symm.toLinearMap) u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [hτ_eq]
      rfl
    rw [heq]
    refine isClosed_biInter fun m _ => ?_
    exact isClosed_le continuous_const (m.comp e.symm.toLinearMap).continuous_of_finiteDimensional
  have hS_cpt : IsCompact S := (isCompact_sphere (0 : Fin d → ℝ) 1).inter_right hτ_closed
  have hexN : ∃ N : ℕ, ∀ v ∈ τ, 0 ≤ ((N : ℕ) • m₀ + w) v := by
    by_cases hSne : S.Nonempty
    · have hm₀_cont : Continuous (fun u : Fin d → ℝ => (m₀.comp e.symm.toLinearMap) u) :=
        (m₀.comp e.symm.toLinearMap).continuous_of_finiteDimensional
      have hw_cont : Continuous (fun u : Fin d → ℝ => (w.comp e.symm.toLinearMap) u) :=
        (w.comp e.symm.toLinearMap).continuous_of_finiteDimensional
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_cpt.exists_isMinOn hSne hm₀_cont.continuousOn
      obtain ⟨u₁, _, hu₁_min⟩ := hS_cpt.exists_isMinOn hSne hw_cont.continuousOn
      have hu₀_ne : e.symm u₀ ≠ 0 := by
        intro h0
        have hu0 : u₀ = 0 := by
          have := congrArg e h0
          simpa using this
        have h1 : ‖u₀‖ = 1 := by simpa using hu₀S.1
        rw [hu0, norm_zero] at h1
        exact zero_ne_one h1
      have hδ : 0 < m₀ (e.symm u₀) := hm₀_pos (e.symm u₀) hu₀S.2 hu₀_ne
      obtain ⟨N, hN⟩ := exists_nat_gt (-(w (e.symm u₁)) / m₀ (e.symm u₀))
      refine ⟨N, fun v hv => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0
        simp
      · have hev0 : e v ≠ 0 := fun h => hv0 (e.injective (by simpa using h))
        have hr_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hev0
        let u : Fin d → ℝ := ‖e v‖⁻¹ • e v
        have hu_norm : ‖u‖ = 1 := by
          simp only [u, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hr_pos.ne'
        have heu : e.symm u = ‖e v‖⁻¹ • v := by
          simp only [u, map_smul, LinearEquiv.symm_apply_apply]
        have huS : u ∈ S := by
          refine ⟨by simpa using hu_norm, ?_⟩
          change e.symm u ∈ τ
          rw [heu]
          exact τ.smul_mem (inv_pos.mpr hr_pos).le hv
        have hm₀_ge : m₀ (e.symm u₀) ≤ m₀ (e.symm u) := hu₀_min huS
        have hw_ge : w (e.symm u₁) ≤ w (e.symm u) := hu₁_min huS
        have hcomb : 0 ≤ (N : ℝ) * m₀ (e.symm u) + w (e.symm u) := by
          have h1 : -(w (e.symm u₁)) < (N : ℝ) * m₀ (e.symm u₀) := (div_lt_iff₀ hδ).mp hN
          have h2 : (N : ℝ) * m₀ (e.symm u₀) ≤ (N : ℝ) * m₀ (e.symm u) :=
            mul_le_mul_of_nonneg_left hm₀_ge (Nat.cast_nonneg N)
          linarith
        have hv_eq : v = ‖e v‖ • e.symm u := by
          rw [heu, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        rw [hv_eq, map_smul, smul_eq_mul]
        apply mul_nonneg hr_pos.le
        simpa [nsmul_eq_mul] using hcomb
    · refine ⟨0, fun v hv => ?_⟩
      have hv0 : v = 0 := by
        by_contra hvne
        have hev0 : e v ≠ 0 := fun h => hvne (e.injective (by simpa using h))
        have hr_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hev0
        let u : Fin d → ℝ := ‖e v‖⁻¹ • e v
        have hu_norm : ‖u‖ = 1 := by
          simp only [u, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hr_pos.ne'
        have heu : e.symm u = ‖e v‖⁻¹ • v := by
          simp only [u, map_smul, LinearEquiv.symm_apply_apply]
        refine hSne ⟨u, by simpa using hu_norm, ?_⟩
        change e.symm u ∈ τ
        rw [heu]
        exact τ.smul_mem (inv_pos.mpr hr_pos).le hv
      subst hv0
      simp
  obtain ⟨N, hN⟩ := hexN
  have h1_mem : N • m₀ + w ∈ latticeDual basis τ := by
    refine ⟨hN, (dualLattice basis).add_mem ((dualLattice basis).nsmul_mem hm₀_lat N) hw⟩
  have h2_mem : N • m₀ ∈ latticeDual basis τ := by
    refine ⟨fun v hv => ?_, (dualLattice basis).nsmul_mem hm₀_lat N⟩
    change 0 ≤ (N • m₀) v
    rw [LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg N) (hm₀_nn v hv)
  refine ⟨⟨N • m₀ + w, h1_mem⟩, ⟨N • m₀, h2_mem⟩, ?_⟩
  simp

private lemma isFlatMonoidMap_of_flat_algebra {R A B : Type*} [CommRing R] [Nontrivial R]
    [AddCommMonoid A] [IsCancelAdd A] [AddCommMonoid B] [IsCancelAdd B]
    (u : A →+ B) (hu_inj : Function.Injective u)
    (hflat : RingHom.Flat (AddMonoidAlgebra.mapDomainRingHom R u))
    (hgen : ∀ b b' : B, ∃ a₁ a₂ : A, u a₂ + b = u a₁ + b') :
    IsFlatMonoidMap u := by
  classical
  let φ : AddMonoidAlgebra R A →+* AddMonoidAlgebra R B := AddMonoidAlgebra.mapDomainRingHom R u
  let instMod : Module (AddMonoidAlgebra R A) (AddMonoidAlgebra R B) := φ.toAlgebra.toModule
  have hsmul : ∀ (p : AddMonoidAlgebra R A) (z : AddMonoidAlgebra R B),
      @SMul.smul _ _ instMod.toSMul p z = φ p * z :=
    fun _ _ => rfl
  constructor
  · intro b b'
    obtain ⟨a₁, a₂, hrel_B⟩ := hgen b b'
    let f : Fin 2 → AddMonoidAlgebra R A :=
      ![AddMonoidAlgebra.single a₂ (1 : R), -AddMonoidAlgebra.single a₁ (1 : R)]
    let x : Fin 2 → AddMonoidAlgebra R B :=
      ![AddMonoidAlgebra.single b (1 : R), AddMonoidAlgebra.single b' (1 : R)]
    have hsum0 : ∑ i : Fin 2, @SMul.smul _ _ instMod.toSMul (f i) (x i) = 0 := by
      rw [Fin.sum_univ_two, hsmul, hsmul]
      change φ (AddMonoidAlgebra.single a₂ (1 : R)) * AddMonoidAlgebra.single b (1 : R) +
        φ (-AddMonoidAlgebra.single a₁ (1 : R)) * AddMonoidAlgebra.single b' (1 : R) = 0
      rw [map_neg, neg_mul]
      change AddMonoidAlgebra.mapDomain u (AddMonoidAlgebra.single a₂ (1 : R)) *
          AddMonoidAlgebra.single b (1 : R) +
        -(AddMonoidAlgebra.mapDomain u (AddMonoidAlgebra.single a₁ (1 : R)) *
          AddMonoidAlgebra.single b' (1 : R)) = 0
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        one_mul, hrel_B, add_neg_cancel]
    obtain ⟨k, coeff, y, hx_eq, hrel_eq⟩ :=
      @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (AddMonoidAlgebra R A)
        (AddMonoidAlgebra R B) _ _ instMod hflat (Fin 2) _ f x hsum0
    have hxb : AddMonoidAlgebra.single b (1 : R) = ∑ j : Fin k, φ (coeff 0 j) * y j := hx_eq 0
    have hb_supp : b ∈ (∑ j : Fin k, φ (coeff 0 j) * y j).coeff.support := by
      rw [← hxb, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_pos rfl]
      exact one_ne_zero
    have hb_coeff_ne : (∑ j : Fin k, (φ (coeff 0 j) * y j).coeff) b ≠ 0 := by
      have h1 : AddMonoidAlgebra.coeffAddEquiv (∑ j : Fin k, φ (coeff 0 j) * y j) b ≠ 0 :=
        Finsupp.mem_support_iff.mp hb_supp
      rwa [map_sum] at h1
    rw [Finsupp.finsetSum_apply] at hb_coeff_ne
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_coeff_ne
    have hb_mul_supp : b ∈ (φ (coeff 0 j) * y j).coeff.support :=
      Finsupp.mem_support_iff.mpr hj_ne
    have hb_add := AddMonoidAlgebra.support_coeff_mul_subset (φ (coeff 0 j)) (y j) hb_mul_supp
    obtain ⟨z, hz_supp, c, _, hzc⟩ := Finset.mem_add.mp hb_add
    have hz_map : z ∈ (Finsupp.mapDomain u (coeff 0 j).coeff).support := hz_supp
    obtain ⟨a, ha_supp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz_map)
    have hrel_j : AddMonoidAlgebra.single a₂ (1 : R) * coeff 0 j =
        AddMonoidAlgebra.single a₁ (1 : R) * coeff 1 j := by
      have hj0 := hrel_eq j
      rw [Fin.sum_univ_two] at hj0
      change AddMonoidAlgebra.single a₂ (1 : R) * coeff 0 j +
        (-AddMonoidAlgebra.single a₁ (1 : R)) * coeff 1 j = 0 at hj0
      rw [neg_mul] at hj0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hj0)
    have hlhs_supp : a₂ + a ∈ (AddMonoidAlgebra.single a₂ (1 : R) * coeff 0 j).coeff.support := by
      rw [AddMonoidAlgebra.support_coeff_single_mul (coeff 0 j) (1 : R) (fun r => by simp) a₂]
      exact Finset.mem_map.mpr ⟨a, ha_supp, rfl⟩
    have hrhs_supp : a₂ + a ∈ (AddMonoidAlgebra.single a₁ (1 : R) * coeff 1 j).coeff.support := by
      rwa [← hrel_j]
    have hrhs_img :=
      AddMonoidAlgebra.support_coeff_single_mul_subset (coeff 1 j) (1 : R) a₁ hrhs_supp
    obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hrhs_img
    refine ⟨c, a, a', hzc, ?_⟩
    have h1 : u a₁ + (u a' + c) = u a₁ + b' := by
      calc
        u a₁ + (u a' + c) = (u a₁ + u a') + c := (add_assoc _ _ _).symm
        _ = u (a₁ + a') + c := by rw [map_add]
        _ = u (a₂ + a) + c := by rw [ha']
        _ = u a₂ + (u a + c) := by rw [map_add, add_assoc]
        _ = u a₂ + b := by rw [hzc]
        _ = u a₁ + b' := hrel_B
    exact add_left_cancel h1
  · intro b a a' h
    have haa' : a = a' := hu_inj (add_right_cancel h)
    refine ⟨b, 0, ?_, ?_⟩
    · simp
    · simp [haa']

end OMA_mo_254047

open OMA.S_mo_254047 OMA_mo_254047

theorem OMA.solution : type_of% @OMA.S_mo_254047.main := by
  intro V _ _ _ basis σ τ _ _ hτ_sal hτ_rat hστ ⟨R, hCR, hNT, hflat⟩
  have hu_inj : Function.Injective (dualInclusion basis hστ) :=
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : latticeDual basis σ → Module.Dual ℝ V) h)
  have hgen : ∀ b b' : latticeDual basis σ,
      ∃ a₁ a₂ : latticeDual basis τ,
        dualInclusion basis hστ a₂ + b = dualInclusion basis hστ a₁ + b' := by
    intro b b'
    have hdiff_lat : (b : Module.Dual ℝ V) - (b' : Module.Dual ℝ V) ∈ dualLattice basis :=
      (dualLattice basis).sub_mem b.2.2 b'.2.2
    obtain ⟨a₁, a₂, ha_diff⟩ :=
      exists_diff_in_latticeDual basis τ hτ_sal hτ_rat _ hdiff_lat
    refine ⟨a₁, a₂, Subtype.ext ?_⟩
    change (a₂ : Module.Dual ℝ V) + (b : Module.Dual ℝ V) =
      (a₁ : Module.Dual ℝ V) + (b' : Module.Dual ℝ V)
    have h1 : (a₁ : Module.Dual ℝ V) - (a₂ : Module.Dual ℝ V) =
        (b : Module.Dual ℝ V) - (b' : Module.Dual ℝ V) := ha_diff
    calc
      (a₂ : Module.Dual ℝ V) + (b : Module.Dual ℝ V)
          = (a₂ : Module.Dual ℝ V) + ((b : Module.Dual ℝ V) - (b' : Module.Dual ℝ V) +
              (b' : Module.Dual ℝ V)) := by rw [sub_add_cancel]
      _ = (a₂ : Module.Dual ℝ V) + (((a₁ : Module.Dual ℝ V) - (a₂ : Module.Dual ℝ V)) +
              (b' : Module.Dual ℝ V)) := by rw [← h1]
      _ = ((a₂ : Module.Dual ℝ V) + ((a₁ : Module.Dual ℝ V) - (a₂ : Module.Dual ℝ V))) +
              (b' : Module.Dual ℝ V) := (add_assoc _ _ _).symm
      _ = (a₁ : Module.Dual ℝ V) + (b' : Module.Dual ℝ V) := by rw [add_sub_cancel]
  exact @isFlatMonoidMap_of_flat_algebra R (latticeDual basis τ) (latticeDual basis σ)
    hCR hNT _ _ _ _ (dualInclusion basis hστ) hu_inj hflat hgen
