import OMAStatements.S_mo_394440

noncomputable section
namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {A B : E →L[ℝ] F} {s : F →L[ℝ] E} {J : H →L[ℝ] E} {t : E →L[ℝ] ℝ}


theorem split_id (right : ∀ w, A (s w) = w) :
    A.comp s = ContinuousLinearMap.id ℝ F := ContinuousLinearMap.ext right

theorem factor (right : ∀ w, A (s w) = w) (critical : ∀ v, A v = 0 → t v = 0)
    (v : E) : t v = t (s (A v)) := by
  have h := critical (v - s (A v)) (by rw [map_sub, right, sub_self])
  exact sub_eq_zero.mp ((map_sub t _ _).symm.trans h)

theorem factor_at (right : ∀ w, A (s w) = w)
    (critical : ∀ v, A v = 0 → t v = 0) (v : E) :
    multiplier t s A (A v) = t v := by
  unfold multiplier
  rw [split_id right, ContinuousLinearMap.inverse_id]
  exact (factor right critical v).symm

theorem linear_chart (right : ∀ w, A (s w) = w) (tangent : Tangent A J)
    (p : Jet E F) (inv : (p.2.comp s).IsInvertible) :
    p ∈ locus t ↔ equations t s J p = 0 := by
  let B := p.2
  let u := multiplier t s B
  have sec (w : F) : B (s ((B.comp s).inverse w)) = w := inv.self_apply_inverse w
  have val (w : F) : u (B (s w)) = t (s w) := by
    change t (s ((B.comp s).inverse ((B.comp s) w))) = _
    rw [inv.inverse_apply_self]
  constructor
  · rintro ⟨z, _, killed⟩
    apply Prod.ext z
    change t.comp J - u.comp (B.comp J) = 0
    apply sub_eq_zero.mpr
    apply ContinuousLinearMap.ext
    intro a
    have h : B (J a - s ((B.comp s).inverse (B (J a)))) = 0 := by
      rw [map_sub, sec, sub_self]
    have eq := killed _ h
    rw [map_sub] at eq
    exact sub_eq_zero.mp eq
  · intro zero
    have normal : p.1 = 0 := congrArg Prod.fst zero
    have onJ : t.comp J = u.comp (B.comp J) := sub_eq_zero.mp (congrArg Prod.snd zero)
    refine ⟨normal, fun w => ⟨_, sec w⟩, ?_⟩
    intro v hv
    obtain ⟨a, ha⟩ := tangent.2.2 (v - s (A v)) (by rw [map_sub, right, sub_self])
    have eq : t (J a) = u (B (J a)) := DFunLike.congr_fun onJ a
    change B v = 0 at hv
    rw [ha, map_sub, map_sub, hv, map_sub, val, map_zero] at eq
    simpa using congrArg (fun z : ℝ => z + t (s (A v))) eq

end OMA.S_mo_394440
end

noncomputable section
namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {A B : E →L[ℝ] F} {s : F →L[ℝ] E} {J : H →L[ℝ] E} {t : E →L[ℝ] ℝ}


theorem from_unit (B : F →L[ℝ] F) (h : IsUnit B) : B.IsInvertible := by
  obtain ⟨u, rfl⟩ := h
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := (↑u⁻¹ : F →L[ℝ] F)) u.mul_inv u.inv_mul

theorem near_inv [FiniteDimensional ℝ F] {p : Jet E F}
    (right : ∀ w, p.2 (s w) = w) :
    ∀ᶠ q in 𝓝 p, (q.2.comp s).IsInvertible := by
  let _ := FiniteDimensional.complete ℝ F
  have cont : ContDiffAt ℝ ∞ (fun q : Jet E F => q.2.comp s) p :=
    contDiff_snd.contDiffAt.clm_comp contDiffAt_const
  have one : IsUnit (p.2.comp s) := by
    rw [split_id right]
    exact isUnit_one
  have ev : ∀ᶠ q in 𝓝 p, IsUnit (q.2.comp s) :=
    cont.continuousAt (Units.isOpen.mem_nhds one)
  exact ev.mono fun _ h => from_unit _ h

theorem coeff_smooth [FiniteDimensional ℝ F] (t : E →L[ℝ] ℝ) (p : Jet E F)
    (inv : (p.2.comp s).IsInvertible) :
    ContDiffAt ℝ ∞ (fun q : Jet E F => multiplier t s q.2) p := by
  let _ := FiniteDimensional.complete ℝ F
  have h : ContDiffAt ℝ ∞ (fun q : Jet E F => q.2.comp s) p :=
    contDiff_snd.contDiffAt.clm_comp contDiffAt_const
  have h' : ContDiffAt ℝ ∞ (fun q : Jet E F => (q.2.comp s).inverse) p :=
    ContDiffAt.comp (g := (ContinuousLinearMap.inverse : (F →L[ℝ] F) → (F →L[ℝ] F))) p
      inv.contDiffAt_map_inverse h
  exact contDiffAt_const.clm_comp h'

theorem equations_smooth [FiniteDimensional ℝ F] (t : E →L[ℝ] ℝ) (J : H →L[ℝ] E)
    (p : Jet E F) (inv : (p.2.comp s).IsInvertible) :
    ContDiffAt ℝ ∞ (equations t s J) p := by
  have h : ContDiffAt ℝ ∞ (fun q : Jet E F => q.2.comp J) p :=
    contDiff_snd.contDiffAt.clm_comp contDiffAt_const
  exact contDiff_fst.contDiffAt.prodMk
    (contDiffAt_const.sub ((coeff_smooth t p inv).clm_comp h))

theorem at_center {p : Jet E F} (right : ∀ w, p.2 (s w) = w) :
    (p.2.comp s).IsInvertible := by
  rw [split_id right]
  exact from_unit _ isUnit_one

end OMA.S_mo_394440
end

noncomputable section
namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {A B : E →L[ℝ] F} {s : F →L[ℝ] E} {J : H →L[ℝ] E} {t : E →L[ℝ] ℝ}


theorem linearize [FiniteDimensional ℝ F] (p : Jet E F) (v : Jet E F)
    (t : E →L[ℝ] ℝ) (right : ∀ w, p.2 (s w) = w) (tan : Tangent p.2 J) :
    fderiv ℝ (equations t s J) p v = (v.1, -((t.comp s).comp (v.2.comp J))) := by
  have a := ((coeff_smooth t p (at_center right)).differentiableAt (by simp)).hasFDerivAt
  have b := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).clm_comp (hasFDerivAt_const J p)
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((a.clm_comp b).const_sub (t.comp J))
  unfold equations
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  simp [multiplier, split_id right, tan.2.1]

theorem one_value (nonzero : t ≠ 0) (right : ∀ w, A (s w) = w)
    (critical : ∀ v, A v = 0 → t v = 0) : ∃ a, t (s a) = 1 := by
  have ne : ∃ b, t b ≠ 0 := by
    by_contra fail
    exact nonzero (ContinuousLinearMap.ext fun b => not_not.mp fun h => fail ⟨b,h⟩)
  obtain ⟨b,hb⟩ := ne
  have h := factor right critical b
  exact ⟨(t b)⁻¹ • A b, by rw [map_smul, map_smul, ← h, smul_eq_mul, inv_mul_cancel₀ hb]⟩

/-- Any desired variation of the covector on the kernel is
obtained from a rank-one perturbation of the first derivative. -/
theorem submersion [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {p : Jet E F}
    (nonzero : t ≠ 0) (member : p ∈ locus t)
    (right : ∀ w, p.2 (s w) = w) (tan : Tangent p.2 J) :
    Function.Surjective (fderiv ℝ (equations t s J) p) := by
  obtain ⟨a, ha⟩ := one_value nonzero right member.2.2
  obtain ⟨r, hr⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional tan.1
  rintro ⟨v, u⟩
  refine ⟨(v, ((-u).comp r).smulRight a), ?_⟩
  rw [linearize _ _ _ right tan]
  refine Prod.ext ?_ ?_
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  change -(t (s ((-u (r (J w))) • a))) = u w
  rw [hr w, map_smul, map_smul, ha, smul_eq_mul, mul_one, neg_neg]

theorem define_at [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {p : Jet E F}
    (nonzero : t ≠ 0) (member : p ∈ locus t)
    (right : ∀ w, p.2 (s w) = w) (tan : Tangent p.2 J) :
    Defines (locus t) p (equations t s J) :=
  ⟨(near_inv right).mono fun q h =>
      ⟨equations_smooth t J q h, linear_chart right tan q h⟩, submersion nonzero member right tan⟩

theorem regular_locus [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (nonzero : t ≠ 0) :
    Regular (F := F) (locus t) := by
  intro p hp
  obtain ⟨s, hs⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hp.2.1
  let W := p.2.toLinearMap.ker
  have tan : Tangent p.2 W.subtypeL :=
    ⟨fun _ _ e => Subtype.ext e, fun u => u.property, fun v h => ⟨⟨v,h⟩,rfl⟩⟩
  exact ⟨_, _, _, inferInstance, _, define_at nonzero hp hs tan⟩

end OMA.S_mo_394440
end

noncomputable section
namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {A B : E →L[ℝ] F} {s : F →L[ℝ] E} {J : H →L[ℝ] E} {t : E →L[ℝ] ℝ}

variable {g : E → F} {e : H → E} {y : H} {x : E}


theorem d_first (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ g x :=
  hg.differentiableAt (by simp)

theorem d_second (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (fderiv ℝ g) x :=
  (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)

theorem nearby (hg : ContDiffAt ℝ 2 g x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z :=
  (hg.eventually (by simp)).mono fun _ h => d_first h

theorem d2_comp (hg : ContDiffAt ℝ 2 g (e y)) (he : ContDiffAt ℝ 2 e y) (a b : H) :
    fderiv ℝ (fderiv ℝ (g ∘ e)) y a b =
      fderiv ℝ g (e y) (fderiv ℝ (fderiv ℝ e) y a b) +
        fderiv ℝ (fderiv ℝ g) (e y) (fderiv ℝ e y a) (fderiv ℝ e y b) := by
  have rep : fderiv ℝ (g ∘ e) =ᶠ[𝓝 y]
      fun u => ((fderiv ℝ g ∘ e) u).comp (fderiv ℝ e u) := by
    have ev := he.continuousAt.eventually (nearby hg)
    exact (ev.and (nearby he)).mono fun z h => fderiv_comp z h.1 h.2
  have inn := (d_second hg).comp y (d_first he)
  rw [rep.fderiv_eq, fderiv_clm_comp (c := fderiv ℝ g ∘ e) inn (d_second he),
    fderiv_comp _ (d_second hg) (d_first he)]
  rfl

theorem d2_zero (hg : ContDiffAt ℝ 2 g (e y)) (sheet : Sheet g e y) (a b : H) :
    fderiv ℝ g (e y) (fderiv ℝ (fderiv ℝ e) y a b) +
      fderiv ℝ (fderiv ℝ g) (e y) (fderiv ℝ e y a) (fderiv ℝ e y b) = 0 := by
  have h : g ∘ e =ᶠ[𝓝 y] Function.const H (0 : F) := sheet.2.1
  rw [← d2_comp hg sheet.1, (h.fderiv (𝕜 := ℝ)).fderiv_eq, fderiv_const]
  simp

theorem clock_hessian (t : E →L[ℝ] ℝ) (he : ContDiffAt ℝ 2 e y) (a b : H) :
    fderiv ℝ (fderiv ℝ (t ∘ e)) y a b = t (fderiv ℝ (fderiv ℝ e) y a b) := by
  have h : fderiv ℝ (⇑t) = Function.const E t := funext fun _ => t.fderiv
  rw [d2_comp t.contDiff.contDiffAt he, h, fderiv_const]
  simp [Function.const]

theorem critical_jet (sheet : Sheet g e y) (sur : Function.Surjective (fderiv ℝ g (e y)))
    (crit : fderiv ℝ (t ∘ e) y = 0) : jet g (e y) ∈ locus t := by
  refine ⟨sheet.2.1.self_of_nhds, sur, ?_⟩
  intro v hv
  obtain ⟨z, rfl⟩ := sheet.2.2.2.2 v hv
  rw [fderiv_comp y t.differentiableAt (d_first sheet.1), t.fderiv] at crit
  exact DFunLike.congr_fun crit z

end OMA.S_mo_394440
end

noncomputable section
namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {A B : E →L[ℝ] F} {s : F →L[ℝ] E} {J : H →L[ℝ] E} {t : E →L[ℝ] ℝ}

variable {g : E → F} {e : H → E} {y : H} {x : E}


theorem jet_der (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (jet g) ((fderiv ℝ g x).prod (fderiv ℝ (fderiv ℝ g) x)) x :=
  (d_first hg).hasFDerivAt.prodMk (d_second hg).hasFDerivAt

theorem along [FiniteDimensional ℝ F] (t : E →L[ℝ] ℝ)
    (hg : ContDiffAt ℝ 2 g x) (right : ∀ w, fderiv ℝ g x (s w) = w)
    (tan : Tangent (fderiv ℝ g x) J) (v : E) :
    fderiv ℝ (equations t s J ∘ jet g) x v =
      (fderiv ℝ g x v, -((t.comp s).comp ((fderiv ℝ (fderiv ℝ g) x v).comp J))) := by
  have inv := at_center (p := jet g x) right
  have de := (equations_smooth t J _ inv).differentiableAt (by simp)
  rw [fderiv_comp _ de (jet_der hg).differentiableAt, (jet_der hg).fderiv,
    ContinuousLinearMap.comp_apply, linearize (jet g x) _ _ right tan]
  rfl

theorem hessian_block [FiniteDimensional ℝ F]
    (hg : ContDiffAt ℝ 2 g (e y)) (sheet : Sheet g e y)
    (right : ∀ w, fderiv ℝ g (e y) (s w) = w)
    (crit : fderiv ℝ (t ∘ e) y = 0) (u : H) :
    (fderiv ℝ (equations t s (fderiv ℝ e y) ∘ jet g) (e y) (fderiv ℝ e y u)).2 =
      fderiv ℝ (fderiv ℝ (t ∘ e)) y u := by
  have mem := critical_jet sheet (fun w => ⟨s w, right w⟩) crit
  rw [along _ hg right sheet.2.2]
  apply ContinuousLinearMap.ext
  intro v
  rw [clock_hessian _ sheet.1, factor right mem.2.2]
  have eq := eq_neg_of_add_eq_zero_left (d2_zero hg sheet u v)
  rw [eq, map_neg, map_neg]
  rfl

theorem dual_dimension [FiniteDimensional ℝ H] (f : H →L[ℝ] H →L[ℝ] ℝ) :
    Function.Surjective f ↔ Function.Injective f := by
  let e : (H →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (H →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have dim : Module.finrank ℝ H = Module.finrank ℝ (H →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := H)).symm.trans e.finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).symm

theorem block_surjective (D : E →L[ℝ] F × (H →L[ℝ] ℝ)) (Z : H →L[ℝ] H →L[ℝ] ℝ)
    (right : ∀ w, A (s w) = w) (tan : Tangent A J)
    (first : ∀ v, (D v).1 = A v) (second : ∀ u, (D (J u)).2 = Z u) :
    Function.Surjective D ↔ Function.Surjective Z := by
  constructor
  · intro sur a
    obtain ⟨v,hv⟩ := sur (0,a)
    have hv' : A v = 0 := (first v).symm.trans (congrArg Prod.fst hv)
    obtain ⟨u,rfl⟩ := tan.2.2 v hv'
    exact ⟨u,(second u).symm.trans (congrArg Prod.snd hv)⟩
  · rintro sur ⟨w,a⟩
    obtain ⟨u,hu⟩ := sur (a - (D (s w)).2)
    refine ⟨J u + s w, Prod.ext ?_ ?_⟩
    · rw [first, map_add, tan.2.1, right, zero_add]
    · rw [map_add, Prod.snd_add, second, hu, sub_add_cancel]

end OMA.S_mo_394440
end

noncomputable section
namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {A B : E →L[ℝ] F} {s : F →L[ℝ] E} {J : H →L[ℝ] E} {t : E →L[ℝ] ℝ}

variable {g : E → F} {e : H → E} {y : H} {x : E}


theorem morse_test [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    (nt : t ≠ 0) (hg : ContDiffAt ℝ 2 g (e y)) (sheet : Sheet g e y)
    (right : ∀ w, fderiv ℝ g (e y) (s w) = w)
    (crit : fderiv ℝ (t ∘ e) y = 0) :
    let R := equations t s (fderiv ℝ e y)
    jet g (e y) ∈ locus t ∧ Defines (locus t) (jet g (e y)) R ∧
       (Function.Surjective (fderiv ℝ (R ∘ jet g) (e y)) ↔ MorseAt (t ∘ e) y) := by
  have mem := critical_jet sheet (fun w => ⟨s w, right w⟩) crit
  refine ⟨mem, define_at nt mem right sheet.2.2, ?_⟩
  have equi := block_surjective (fderiv ℝ (equations t s (fderiv ℝ e y) ∘ jet g) (e y))
    (fderiv ℝ (fderiv ℝ (t ∘ e)) y) right sheet.2.2
    (fun v => congrArg Prod.fst (along t hg right sheet.2.2 v))
    (hessian_block hg sheet right crit)
  exact equi.trans ((dual_dimension _).trans ⟨fun inj _ => inj, fun m => m crit⟩)

theorem zero_chart (p : Jet E F) :
    Defines {q : Jet E F | q.1 = 0} p Prod.fst := by
  refine ⟨Eventually.of_forall fun q => ⟨contDiff_fst.contDiffAt, Iff.rfl⟩, ?_⟩
  rw [fderiv_fst]
  exact fun a => ⟨(a,0), rfl⟩

theorem generic [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (nt : t ≠ 0)
    {T : Type} [TopologicalSpace T] (family : T → E → F) (U : T → Set E)
    (sm : ∀ a, ∀ x ∈ U a, ContDiffAt ℝ 2 (family a) x) (thom : Thom family U) :
    ∀ᶠ a in residual T, Good t (family a) (U a) := by
  have zs : Regular {q : Jet E F | q.1 = 0} :=
    fun p _ => ⟨F, _, _, inferInstance, _, zero_chart p⟩
  apply ((thom _ zs).and (thom _ (regular_locus nt))).mono
  intro a h
  have sur : ∀ x ∈ U a, family a x = 0 → Function.Surjective (fderiv ℝ (family a) x) :=
    fun x hx z => h.1 x hx z F Prod.fst (zero_chart _)
  refine ⟨h.2, sur, ?_⟩
  intro V _ _ _ e y hy sheet crit
  obtain ⟨s, hs⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
    (sur _ hy sheet.2.1.self_of_nhds)
  obtain ⟨mem, chart, eqv⟩ := morse_test nt (sm a _ hy) sheet hs crit
  exact (eqv.mp (h.2 _ hy mem _ _ chart)) crit

end OMA.S_mo_394440
end

open OMA.S_mo_394440
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_394440.main := by
  intro E F _ _ _ _ _ _ t nt
  refine ⟨regular_locus nt, ?_, ?_⟩
  · intro H _ _ _ g e y s hg sheet right crit
    exact morse_test nt hg sheet right crit
  · intro T _ g U sm thom
    exact generic nt g U sm thom
