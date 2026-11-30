import QuadraticHasseCount

/-! Count fixed and anti-fixed points under an arbitrary Frobenius power.
The coordinate fiber decomposition follows @perturbedmuffin, notes 541532,
541595, 542092, as incorporated in QuadraticHasseCount (commit 3d6b6c02d6).
The polynomial root bound does not require constructing its fixed subfield. -/
namespace PowerFibres
open WeierstrassCurve BSDQuadraticFibre
private theorem card_points_add_one {K : Type*} [Field K] [IsAlgClosed K]
    (W : Affine K) [W.IsElliptic] (X : K → Prop) [Finite {x : K // X x}]
    (p : W.Point → Prop) (p0 : p .zero) (R : K → K → Prop)
    (hxy : ∀ x y, (∃ h : W.Equation x y, p (.mk h)) ↔ X x ∧ W.Equation x y ∧ R x y) :
    Nat.card {P : W.Point // p P} =
      Nat.card (Σ x : {x : K // X x}, {y : K // W.Equation x y ∧ R x y}) + 1 := by
  let A := Σ x : {x : K // X x}, {y : K // W.Equation x y ∧ R x y}
  let e : {xy : K × K // X xy.1 ∧ W.Equation xy.1 xy.2 ∧ R xy.1 xy.2} ≃ A :=
    { toFun := fun xy => ⟨⟨xy.1.1, xy.2.1⟩, ⟨xy.1.2, xy.2.2⟩⟩
      invFun := fun xy => ⟨⟨xy.1, xy.2⟩, xy.1.2, xy.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f := (W.pointEquivSubtype p0).trans
    ((Equiv.subtypeEquiv (Equiv.refl (K × K)) fun xy => hxy xy.1 xy.2).trans e).optionCongr
  have (x : {x : K // X x}) : Finite {y : K // W.Equation x y ∧ R x y} := by
    obtain ⟨y, hy⟩ := equation_exists W x
    have hs : {z : K | W.Equation x z ∧ R x z}.Finite := by
      apply ((Set.finite_singleton (W.negY x y)).insert y).subset
      intro z hz
      exact (Set.mem_insert_iff ..).2 ((W.Y_eq_of_X_eq hz.1 hy rfl).imp_right Set.mem_singleton_iff.2)
    exact hs
  let _ : Finite A := inferInstanceAs (Finite (Σ x : {x : K // X x}, {y : K // W.Equation x y ∧ R x y}))
  exact (Nat.card_congr f).trans Finite.card_option
open WeierstrassCurve.Affine in
set_option maxHeartbeats 1200000 in
theorem power_fixed_anti_bound {F K : Type*} [Field F] [Fintype F] [Field K] [IsAlgClosed K]
    [DecidableEq K] [Algebra F K] (E : Affine F) [E.IsElliptic] (σ : K ≃ₐ[F] K)
    (Q : ℕ) (hQ : 1 < Q) (power : ∀ x : K, σ x = x^Q) :
    Nat.card {P : (E.baseChange K).Point // Point.map (W' := E) σ.toAlgHom P = P} +
      Nat.card {P : (E.baseChange K).Point // Point.map (W' := E) σ.toAlgHom P = -P} ≤
      2 * (Q + 1) := by
  classical
  let W := E.baseChange K
  let f := Point.map (W' := E) σ.toAlgHom
  let : W.IsElliptic := by
    change (E.map (algebraMap F K)).IsElliptic
    infer_instance
  let X := {x : K // σ x = x}
  let p : Polynomial K := Polynomial.X^Q - Polynomial.X
  have hd : p.natDegree = Q := by
    have hl : (Polynomial.X : Polynomial K).natDegree < ((Polynomial.X : Polynomial K)^Q).natDegree := by simpa using hQ
    simp [p, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hl]
  have hp : p ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hd; omega
  let t : X → ↥p.roots.toFinset := fun x => ⟨x.1, by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    have hx : x.1^Q = x.1 := (power x).symm.trans x.2
    simp [Polynomial.IsRoot,p,hx]⟩
  have inj : Function.Injective t := fun _ _ e => Subtype.ext (congrArg (fun z : ↥p.roots.toFinset => (z:K)) e)
  let _ : Finite X := Finite.of_injective t inj
  let _ : Fintype X := Fintype.ofFinite X
  have bound : Fintype.card X ≤ Q := calc
    _ ≤ Fintype.card ↥p.roots.toFinset := Fintype.card_le_of_injective t inj
    _ ≤ p.natDegree := by simpa using (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
    _ = Q := hd
  have fixed := card_points_add_one W (fun x => σ x = x) (fun P => f P = P) (map_zero f)
    (fun _ y => σ y = y) (by
      intro x y
      constructor
      · rintro ⟨h, hh⟩
        have hc : σ x = x ∧ σ y = y := Point.some.injEq .. |>.mp hh
        exact ⟨hc.1, h, hc.2⟩
      · rintro ⟨hx, h, hy⟩
        exact ⟨h, Point.some.injEq .. |>.mpr ⟨hx, hy⟩⟩)
  have anti := card_points_add_one W (fun x => σ x = x) (fun P => f P = -P)
    (by change f 0 = -(0 : W.Point); rw [map_zero, neg_zero])
    (fun x y => σ y = W.negY x y) (by
      intro x y
      constructor
      · rintro ⟨h, hh⟩
        have hc : σ x = x ∧ σ y = W.negY x y := Point.some.injEq .. |>.mp hh
        exact ⟨hc.1, h, hc.2⟩
      · rintro ⟨hx, h, hy⟩
        exact ⟨h, Point.some.injEq .. |>.mpr ⟨hx, hy⟩⟩)
  have hW : W.map σ.toRingEquiv.toRingHom = W := E.map_baseChange σ.toAlgHom
  have hsum := affine_count W σ.toRingEquiv hW
  change Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = y}) +
    Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = W.negY x y}) = 2 * Fintype.card X at hsum
  change Nat.card {P : W.Point // f P = P} + Nat.card {P : W.Point // f P = -P} ≤
    2 * (Q + 1)
  rw [fixed, anti]
  change Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = y}) + 1 +
    (Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = W.negY x y}) + 1) ≤ _
  omega

#print axioms power_fixed_anti_bound
end PowerFibres
