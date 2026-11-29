import BSDCongruentPrimeFamily

/-! Explicit Kummer orbit bounds for registered dyadic Tate–Shafarevich classes.
The geometric halving and cohomology API come from the source packet
BSDCongruentPrimeFamily, including the merged two-descent proof. The imported
module is support/BSDCongruentPrimeFamily.lean in kaleidoKurt/open-math-agents,
commit de0b83ccad5f2ae223ac490cd12dbac091baa84c. -/

namespace BSDQuantitativeOrbit
open WeierstrassCurve BSDResearch BSDResearch.TwoDescent BSDResearch.ShaBridge
open BSDFiniteSelmer TopRep ContinuousCohomology CategoryTheory
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

private theorem two_card (E : Affine ℚ) [E.IsElliptic] :
    Nat.card (torsion 2 (geom E)) ≤ 4 := by
  let W : Affine (AlgebraicClosure ℚ) := E⁄(AlgebraicClosure ℚ)
  have h2 : (2 : AlgebraicClosure ℚ) ≠ 0 := two_ne_zero_of_algebra ℚ
  obtain ⟨a, b, c, roots⟩ := exists_twoDivRoots E (A := AlgebraicClosure ℚ) h2
  let fiber (t : AlgebraicClosure ℚ) : Set W.Point :=
    {P | ∃ y h, P = Affine.Point.some t y h ∧ 2 * y + W.a₁ * t + W.a₃ = 0}
  have single (t) : (fiber t).Subsingleton := by
    rintro _ ⟨y,h,rfl,hy⟩ _ ⟨y',h',rfl,hy'⟩
    exact two_torsion_eq_of_x h2 hy hy'
  let T : Set W.Point := {P | 2 • P = 0}
  have incl : T ⊆ {0} ∪ ((fiber a ∪ fiber b) ∪ fiber c) := by
    intro P hP
    rcases two_torsion_cases roots h2 P hP with rfl | ⟨x,y,h,rfl,hx,hy⟩
    · exact Or.inl rfl
    · rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl ⟨y,h,rfl,hy⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨y,h,rfl,hy⟩))
      · exact Or.inr (Or.inr ⟨y,h,rfl,hy⟩)
  have upper := Set.ncard_le_ncard incl ((Set.finite_singleton _).union
    (((single a).finite.union (single b).finite).union (single c).finite))
  change T.ncard ≤ 4
  have h0 := Set.ncard_union_le ({0} : Set W.Point) ((fiber a ∪ fiber b) ∪ fiber c)
  have hab := Set.ncard_union_le (fiber a) (fiber b)
  have habc := Set.ncard_union_le (fiber a ∪ fiber b) (fiber c)
  simp only [Set.ncard_singleton] at h0
  have ha : (fiber a).ncard ≤ 1 := (Set.ncard_le_one (single a).finite).mpr (fun _ hx _ hy ↦ (single a) hx hy)
  have hb : (fiber b).ncard ≤ 1 := (Set.ncard_le_one (single b).finite).mpr (fun _ hx _ hy ↦ (single b) hx hy)
  have hc : (fiber c).ncard ≤ 1 := (Set.ncard_le_one (single c).finite).mpr (fun _ hx _ hy ↦ (single c) hx hy)
  omega

private theorem power_layer (A : Type*) [AddCommGroup A]
    (surj : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
    (e : ℕ) : Nat.card (torsion (2^e) A) = Nat.card (torsion 2 A) ^ e := by
  classical
  induction e with
  | zero =>
    have eqn : torsion (2^0) A = ⊥ := by ext x; change 2 ^ 0 • x = 0 ↔ x = 0; simp
    rw [eqn]; simp
  | succ e ih =>
    let half (x : A) : A := (surj x).choose
    have dbl (x : A) : 2 • half x = x := (surj x).choose_spec
    let d (x : torsion (2^(e+1)) A) : torsion (2^e) A := ⟨2 • x.val, by
      change 2 ^ e • 2 • x.val = 0
      rw [← mul_smul, ← pow_succ]; exact x.property⟩
    let residue (x : torsion (2^(e+1)) A) : torsion 2 A := ⟨x.val - half (d x).val, by
      change 2 • (x.val - half (d x).val) = 0
      rw [nsmul_sub, dbl]; exact sub_self _⟩
    let lift (y : torsion (2^e) A × torsion 2 A) : torsion (2^(e+1)) A :=
      ⟨half y.1.val + y.2.val, by
        change 2^(e+1) • (half y.1.val + y.2.val) = 0
        rw [pow_succ, mul_smul, nsmul_add, dbl, (show 2 • y.2.val = 0 from y.2.property), add_zero]
        exact y.1.property⟩
    have recover (y : torsion (2^e) A × torsion 2 A) : (d (lift y)).val = y.1.val := by
      change 2 • (half y.1.val + y.2.val) = y.1.val
      rw [nsmul_add, dbl, (show 2 • y.2.val = 0 from y.2.property), add_zero]
    let bij : torsion (2^(e+1)) A ≃ torsion (2^e) A × torsion 2 A := {
      toFun := fun x ↦ (d x, residue x)
      invFun := lift
      left_inv := fun x ↦ Subtype.ext (show half (d x).val + (x.val - half (d x).val) = x.val by abel)
      right_inv := fun y ↦ Prod.ext (Subtype.ext (recover y)) (Subtype.ext (by
        change (half y.1.val + y.2.val) - half (d (lift y)).val = y.2.val
        rw [recover]; abel)) }
    rw [Nat.card_congr bij, Nat.card_prod, ih, pow_succ]

/-- The geometric 2^e-torsion has cardinality at most 4^e. -/
theorem geom_card (E : Affine ℚ) [E.IsElliptic] (e : ℕ) :
    Nat.card (torsion (2^e) (geom E)) ≤ 4^e := by
  rw [power_layer _ (geometric_two E).1]
  exact Nat.pow_le_pow_left (two_card E) e

private theorem principal_cycle (E : Affine ℚ) (a : E.galoisRepresentation) :
    ∃ b : Z1 E, cls E b = 0 ∧
      ∀ g, coc E b g = E.galoisRepresentation.ρ g a - a := by
  let X := E.galoisRepresentation
  let G := Field.absoluteGaloisGroup ℚ
  have loc : IsLocallyConstant (fun g : G ↦ X.ρ g a) := geometricOrbit_locallyConstant (E := E) a
  let f : C(G, X) := ⟨fun g ↦ X.ρ g a, loc.continuous⟩
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ x a
    have h : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [h, mul_inv_cancel_left]
  let c : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  refine ⟨(homogeneousCochains X).toCycles 0 1 c, homologyπ_toCycles _ 0 _, ?_⟩
  intro g
  change ((homogeneousCochains X).iCycles 1 ((homogeneousCochains X).toCycles 0 1 c)).1 1 g = _
  rw [iCycles_toCycles _ 0 c, d₀_apply]
  change X.ρ g a - X.ρ 1 a = _
  rw [map_one]; rfl

/-- Every registered class killed by 2^e admits a representative taking at most 4^e values. -/
theorem representative_bound (E : Affine ℚ) [E.IsElliptic] (e : ℕ)
    (x : E.tateShafarevich) (hx : (2^e : ℕ) • x = 0) :
    ∃ z : Z1 E, cls E z = x.val ∧ 0 < Nat.card (Set.range (coc E z)) ∧
      Nat.card (Set.range (coc E z)) ≤ 4^e := by
  obtain ⟨z, hz⟩ := π_surjective E x.val
  have hz0 : cls E ((2^e : ℕ) • z) = 0 := by
    rw [cls_nsmul, hz]; exact congrArg Subtype.val hx
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ hz0
  obtain ⟨u, hu⟩ := geometric_dyadic E e a
  let v : E.galoisRepresentation := u
  have hv : (2^e : ℕ) • v = a := hu
  obtain ⟨b, hb, hval⟩ := principal_cycle E v
  refine ⟨z-b, by rw [cls_sub, hz, hb, sub_zero], ?_⟩
  have killed (g : Field.absoluteGaloisGroup ℚ) : (2^e : ℕ) • coc E (z-b) g = 0 := by
    change (2^e : ℕ) • inhom E.galoisRepresentation (z-b) g = 0
    rw [inhom_sub, nsmul_sub]
    have h := ha g
    rw [inhom_nsmul] at h
    apply sub_eq_zero.mpr
    calc
      (2^e : ℕ) • inhom E.galoisRepresentation z g = E.galoisRepresentation.ρ g a - a := h
      _ = (2^e : ℕ) • (E.galoisRepresentation.ρ g v - v) := by
        rw [nsmul_sub, ← map_nsmul, hv]
      _ = (2^e : ℕ) • inhom E.galoisRepresentation b g :=
        congrArg (fun t : E.galoisRepresentation ↦ (2^e : ℕ) • t) (hval g).symm
  have huFin : Finite (torsion (2^e) (geom E)) := by
    apply Nat.finite_of_card_ne_zero
    rw [power_layer _ (geometric_two E).1]
    have := (geometric_two E).2
    exact pow_ne_zero _ Nat.card_pos.ne'
  let embed (r : Set.range (coc E (z-b))) : torsion (2^e) (geom E) :=
    ⟨r.val, by obtain ⟨g,hg⟩ := r.property; exact hg ▸ killed g⟩
  have inj : Function.Injective embed := fun _ _ h ↦ Subtype.ext (congrArg (fun y : torsion (2^e) (geom E) ↦ y.val) h)
  have : Finite (Set.range (coc E (z-b))) := Finite.of_injective embed inj
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective embed inj).trans (geom_card E e)⟩

/-- An exponent bound on the indicated Sha layer supplies an explicit witness for
the registered majority statement. Every class at level 2^(2e+1) qualifies. -/
theorem whole_layer (E : Affine ℚ) [E.IsElliptic] (e : ℕ)
    (bounded : ∀ x : E.tateShafarevich, (2 ^ (2*e+1) : ℕ) • x = 0 → (2^e : ℕ) • x = 0) :
    ∃ S : Finset {x : E.tateShafarevich // (2 ^ (2*e+1) : ℕ) • x = 0},
      (∀ x, x ∈ S) ∧
      Nat.card {x : E.tateShafarevich // (2 ^ (2*e+1) : ℕ) • x = 0} < 2 * S.card ∧
      ∀ x ∈ S, ∃ z : Z1 E, cls E z = x.val.val ∧
        ¬2 ^ (2*e+1) ∣ Nat.card (Set.range (coc E z)) := by
  classical
  let j := 2*e+1
  let T := {x : E.tateShafarevich // (2^j : ℕ) • x = 0}
  have : Finite (selmer E (2^j)) := finite_selmer_dyadic E j
  have : Finite T := Finite.of_surjective _ (projection_surjective E (2^j) (geometric_dyadic E j))
  let : Fintype T := Fintype.ofFinite _
  have : Nonempty T := ⟨⟨0, by simp⟩⟩
  refine ⟨(Finset.univ : Finset T), fun _ ↦ Finset.mem_univ _, ?_, ?_⟩
  · change Nat.card T < 2 * (Finset.univ : Finset T).card
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
    have := Fintype.card_pos (α := T)
    omega
  · intro x _
    obtain ⟨z,hz,hp,hu⟩ := representative_bound E e x.val (bounded _ x.property)
    refine ⟨z, hz, fun divides ↦ ?_⟩
    have strict : 4^e < (2 : ℕ)^(2*e+1) := by
      calc
        4^e = (2 : ℕ)^(2*e) := by rw [pow_mul]; norm_num
        _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
    exact (not_le_of_gt (lt_of_le_of_lt hu strict)) (Nat.le_of_dvd hp divides)

#print axioms whole_layer
#print axioms geom_card
#print axioms representative_bound
end BSDQuantitativeOrbit
