import BSDOddSquarefreeGammaZero

/-! Quadratic point counts over finite fields of size at least six, using
only the Hasse bound, the finite-group index, and the two Frobenius eigensets.

The fixed-coordinate and fixed/anti-fixed fiber lemmas below are from
@perturbedmuffin, desk notes 541532, 541595 and 542092. The Frobenius descent,
kernel equivalence and factorization are adapted from @theopavlove, desk
notes 540011, 540020 and 540030. The division and Hasse argument replaces
the geometric surjectivity hypothesis in the resulting point-count formula.
-/
namespace BSDQuadraticFibre

open WeierstrassCurve

/-- A monic Weierstrass fibre over an involution-fixed abscissa contributes
two to the sum of its fixed and anti-fixed ordinate counts. -/
theorem fibre_count {K : Type*} [Field K] (W : Affine K) (x : K)
    (σ : K → K) (hinj : Function.Injective σ)
    (hs : ∀ y, W.Equation x y → W.Equation x (σ y))
    (hroot : ∃ y, W.Equation x y) :
    {y : K | W.Equation x y ∧ σ y = y}.ncard +
      {y : K | W.Equation x y ∧ σ y = W.negY x y}.ncard = 2 := by
  classical
  obtain ⟨y, hy⟩ := hroot
  let v := W.negY x y
  have hv : W.Equation x v := (W.equation_neg x y).2 hy
  have hneg : W.negY x v = y := W.negY_negY x y
  have roots (z : K) : W.Equation x z ↔ z = y ∨ z = v := by
    refine ⟨fun hz => W.Y_eq_of_X_eq hz hy rfl, ?_⟩
    rintro (rfl | rfl)
    · exact hy
    · exact hv
  obtain hsame | hdiff := eq_or_ne y v
  · have hsingle (z : K) : W.Equation x z ↔ z = y := by
      rw [roots, ← hsame, or_self]
    have hfix : σ y = y := (hsingle _).1 (hs y hy)
    have h₁ : {z : K | W.Equation x z ∧ σ z = z} = {y} := by
      ext z
      simp [hsingle, and_iff_left_iff_imp]
      rintro rfl
      exact hfix
    have h₂ : {z : K | W.Equation x z ∧ σ z = W.negY x z} = {y} := by
      ext z
      simp [hsingle, and_iff_left_iff_imp]
      rintro rfl
      exact hfix.trans hsame
    rw [h₁, h₂, Set.ncard_singleton]
  · obtain hfix | hswap := (roots _).1 (hs y hy)
    · have hfix' : σ v = v := ((roots _).1 (hs v hv)).resolve_left fun h =>
        hdiff (hinj (hfix.trans h.symm))
      have h₁ : {z : K | W.Equation x z ∧ σ z = z} = {y, v} := by
        ext z
        simp only [Set.mem_ofPred_eq, roots, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hz => ⟨hz, by rcases hz with rfl | rfl <;> assumption⟩⟩
      have h₂ : {z : K | W.Equation x z ∧ σ z = W.negY x z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, roots, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, hc⟩
        · exact hdiff (hfix.symm.trans hc)
        · exact hdiff ((hfix'.symm.trans hc).trans hneg).symm
      rw [h₁, h₂, Set.ncard_pair hdiff, Set.ncard_empty]
    · have hswap' : σ v = y := ((roots _).1 (hs v hv)).resolve_right fun h =>
        hdiff (hinj (hswap.trans h.symm))
      have h₁ : {z : K | W.Equation x z ∧ σ z = z} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, roots, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, hc⟩
        · exact hdiff (hc.symm.trans hswap)
        · exact hdiff (hswap'.symm.trans hc)
      have h₂ : {z : K | W.Equation x z ∧ σ z = W.negY x z} = {y, v} := by
        ext z
        simp only [Set.mem_ofPred_eq, roots, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
        rcases hz with rfl | rfl
        · exact hswap
        · exact hswap'.trans hneg.symm
      rw [h₁, h₂, Set.ncard_empty, Set.ncard_pair hdiff, zero_add]


open Polynomial in
theorem equation_exists {K : Type*} [Field K] [IsAlgClosed K] (W : Affine K) (x : K) :
    ∃ y, W.Equation x y := by
  let p : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hc : p.coeff 2 = 1 := by
    simp only [p, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hd : p.degree ≠ 0 := by
    intro he
    have hz : p.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [he]; decide)
    exact one_ne_zero (hc.symm.trans hz)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hd
  refine ⟨y, (W.equation_iff' x y).2 ?_⟩
  simpa [IsRoot, p, add_mul, add_assoc] using hy

set_option maxHeartbeats 800000 in
theorem affine_count {K : Type*} [Field K] [IsAlgClosed K] (W : Affine K)
    (σ : K ≃+* K) (hW : W.map σ.toRingHom = W) [Fintype {x : K // σ x = x}] :
    Nat.card (Σ x : {x : K // σ x = x}, {y : K // W.Equation x y ∧ σ y = y}) +
    Nat.card (Σ x : {x : K // σ x = x}, {y : K // W.Equation x y ∧ σ y = W.negY x y}) =
    2 * Fintype.card {x : K // σ x = x} := by
  classical
  let X := {x : K // σ x = x}
  have hfinite (x : K) : {y : K | W.Equation x y}.Finite := by
    obtain ⟨y, hy⟩ := equation_exists W x
    apply ((Set.finite_singleton (W.negY x y)).insert y).subset
    intro z hz
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using W.Y_eq_of_X_eq hz hy rfl
  have count (P : X → K → Prop) :
      Nat.card (Σ x : X, {y : K // W.Equation x y ∧ P x y}) =
        ∑ x : X, {y : K | W.Equation x y ∧ P x y}.ncard := by
    let (x : X) : Fintype {y : K // W.Equation x y ∧ P x y} :=
      ((hfinite x).subset (fun _ h => h.1)).fintype
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro x _
    exact Nat.card_eq_fintype_card.symm
  rw [count (fun _ y => σ y = y), count (fun x y => σ y = W.negY x y), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : X, (2 : ℕ) := Finset.sum_congr rfl fun x _ => by
      refine fibre_count W x σ σ.injective (fun y hy => ?_) (equation_exists W x)
      have hm := WeierstrassCurve.Affine.Equation.map σ.toRingHom hy
      change (W.map σ.toRingHom).Equation (σ x) (σ y) at hm
      rw [hW, x.property] at hm
      exact hm
    _ = _ := by simp [Nat.mul_comm, X]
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
theorem fixed_anti_count {F K : Type*} [Field F] [Fintype F] [Field K] [IsAlgClosed K]
    [DecidableEq K] [Algebra F K] (E : Affine F) [E.IsElliptic] (σ : K ≃ₐ[F] K)
    (hσ : ∀ x : K, σ x = x ↔ ∃ a : F, algebraMap F K a = x) :
    Nat.card {P : (E.baseChange K).Point // Point.map (W' := E) σ.toAlgHom P = P} +
      Nat.card {P : (E.baseChange K).Point // Point.map (W' := E) σ.toAlgHom P = -P} =
      2 * (Fintype.card F + 1) := by
  let W := E.baseChange K
  let f := Point.map (W' := E) σ.toAlgHom
  let : W.IsElliptic := by
    change (E.map (algebraMap F K)).IsElliptic
    infer_instance
  let X := {x : K // σ x = x}
  let ex : F ≃ X := Equiv.ofBijective (fun a : F => ⟨algebraMap F K a, (hσ _).2 ⟨a, rfl⟩⟩)
    ⟨fun a b h => (algebraMap F K).injective (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := (hσ x).1 x.2
      exact ⟨a, Subtype.ext ha⟩⟩
  let : Fintype X := Fintype.ofEquiv F ex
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
  rw [Fintype.card_congr ex]
  change Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = y}) +
    Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = W.negY x y}) = 2 * Fintype.card X at hsum
  change Nat.card {P : W.Point // f P = P} + Nat.card {P : W.Point // f P = -P} =
    2 * (Fintype.card X + 1)
  rw [fixed, anti]
  change Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = y}) + 1 +
    (Nat.card (Σ x : X, {y : K // W.Equation x y ∧ σ y = W.negY x y}) + 1) = _
  omega
end BSDQuadraticFibre

namespace QuadraticHasseCount
lemma card_ker_comp_dvd {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ B) (g : B →+ C) :
    Nat.card (g.comp f).ker ∣ Nat.card f.ker * Nat.card g.ker := by
  let h : (g.comp f).ker →+ g.ker :=
    (f.comp (g.comp f).ker.subtype).codRestrict _ fun x ↦ x.2
  let e : h.ker ≃ f.ker :=
    { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.2)⟩
      invFun := fun x ↦ ⟨⟨x.1, by
        change g (f x.1) = 0
        rw [(show f x.1 = 0 from x.2), map_zero]⟩,
        AddMonoidHom.mem_ker.mpr (Subtype.ext x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = h.ker.index * Nat.card h.ker := (AddSubgroup.index_mul_card _).symm
    _ = Nat.card h.range * Nat.card f.ker := by rw [AddSubgroup.index_ker,Nat.card_congr e]
    _ ∣ Nat.card f.ker * Nat.card g.ker := by
      rw [mul_comm (Nat.card f.ker)]
      obtain ⟨k,hk⟩ := h.range.card_addSubgroup_dvd_card
      exact ⟨k,by rw [hk]; ac_rfl⟩

section Group

variable {A : Type*} [AddCommGroup A] (F : A →+ A)

lemma square_sub_id_factored :
    (F - AddMonoidHom.id A).comp (F + AddMonoidHom.id A) = F.comp F - AddMonoidHom.id A := by
  ext x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.add_apply,
    AddMonoidHom.id_apply, map_add]
  abel


lemma fixed_square_card_dvd :
    Nat.card {x : A // F (F x) = x} ∣
      Nat.card {x : A // F x = -x} * Nat.card {x : A // F x = x} := by
  change Nat.card ↥{x : A | F (F x) = x} ∣
    Nat.card ↥{x : A | F x = -x} * Nat.card ↥{x : A | F x = x}
  rw [← show ((F.comp F - AddMonoidHom.id A).ker : Set A) = {x | F (F x) = x} by
      ext x; simp [AddMonoidHom.mem_ker, sub_eq_zero],
    ← square_sub_id_factored]
  change Nat.card ((F - AddMonoidHom.id A).comp (F + AddMonoidHom.id A)).ker ∣ _
  apply (card_ker_comp_dvd _ _).trans
  apply dvd_of_eq
  change Nat.card ↥((F + AddMonoidHom.id A).ker : Set A) *
    Nat.card ↥((F - AddMonoidHom.id A).ker : Set A) = _
  rw [show ((F + AddMonoidHom.id A).ker : Set A) = {x | F x = -x} by
      ext x; simp [AddMonoidHom.mem_ker, add_eq_zero_iff_eq_neg],
    show ((F - AddMonoidHom.id A).ker : Set A) = {x | F x = x} by
      ext x; simp [AddMonoidHom.mem_ker, sub_eq_zero]]

end Group
open Polynomial WeierstrassCurve

section FrobFixed

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

lemma frobenius_fixed_iff {x : K} : FiniteField.frobeniusAlgHom F K x = x ↔
    ∃ a : F, algebraMap F K a = x := by
  classical
  let q := Fintype.card F
  let p : K[X] := X ^ q - X
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hd : p.natDegree = q := by
    have hl : (X : K[X]).natDegree < ((X : K[X]) ^ q).natDegree := by simpa using hq
    simp [p, natDegree_sub_eq_left_of_natDegree_lt hl]
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hd
    omega
  let T := p.roots.toFinset
  let S := Finset.univ.image (algebraMap F K)
  have hx (y : K) : y ∈ T ↔ FiniteField.frobeniusAlgHom F K y = y := by
    change y ∈ p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, mem_roots hp]
    simp [IsRoot, p, q, sub_eq_zero]
  have hs : S ⊆ T := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hx _).mpr ((FiniteField.frobeniusAlgHom F K).commutes a)
  have hc : T.card ≤ S.card := by
    calc
      T.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' p
      _ = S.card := by
        rw [hd, Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
  rw [← hx, ← Finset.eq_of_subset_of_card_le hs hc]
  simp [S]

lemma card_frobenius_fixed [DecidableEq F] [DecidableEq K] (E : Affine F) :
    Nat.card E.Point =
      Nat.card {P : (E.baseChange K).Point //
        Affine.Point.map (W' := E) (FiniteField.frobeniusAlgHom F K) P = P} := by
  let e : (E.baseChange F).Point → {P : (E.baseChange K).Point //
      Affine.Point.map (W' := E) (FiniteField.frobeniusAlgHom F K) P = P} :=
    fun P ↦ ⟨Affine.Point.baseChange F K P, Affine.Point.map_baseChange _ _⟩
  refine Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)
  · intro a b hab
    exact Affine.Point.map_injective _ (congrArg Subtype.val hab)
  · rintro ⟨(_ | ⟨x, y, h⟩), H⟩
    · exact ⟨0, rfl⟩
    · rw [Affine.Point.map_some, Affine.Point.some.injEq] at H
      obtain ⟨a, rfl⟩ := frobenius_fixed_iff.mp H.1
      obtain ⟨b, rfl⟩ := frobenius_fixed_iff.mp H.2
      have h' := (E.baseChange_nonsingular (Algebra.ofId F K).injective a b).mp h
      exact ⟨Affine.Point.some a b h', rfl⟩


end FrobFixed

section FiniteField

open WeierstrassCurve WeierstrassCurve.Affine

variable {F L C : Type*} [Field F] [Fintype F] [Field L] [Fintype L] [Field C]
  [Algebra F L] [Algebra L C] [Algebra F C] [IsScalarTower F L C]
  [DecidableEq F] [DecidableEq L] [DecidableEq C]

omit [Fintype F] [Fintype L] [DecidableEq F] in
lemma card_fixed_points_of_image (E : Affine F) (φ : C →ₐ[F] C)
    (hφ : ∀ x : C, φ x = x ↔ ∃ a : L, algebraMap L C a = x) :
    Nat.card (E.baseChange L).Point =
      Nat.card {P : (E.baseChange C).Point // Point.map (W' := E) φ P = P} := by
  let i := Point.baseChange (W' := E) L C
  let t : (E.baseChange L).Point → {P : (E.baseChange C).Point // Point.map (W' := E) φ P = P} :=
    fun P ↦ ⟨i P, by
      cases P with
      | zero => rfl
      | some a b hab =>
        exact Point.some.injEq _ _ _ _ _ _ |>.mpr
          ⟨(hφ _).mpr ⟨a,rfl⟩, (hφ _).mpr ⟨b,rfl⟩⟩⟩
  refine Nat.card_congr (Equiv.ofBijective t ⟨?_, ?_⟩)
  · intro a b h
    exact Point.map_injective (Algebra.ofId L C) (congrArg Subtype.val h)
  · rintro ⟨(_ | ⟨x,y,h⟩), H⟩
    · exact ⟨0, rfl⟩
    · rw [Point.map_some, Point.some.injEq] at H
      obtain ⟨a, rfl⟩ := (hφ _).mp H.1
      obtain ⟨b, rfl⟩ := (hφ _).mp H.2
      exact ⟨Point.some a b ((E.baseChange_nonsingular (Algebra.ofId L C).injective ..).mp h), rfl⟩

lemma quadratic_card_dvd (E : Affine F) (hdeg : Module.finrank F L = 2) :
    Nat.card (E.baseChange L).Point ∣ Nat.card E.Point * Nat.card
      {P : (E.baseChange C).Point // Point.map (W' := E) (FiniteField.frobeniusAlgHom F C) P = -P} := by
  let φ := FiniteField.frobeniusAlgHom F C
  let f := Point.map (W' := E) φ
  have hcard : Fintype.card L = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := L), hdeg]
  have hφ (x : C) : (φ.comp φ) x = FiniteField.frobeniusAlgHom L C x := by
    change (x ^ Fintype.card F) ^ Fintype.card F = x ^ Fintype.card L
    rw [hcard, ← pow_mul, pow_two]
  rw [card_fixed_points_of_image E (φ.comp φ) (fun x ↦ by rw [hφ]; exact frobenius_fixed_iff),
    card_frobenius_fixed (K := C) E]
  have e : {P : (E.baseChange C).Point | Point.map (W' := E) (φ.comp φ) P = P} =
      {P : (E.baseChange C).Point | f (f P) = P} := by
    ext P
    simp [f, Point.map_map]
  change Nat.card ↥{P : (E.baseChange C).Point | Point.map (W' := E) (φ.comp φ) P = P} ∣ _
  rw [e]
  exact (fixed_square_card_dvd f).trans (dvd_of_eq (mul_comm _ _))

end FiniteField

end QuadraticHasseCount

namespace QuadraticHasseCount
open WeierstrassCurve Affine

/-- A positive proper divisor is at most half its numerator. The Hasse
interval over the quadratic field excludes this value as soon as q ≥ 6. -/
private theorem force_product {q a b n : ℕ} (hq : 6 ≤ q) (ha : 0 < a)
    (hs : a+b=2*(q+1)) (hd : n ∣ a*b)
    (h₁ : ((q:ℤ)+1-a)^2 ≤ 4*q)
    (h₂ : ((q:ℤ)^2+1-n)^2 ≤ 4*(q:ℤ)^2) : n=a*b := by
  have hqz : (6:ℤ) ≤ q := by exact_mod_cast hq
  have hsz : (a:ℤ)+b=2*((q:ℤ)+1) := by exact_mod_cast hs
  have hn := le_of_sq_le_sq (b:=(2*(q:ℤ)))
    (by nlinarith only [h₂] : ((q:ℤ)^2+1-n)^2 ≤ (2*(q:ℤ))^2) (by positivity)
  have hb : b≠0 := by
    rintro rfl
    simp only [Nat.cast_zero,add_zero] at hsz
    rw [hsz] at h₁
    nlinarith [mul_nonneg (show 0≤(q:ℤ)-6 by linarith) (show 0≤(q:ℤ) by positivity)]
  apply Eq.symm
  apply Nat.eq_of_dvd_of_lt_two_mul (Nat.mul_ne_zero ha.ne' hb) hd
  have hprod : (a:ℤ)*b ≤ ((q:ℤ)+1)^2 := by
    rw [show (b:ℤ)=2*((q:ℤ)+1)-a by linarith]
    nlinarith [sq_nonneg ((a:ℤ)-(q+1:ℤ))]
  exact_mod_cast (show (a:ℤ)*b < 2*n by
    nlinarith [mul_nonneg (show 0≤(q:ℤ)-6 by linarith) (show 0≤(q:ℤ) by positivity)])

/-- The trace of Frobenius over a quadratic extension is t²−2q, for
every elliptic Weierstrass curve, in any characteristic, when q ≥ 6. -/
theorem quadratic_trace {F L : Type*} [Field F] [Fintype F] [Field L] [Fintype L]
    [Algebra F L] [DecidableEq F] [DecidableEq L] (E : Affine F) [E.IsElliptic]
    (hdeg : Module.finrank F L=2) (hq : 6 ≤ Fintype.card F) :
    (Fintype.card L:ℤ)+1-Nat.card (E.baseChange L).Point =
      ((Fintype.card F:ℤ)+1-Nat.card E.Point)^2-2*Fintype.card F := by
  classical
  let C := AlgebraicClosure L
  let : Algebra.IsAlgebraic F C := Algebra.IsAlgebraic.trans F L C
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F C
  let φ := FiniteField.frobeniusAlgHom F C
  let b := Nat.card {P : (E.baseChange C).Point // Point.map (W':=E) φ P = -P}
  have hsum := BSDQuadraticFibre.fixed_anti_count E σ (fun _ => frobenius_fixed_iff)
  change Nat.card {P : (E.baseChange C).Point // Point.map (W':=E) φ P = P} + b =
    2*(Fintype.card F+1) at hsum
  rw [← card_frobenius_fixed (K:=C) E] at hsum
  have hd := quadratic_card_dvd (C:=C) E hdeg
  have : (E.baseChange L).IsElliptic := inferInstanceAs (E.map (algebraMap F L)).IsElliptic
  have h₁ := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound E
  have h₂ := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound (E.baseChange L)
  have hcard : Fintype.card L = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K:=F) (V:=L),hdeg]
  rw [Nat.card_eq_fintype_card] at h₁
  rw [Nat.card_eq_fintype_card,hcard,Nat.cast_pow] at h₂
  have hn := force_product hq (Nat.card_pos (α:=E.Point)) hsum hd h₁ h₂
  rw [hcard,Nat.cast_pow,hn,Nat.cast_mul]
  have hs : (Nat.card E.Point:ℤ)+b=2*((Fintype.card F:ℤ)+1) := by exact_mod_cast hsum
  rw [show (b:ℤ)=2*((Fintype.card F:ℤ)+1)-(Nat.card E.Point:ℤ) by linarith]
  ring

#print axioms quadratic_trace
end QuadraticHasseCount
