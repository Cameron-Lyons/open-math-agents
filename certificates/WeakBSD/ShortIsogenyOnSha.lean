import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

/-! The coordinate and additivity proofs are from @theopavlove (desk notes #501907, #501931, #501967, #501994). The base-change proofs are from @Nascozz (#503407, #503488). The coefficient-to-Sha map is from @Cameron-Lyons (#504242). -/


/-! Secant compatibility of the forward 2-isogeny on y² = x(x²+b). -/

namespace BSDIsogenyChord

variable {K : Type*} [Field K]

def X (b x : K) : K := x + b / x

def Y (b x y : K) : K := y * (x ^ 2 - b) / x ^ 2

theorem transport_line {b x y m c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + b)) (hy : y = m * x + c) :
    Y b x y = (m - b / c) * X b x + (c + b * m ^ 2 / c) := by
  unfold X Y
  calc
    _ = (m - b / c) * (x + b / x) + (c + b * m ^ 2 / c) +
        b * (x ^ 3 + b * x - y ^ 2) / (c * x ^ 2) := by
      rw [hy]
      field_simp
      ring
    _ = _ := by
      have hz : x ^ 3 + b * x - y ^ 2 = 0 := by rw [h]; ring
      rw [hz, mul_zero, zero_div, add_zero]

theorem secant_vieta {b x z m c : K} (hxd : x ≠ z)
    (hx : (m * x + c) ^ 2 = x * (x ^ 2 + b))
    (hz : (m * z + c) ^ 2 = z * (z ^ 2 + b)) :
    let w := m ^ 2 - x - z
    x * z * w = c ^ 2 ∧ x * z + (x + z) * w = b - 2 * m * c := by
  dsimp only
  have hh : x * z + (x + z) * (m ^ 2 - x - z) - b + 2 * m * c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxd)
    rw [mul_zero]
    linear_combination hx - hz
  constructor
  · linear_combination -hx + x * hh
  · linear_combination hh

theorem image_roots_sum {b x z w m c : K}
    (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (h₁ : x + z + w = m ^ 2) (h₂ : x * z + (x + z) * w = b - 2 * m * c)
    (h₃ : x * z * w = c ^ 2) :
    X b x + X b z + X b w = (m - b / c) ^ 2 := by
  have hf : b / x + b / z + b / w = b * (x * z + (x + z) * w) / (x * z * w) := by
    field_simp
    ring
  unfold X
  calc
    _ = (x + z + w) + (b / x + b / z + b / w) := by ring
    _ = m ^ 2 + b * (b - 2 * m * c) / c ^ 2 := by rw [h₁, hf, h₂, h₃]
    _ = _ := by field_simp; ring

theorem secant_add_coordinates {b x y z t : K} (hx : x ≠ 0) (hz : z ≠ 0)
    (hd : x ≠ z) (hD : X b x ≠ X b z)
    (h₁ : y ^ 2 = x * (x ^ 2 + b)) (h₂ : t ^ 2 = z * (z ^ 2 + b)) :
    let m := (t - y) / (z - x)
    let w := m ^ 2 - x - z
    let M := (Y b z t - Y b x y) / (X b z - X b x)
    let W := M ^ 2 - X b x - X b z
    w ≠ 0 ∧ X b w = W ∧ Y b w (m * (x - w) - y) = M * (X b x - W) - Y b x y := by
  dsimp only
  set m := (t - y) / (z - x)
  let c := y - m * x
  set w := m ^ 2 - x - z
  set M := (Y b z t - Y b x y) / (X b z - X b x)
  set W := M ^ 2 - X b x - X b z
  have hy : y = m * x + c := by dsimp [c]; ring
  have ht : t = m * z + c := by
    have h := div_mul_cancel₀ (t - y) (sub_ne_zero.mpr hd.symm)
    change m * (z - x) = t - y at h
    dsimp [c]
    linear_combination -h
  have h₁' := h₁
  have h₂' := h₂
  rw [hy] at h₁'
  rw [ht] at h₂'
  obtain ⟨hp, hs⟩ := secant_vieta hd h₁' h₂'
  change x * z * w = c ^ 2 at hp
  change x * z + (x + z) * w = b - 2 * m * c at hs
  have hc : c ≠ 0 := by
    intro hn
    have hw : w = 0 := by
      have h := hp
      rw [hn, zero_pow (by decide)] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx hz)
    have hb : b = x * z := by simpa [hn, hw] using hs.symm
    apply hD
    unfold X
    rw [hb]
    field_simp
    ring
  have hw : w ≠ 0 := fun h => by
    rw [h, mul_zero] at hp
    exact (pow_ne_zero 2 hc) hp.symm
  have hsum : x + z + w = m ^ 2 := by dsimp [w]; ring
  have h3 : (m * w + c) ^ 2 = w * (w ^ 2 + b) := by
    linear_combination -w ^ 2 * hsum + w * hs - hp

  have hY₁ := transport_line hx hc h₁ hy
  have hY₂ := transport_line hz hc h₂ ht
  have hY₃ := transport_line hw hc h3 rfl
  have hM : M = m - b / c := by
    dsimp [M]
    apply (div_eq_iff (sub_ne_zero.mpr hD.symm)).mpr
    rw [hY₁, hY₂]
    ring
  have hW : X b w = W := by
    dsimp [W]
    rw [hM]
    linear_combination image_roots_sum hx hz hw hc hsum hs hp
  refine ⟨hw, hW, ?_⟩
  have he : m * (x - w) - y = -(m * w + c) := by linear_combination -hy
  rw [← hW, hM, he, hY₁]
  calc
    Y b w (-(m * w + c)) = -Y b w (m * w + c) := by unfold Y; ring
    _ = _ := by rw [hY₃]; ring

open WeierstrassCurve WeierstrassCurve.Affine

abbrev C (b : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, b, 0⟩

theorem eqn (b x y : K) : (C b).Equation x y ↔ y ^ 2 = x * (x ^ 2 + b) := by
  rw [equation_iff]
  simp only [zero_mul, add_zero]
  rw [show x ^ 3 + b * x = x * (x ^ 2 + b) by ring]

theorem discr (b : K) : (C b).Δ = -64 * b ^ 3 := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem ns [CharZero K] {b x y : K} (hb : b ≠ 0) (he : y ^ 2 = x * (x ^ 2 + b)) :
    (C b).Nonsingular x y := by
  have hΔ : (C b).Δ ≠ 0 := by
    rw [discr]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  exact ((C b).equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ((eqn b x y).mpr he)

theorem forward_eqn {b x y : K} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + b)) :
    (Y b x y) ^ 2 = X b x * ((X b x) ^ 2 + (-4 * b)) := by
  have he : (Y b x y) ^ 2 - X b x * ((X b x) ^ 2 + (-4 * b)) =
      (y ^ 2 - x * (x ^ 2 + b)) * (x ^ 2 - b) ^ 2 / x ^ 4 := by
    unfold X Y
    field_simp
    ring
  rw [h, sub_self, zero_mul, zero_div, sub_eq_zero] at he
  exact he

def forward [CharZero K] [DecidableEq K] (b : K) (hb : b ≠ 0) : (C b).Point → (C (-4 * b)).Point
  | .zero => .zero
  | .some x y h => if hx : x = 0 then .zero else
      .some (X b x) (Y b x y)
        (ns (mul_ne_zero (by norm_num) hb) (forward_eqn hx ((eqn b x y).mp h.1)))

theorem sec_slope [DecidableEq K] {b x y z t : K} (hd : x ≠ z) :
    (C b).slope x z y t = (t - y) / (z - x) := by
  rw [slope_of_X_ne hd]
  field_simp [sub_ne_zero.mpr hd, sub_ne_zero.mpr hd.symm]
  ring

theorem C_addX (b x z m : K) : (C b).addX x z m = m ^ 2 - x - z := by simp

theorem C_addY (b x z y m : K) :
    (C b).addY x z y m = m * (x - (m ^ 2 - x - z)) - y := by
  simp [addY, negAddY, negY]
  ring

variable [CharZero K] [DecidableEq K]

theorem forward_add_secant {b x y z t : K} (hb : b ≠ 0)
    {hp : (C b).Nonsingular x y} {hq : (C b).Nonsingular z t}
    (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z) (hD : X b x ≠ X b z) :
    forward b hb (Point.some x y hp + Point.some z t hq) =
      forward b hb (Point.some x y hp) + forward b hb (Point.some z t hq) := by
  obtain ⟨hw, hX, hY⟩ := secant_add_coordinates hx hz hd hD
    ((eqn b x y).mp hp.1) ((eqn b z t).mp hq.1)
  simp only [Point.add_of_X_ne hd, sec_slope hd, C_addX, C_addY]
  simp only [forward, dif_neg hx, dif_neg hz, dif_neg hw]
  simp only [Point.add_of_X_ne hD, sec_slope hD, C_addX, C_addY, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem forward_add_torsion {b x y : K} (hb : b ≠ 0)
    {hT : (C b).Nonsingular 0 0} {hP : (C b).Nonsingular x y} (hx : x ≠ 0) :
    forward b hb (Point.some 0 0 hT + Point.some x y hP) = forward b hb (Point.some x y hP) := by
  have he := (eqn b x y).mp hP.1
  have hX : (y / x) ^ 2 - x = b / x := by
    field_simp
    linear_combination he
  simp only [Point.add_of_X_ne hx.symm, sec_slope hx.symm, C_addX, C_addY, sub_zero, hX]

  simp only [forward, dif_neg hx, dif_neg (div_ne_zero hb hx), Point.some.injEq]
  unfold X Y
  constructor <;> field_simp <;> ring

omit [CharZero K] [DecidableEq K] in
def coords {b : K} : (C b).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

omit [CharZero K] [DecidableEq K] in
theorem coords_injective {b : K} : Function.Injective (coords (b := b)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

omit [CharZero K] [DecidableEq K] in
def vertical (b x : K) : Set (C b).Point :=
  {P | ∃ y : K, ∃ h : (C b).Nonsingular x y, P = .some x y h}

omit [CharZero K] [DecidableEq K] in
theorem finite_vertical (b x : K) : (vertical b x).Finite := by
  by_cases h : ∃ y : K, y ^ 2 = x * (x ^ 2 + b)
  · obtain ⟨y, hy⟩ := h
    have hf : ({some (x, y), some (x, -y)} : Set (Option (K × K))).Finite := by simp
    apply (hf.preimage coords_injective.injOn).subset
    rintro P ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, coords, Set.mem_insert_iff, Set.mem_singleton_iff,
      Option.some.injEq, Prod.mk.injEq, true_and]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (((eqn b x z).mp hz.1).trans hy.symm)
  · exact Set.finite_empty.subset (fun _ ⟨y, hy, _⟩ => h ⟨y, (eqn b x y).mp hy.1⟩)

omit [CharZero K] [DecidableEq K] in
theorem mul_eq_of_X_eq {b x z : K} (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z)
    (h : X b x = X b z) : x * z = b := by
  unfold X at h
  field_simp at h
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  rw [mul_zero]
  linear_combination h

theorem add_of_finite_exceptions {A B : Type*} [AddGroup A] [AddGroup B] [Infinite A]
    (f : A → B) (h : ∀ a, {c : A | f (a + c) ≠ f a + f c}.Finite) (a b : A) :
    f (a + b) = f a + f b := by
  have hp := (h a).preimage (f := fun c : A => b + c)
    (show Function.Injective (fun c : A => b + c) from fun _ _ e => add_left_cancel e).injOn
  obtain ⟨c, hc⟩ := (((h (a + b)).union (h b)).union hp).exists_notMem
  have ha : f (a + (b + c)) = f a + f (b + c) := not_ne_iff.mp (fun e => hc (Or.inr e))
  have hb : f (b + c) = f b + f c := not_ne_iff.mp (fun e => hc (Or.inl (Or.inr e)))
  have hab : f (a + b + c) = f (a + b) + f c := not_ne_iff.mp (fun e => hc (Or.inl (Or.inl e)))
  exact add_right_cancel (show f (a + b) + f c = (f a + f b) + f c by
    rw [← hab, add_assoc a b c, ha, hb, add_assoc])

theorem forward_add_of_infinite {b : K} (hb : b ≠ 0) [Infinite (C b).Point]
    (P Q : (C b).Point) : forward b hb (P + Q) = forward b hb P + forward b hb Q := by
  apply add_of_finite_exceptions
  intro A
  cases A with
  | zero => simp [forward, ← Point.zero_def]
  | some x y h =>
    apply ((((Set.finite_singleton (0 : (C b).Point)).union (finite_vertical b 0)).union
      (finite_vertical b x)).union (finite_vertical b (b / x))).subset
    intro B hB
    by_contra! hOutside
    rcases B with _ | ⟨z, t, ht⟩
    · exact hOutside (Or.inl (Or.inl (Or.inl rfl)))
    have hz : z ≠ 0 := fun hz => hOutside (Or.inl (Or.inl (Or.inr ⟨t, hz ▸ ht, by cases hz; rfl⟩)))
    by_cases hx : x = 0
    · subst x
      have e := (eqn b 0 y).mp h.1
      rw [zero_mul] at e
      have hy : y = 0 := by
        by_contra hn
        exact (pow_ne_zero 2 hn) e
      subst y
      exact hB (by simpa [forward, ← Point.zero_def] using forward_add_torsion hb (hT := h) (hP := ht) hz)
    have hd : x ≠ z := fun e => hOutside (Or.inl (Or.inr ⟨t, e.symm ▸ ht, by cases e; rfl⟩))
    have hD : X b x ≠ X b z := fun e => by
      have hz' : z = b / x := (eq_div_iff hx).mpr (by rw [mul_comm]; exact mul_eq_of_X_eq hx hz hd e)

      exact hOutside (Or.inr ⟨t, hz' ▸ ht, by cases hz'; rfl⟩)
    exact hB (forward_add_secant hb hx hz hd hD)

omit [DecidableEq K] in
theorem infinite_points [IsAlgClosed K] {b : K} (hb : b ≠ 0) : Infinite (C b).Point := by
  classical
  let e (x : K) := IsAlgClosed.exists_pow_nat_eq (x * (x ^ 2 + b)) (n := 2) (by decide)
  let f (x : K) : (C b).Point := .some x (e x).choose (ns hb (e x).choose_spec)
  have hf : Function.Injective f := by
    intro x z h
    have hh := congrArg coords h
    change some (x, (e x).choose) = some (z, (e z).choose) at hh
    exact congrArg Prod.fst (Option.some.inj hh)
  exact Infinite.of_injective f hf

noncomputable def forwardHom [IsAlgClosed K] {b : K} (hb : b ≠ 0) : (C b).Point →+ (C (-4 * b)).Point where
  toFun := forward b hb
  map_zero' := rfl
  map_add' := letI := infinite_points hb; forward_add_of_infinite hb

end BSDIsogenyChord



namespace BSDIsogenyBaseChange

open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L]

def xy {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    W.Point → Option (F × F)
  | .zero => none
  | .some x y _ => some (x, y)

theorem xy_injective {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    Function.Injective (xy (W := W)) := by
  intro P Q h
  cases P <;> cases Q <;> simpa [xy] using h

def transport {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} (h : W = V) : W.Point ≃+ V.Point :=
  h ▸ AddEquiv.refl _

theorem xy_transport {F : Type*} [Field F] [DecidableEq F]
    {W V : WeierstrassCurve.Affine F} (h : W = V) (P : W.Point) :
    xy (transport h P) = xy P := by
  subst V
  rfl

theorem C_baseChange (b : K) : (C b)⁄L = C (algebraMap K L b) := by
  simp [C, WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def scalar (b : K) : (C b).Point →+ (C (algebraMap K L b)).Point :=
  (transport (C_baseChange (L := L) b)).toAddMonoidHom.comp
    (Point.baseChange (W' := C b) K L)

theorem scalar_injective (b : K) : Function.Injective (scalar (L := L) b) :=
  (transport (C_baseChange (L := L) b)).injective.comp
    (Point.map_injective (W' := C b) (Algebra.ofId K L))

theorem xy_scalar (b : K) (P : (C b).Point) :
    xy (scalar (L := L) b P) =
      (xy P).map (fun p => (algebraMap K L p.1, algebraMap K L p.2)) := by
  change xy (transport (C_baseChange (L := L) b) (Point.baseChange (W' := C b) K L P)) = _
  rw [xy_transport]
  cases P <;> rfl

theorem target_eq (b : K) : C (algebraMap K L (-4 * b)) = C (-4 * algebraMap K L b) := by
  rw [map_mul, map_neg, map_ofNat]

noncomputable def scalarTarget (b : K) :
    (C (-4 * b)).Point →+ (C (-4 * algebraMap K L b)).Point :=
  (transport (target_eq (L := L) b)).toAddMonoidHom.comp (scalar (L := L) (-4 * b))

theorem forward_scalar (b : K) (hb : b ≠ 0) (P : (C b).Point) :
    scalarTarget (L := L) b (forward b hb P) =
      forward (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb) (scalar (L := L) b P) := by
  apply xy_injective
  change xy (transport (target_eq (L := L) b) (scalar (L := L) (-4 * b) (forward b hb P))) = _
  rw [xy_transport, xy_scalar]
  cases P with
  | zero =>
    rw [show scalar (L := L) b (.zero) = .zero from map_zero _]
    rfl
  | some x y h =>
    have hpoint : scalar (L := L) b (.some x y h) =
        .some (algebraMap K L x) (algebraMap K L y)
          (ns ((map_ne_zero (algebraMap K L)).mpr hb) (by
            simpa only [map_mul, map_add, map_pow] using
              congrArg (algebraMap K L) ((eqn b x y).mp h.1))) := by
      apply xy_injective
      rw [xy_scalar]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero (algebraMap K L)).mpr hx, xy, X, Y, map_div₀]

theorem forward_add (b : K) (hb : b ≠ 0) (P Q : (C b).Point) :
    forward b hb (P + Q) = forward b hb P + forward b hb Q := by
  let L := AlgebraicClosure K
  let := Classical.decEq L
  have hi : Function.Injective (scalarTarget (L := L) b) :=
    (transport (target_eq (L := L) b)).injective.comp (scalar_injective (L := L) (-4 * b))
  apply hi
  simp only [map_add, forward_scalar]
  exact (forwardHom ((map_ne_zero (algebraMap K L)).mpr hb)).map_add _ _

noncomputable def gal (σ : L ≃ₐ[K] L) (b : K) :
    (C (algebraMap K L b)).Point →+ (C (algebraMap K L b)).Point :=
  let e := transport (C_baseChange (L := L) b)
  e.toAddMonoidHom.comp
    ((Point.map (W' := C b) σ.toAlgHom).comp e.symm.toAddMonoidHom)

theorem xy_gal (σ : L ≃ₐ[K] L) (b : K) (P : (C (algebraMap K L b)).Point) :
    xy (gal σ b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (C_baseChange (L := L) b)
  change xy (e (Point.map (W' := C b) σ.toAlgHom (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_transport]
  cases Q <;> rfl

noncomputable def galTarget (σ : L ≃ₐ[K] L) (b : K) :
    (C (-4 * algebraMap K L b)).Point →+ (C (-4 * algebraMap K L b)).Point :=
  let e := transport (target_eq (L := L) b)
  e.toAddMonoidHom.comp ((gal σ (-4 * b)).comp e.symm.toAddMonoidHom)

theorem xy_galTarget (σ : L ≃ₐ[K] L) (b : K)
    (P : (C (-4 * algebraMap K L b)).Point) :
    xy (galTarget σ b P) = (xy P).map (fun p => (σ p.1, σ p.2)) := by
  let e := transport (target_eq (L := L) b)
  change xy (e (gal σ (-4 * b) (e.symm P))) = _
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [AddEquiv.symm_apply_apply, xy_transport, xy_gal, xy_transport]

theorem forward_gal (σ : L ≃ₐ[K] L) (b : K) (hb : b ≠ 0)
    (P : (C (algebraMap K L b)).Point) :
    let F := forward (algebraMap K L b) ((map_ne_zero (algebraMap K L)).mpr hb)
    galTarget σ b (F P) = F (gal σ b P) := by
  dsimp only
  apply xy_injective
  rw [xy_galTarget]
  cases P with
  | zero =>
    rw [show gal σ b .zero = .zero from map_zero _]
    rfl
  | some x y h =>
    have hpoint : gal σ b (.some x y h) = .some (σ x) (σ y)
        (ns ((map_ne_zero (algebraMap K L)).mpr hb) (by
          simpa only [map_mul, map_add, map_pow, AlgEquiv.commutes] using
            congrArg σ ((eqn _ x y).mp h.1))) := by
      apply xy_injective
      rw [xy_gal]
      rfl
    rw [hpoint]
    by_cases hx : x = 0
    · simp [forward, hx, xy]
    · simp [forward, hx, (map_ne_zero σ).mpr hx, xy, X, Y, map_div₀, AlgEquiv.commutes]


end BSDIsogenyBaseChange


/-! Coefficient maps on the global and locally trivial cohomology of an elliptic curve. -/
noncomputable section
open CategoryTheory ContinuousCohomology TopRep

set_option maxHeartbeats 750000

namespace ShaCoefficientMap

universe u
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B C : TopRep ℤ G}

abbrev coeff (f : A ⟶ B) (n : ℕ) :=
  ContinuousCohomology.map (X := A) (ContinuousMonoidHom.id G) f n

set_option backward.isDefEq.respectTransparency.types false in
theorem restrict_natural (φ : H →ₜ* G) (f : A ⟶ B) (n : ℕ) :
    coeff f n ≫ ContinuousCohomology.map (X := B) φ (𝟙 _) n =
      ContinuousCohomology.map (X := A) φ (𝟙 _) n ≫
        coeff ((resFunctor (φ : H →* G)).map f) n := by
  let rf := (resFunctor (φ : H →* G)).map f
  have h₁ := ContinuousCohomology.map_comp (X := A) (Y := B) (Z := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := A) (Y := res φ.toMonoidHom A) (Z := res φ.toMonoidHom B)
    φ (ContinuousMonoidHom.id H) (𝟙 _) rf n
  exact h₁.symm.trans h₂

set_option backward.isDefEq.respectTransparency.types false in
theorem coeff_comp (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    coeff (f ≫ g) n = coeff f n ≫ coeff g n := by
  exact ContinuousCohomology.map_comp (X := A) (ContinuousMonoidHom.id G)
    (ContinuousMonoidHom.id G) f g n

theorem resolution_add (φ : H →ₜ* G) {Z : TopRep ℤ H} (f g : res φ A ⟶ Z) (i : ℕ) :
    resolutionMap φ (f+g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [resolutionMap_succ, ih]
    ext
    rfl

theorem cochains_add (φ : H →ₜ* G) {Z : TopRep ℤ H} (f g : res φ A ⟶ Z) :
    cochainsMap φ (f+g) = cochainsMap φ f + cochainsMap φ g := by
  ext i : 1
  simp only [HomologicalComplex.add_f_apply, cochainsMap_f, resolution_add]
  rfl

theorem coeff_add (f g : A ⟶ B) (n : ℕ) :
    coeff (f+g) n = coeff f n + coeff g n :=
  (congrArg (fun t => HomologicalComplex.homologyMap t n)
    (cochains_add (A := A) (ContinuousMonoidHom.id G) f g)).trans
      (HomologicalComplex.homologyMap_add _ _ n)

variable {K : Type u} [Field K]
variable {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)}

theorem locally_trivial {V : Type*} (L : V → Type u) [∀ v, Field (L v)]
    [∀ v, Algebra K (L v)] (f : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X)
    (hx : x ∈ ContinuousCohomology.tateShafarevich L X n) :
    (coeff f n).hom x ∈ ContinuousCohomology.tateShafarevich L Y n := by
  apply (mem_tateShafarevich _ _ _ _).mpr
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (L v))
  let rf := (resFunctor φ.toMonoidHom).map f
  have loc := (mem_tateShafarevich L X n x).mp hx v
  exact (congrArg (fun t => TopModuleCat.Hom.hom t x) (restrict_natural φ f n)).trans
    ((congrArg (fun z => (coeff rf n).hom z) loc).trans (map_zero _))

variable [NumberField K] {E F J : WeierstrassCurve.Affine K}

/-- An equivariant coefficient morphism sends everywhere locally trivial classes
to everywhere locally trivial classes in the precise registered Sha definition. -/
def shaMap (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich where
  toFun x := ⟨(coeff f 1).hom x.val,
    locally_trivial _ f 1 _ x.property.1, locally_trivial _ f 1 _ x.property.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem shaMap_id : shaMap (E := E) (F := E) (𝟙 _) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val)
    (ContinuousCohomology.map_id E.galoisRepresentation 1)

theorem shaMap_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ J.galoisRepresentation) :
    shaMap (E := E) (F := J) (f ≫ g) =
      (shaMap (E := F) (F := J) g).comp (shaMap (E := E) (F := F) f) := by
  ext x
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val) (coeff_comp f g 1)

theorem shaMap_add (f g : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    shaMap (E := E) (F := F) (f+g) = shaMap f + shaMap g := by
  ext x
  exact congrArg (fun t => TopModuleCat.Hom.hom t x.val) (coeff_add f g 1)

theorem shaMap_double_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation)
    (h : f ≫ g = 𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation)
    (x : E.tateShafarevich) :
    shaMap g (shaMap f x) = 2 • x := by
  change ((shaMap g).comp (shaMap f)) x = _
  rw [← shaMap_comp, h, shaMap_add, shaMap_id]
  simp [two_nsmul]

open WeierstrassCurve
open scoped WeierstrassCurve.Affine Classical

abbrev GeometricPoints (E : WeierstrassCurve.Affine K) :=
  (E⁄(AlgebraicClosure K)).Point

/-- Turn a Galois-equivariant additive map of geometric points into a morphism
of the exact topological coefficient representations in the registry. -/
def pointMap (f : GeometricPoints E →+ GeometricPoints F)
    (equiv : ∀ (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints E),
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P)) :
    E.galoisRepresentation ⟶ F.galoisRepresentation := by
  letI : DiscreteTopology E.galoisRepresentation.V := ⟨rfl⟩
  exact TopRep.ofHom (ρ := E.galoisRepresentation.ρ) (σ := F.galoisRepresentation.ρ)
    { toContinuousLinearMap := ⟨f.toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun σ => by ext P; exact equiv σ P }

/-- A pointwise isogeny composition formula gives the same doubling formula on Sha. -/
theorem point_double (f : GeometricPoints E →+ GeometricPoints F)
    (g : GeometricPoints F →+ GeometricPoints E)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K) P,
      g (Affine.Point.map (W' := F) σ.toAlgHom P) =
      Affine.Point.map (W' := E) σ.toAlgHom (g P))
    (h : ∀ P, g (f P) = 2 • P) (x : E.tateShafarevich) :
    shaMap (pointMap g hg) (shaMap (pointMap f hf) x) = 2 • x := by
  apply shaMap_double_comp
  ext P
  exact (h P).trans (two_nsmul P)

/-- The compatible sequence excluded by the registered weak BSD reduction. -/
def HasTower (A : Type*) [AddCommGroup A] : Prop :=
  ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧ ∀ n, (2 : ℕ) • x (n+1) = x n

private theorem map_tower {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (h : ∀ a, g (f a) = (2 : ℕ) • a) :
    HasTower A → HasTower B := by
  rintro ⟨x, hne, hkill, hstep⟩
  have step (n : ℕ) : (2 : ℕ) • f (x (n+1)) = f (x n) := by
    rw [← map_nsmul, hstep]
  by_cases hz : f (x 0) = 0
  · refine ⟨fun n => f (x (n+1)), ?_, (step 0).trans hz, fun n => step (n+1)⟩
    intro h₁
    apply hne
    calc
      x 0 = (2 : ℕ) • x (0+1) := (hstep 0).symm
      _ = g (f (x (0+1))) := (h _).symm
      _ = 0 := (congrArg g h₁).trans g.map_zero
  · exact ⟨fun n => f (x n), hz, by rw [← map_nsmul, hkill, map_zero], step⟩

/-- The no-tower condition for the actual Sha groups is invariant under an equivariant
pair of point homomorphisms whose two composites act as doubling. -/
theorem noTower_iff_of_point_maps (f : GeometricPoints E →+ GeometricPoints F)
    (g : GeometricPoints F →+ GeometricPoints E)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (Affine.Point.map (W' := E) σ.toAlgHom P) =
      Affine.Point.map (W' := F) σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K) P,
      g (Affine.Point.map (W' := F) σ.toAlgHom P) =
      Affine.Point.map (W' := E) σ.toAlgHom (g P))
    (hgf : ∀ P, g (f P) = (2 : ℕ) • P) (hfg : ∀ P, f (g P) = (2 : ℕ) • P) :
    (¬ HasTower E.tateShafarevich) ↔ (¬ HasTower F.tateShafarevich) := by
  let u := shaMap (pointMap (E := E) (F := F) f hf)
  let v := shaMap (pointMap (E := F) (F := E) g hg)
  exact not_congr ⟨map_tower u v (point_double f g hf hg hgf),
    map_tower v u (point_double g f hg hf hfg)⟩

end ShaCoefficientMap
namespace BSDShortNative
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDIsogenyBaseChange
open scoped Classical
noncomputable section

variable {K : Type u} [Field K] [NumberField K]

/-- The forward two-isogeny as a morphism of the geometric-point Galois
representations used to define the registered Tate–Shafarevich group. -/
def forwardCoeff (b : K) (hb : b ≠ 0) :
    (C b).galoisRepresentation ⟶ (C (-4*b)).galoisRepresentation := by
  let L := AlgebraicClosure K
  let s := transport (C_baseChange (L := L) b)
  let t := (transport (C_baseChange (L := L) (-4*b))).trans (transport (target_eq (L := L) b))
  let v := forwardHom ((map_ne_zero (algebraMap K L)).mpr hb)
  let f := t.symm.toAddMonoidHom.comp (v.comp s.toAddMonoidHom)
  apply ShaCoefficientMap.pointMap (E := C b) (F := C (-4*b)) f
  intro σ P
  have h := forward_gal σ b hb (s P)
  change t (Point.map (W' := C (-4*b)) σ.toAlgHom (t.symm (v (s P)))) =
    v (s (Point.map (W' := C b) σ.toAlgHom (s.symm (s P)))) at h
  rw [s.symm_apply_apply] at h
  apply t.injective
  change t (t.symm (v (s (Point.map (W' := C b) σ.toAlgHom P)))) = _
  rw [t.apply_symm_apply]
  exact h.symm

/-- The actual forward-isogeny homomorphism on the registered Sha groups. -/
def forwardSha (b : K) (hb : b ≠ 0) :
    (C b).tateShafarevich →+ (C (-4*b)).tateShafarevich :=
  ShaCoefficientMap.shaMap (forwardCoeff b hb)

end
end BSDShortNative
#print axioms BSDShortNative.forwardSha
