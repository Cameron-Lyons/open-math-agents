import SideChord

/-! The map of geometric point groups for arbitrary a₂. This generalizes
the finite-exception proof for a₂=0 by @theopavlove (notes #501907, #501931,
#501967, #501994). -/
namespace SidePointMap
open WeierstrassCurve WeierstrassCurve.Affine SideNeighbor SideChord
variable {K : Type*} [Field K]
abbrev target (a b : K) := model (-2*a) (a^2-4*b)

theorem discr (a b : K) : (model a b).Δ=16*b^2*(a^2-4*b) := by
  simp only [Δ,b₂,b₄,b₆,b₈]
  ring

theorem ns [CharZero K] {a b x y : K} (hb : b≠0) (hdsc : a^2-4*b≠0)
    (he : y^2=x*(x^2+a*x+b)) : (model a b).Nonsingular x y := by
  apply ((model a b).equation_iff_nonsingular_of_Δ_ne_zero ?_).mp ((eqn a b x y).mpr he)
  rw [discr]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) hdsc

theorem target_discr [CharZero K] (a : K) {b : K} (hb : b≠0) :
    (-2*a)^2-4*(a^2-4*b)≠0 := by
  rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
  exact mul_ne_zero (by norm_num) hb

def forward [CharZero K] [DecidableEq K] (a b : K) (hb : b≠0) (hdsc : a^2-4*b≠0) :
    (model a b).Point → (target a b).Point
  | .zero => .zero
  | .some x y h => if hx : x=0 then .zero else
      .some (X a b x) (Y b x y) (ns hdsc (target_discr a hb)
        ((eqn _ _ _ _).mp (forward_equation a b x y hx h.1)))

theorem sec_slope [DecidableEq K] {a b x y z t : K} (hd : x ≠ z) :
    (model a b).slope x z y t = (t - y) / (z - x) := by
  rw [slope_of_X_ne hd]
  field_simp [sub_ne_zero.mpr hd, sub_ne_zero.mpr hd.symm]
  ring

theorem C_addX (a b x z m : K) : (model a b).addX x z m = m ^ 2 - a - x - z  := by simp [addX] <;> ring

theorem C_addY (a b x z y m : K) :
    (model a b).addY x z y m = m * (x - (m ^ 2 - a - x - z)) - y := by
  simp [addY, negAddY, negY]
  ring

variable [CharZero K] [DecidableEq K]

theorem forward_add_secant {a b x y z t : K} (hb : b ≠ 0) (hdsc : a^2-4*b≠0)
    {hp : (model a b).Nonsingular x y} {hq : (model a b).Nonsingular z t}
    (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z) (hD : X a b x ≠ X a b z) :
    forward a b hb hdsc (Point.some x y hp + Point.some z t hq) =
      forward a b hb hdsc (Point.some x y hp) + forward a b hb hdsc (Point.some z t hq) := by
  obtain ⟨hw, hX, hY⟩ := secant_add_coordinates hx hz hd hD
    ((eqn a b x y).mp hp.1) ((eqn a b z t).mp hq.1)
  simp only [Point.add_of_X_ne hd, sec_slope hd, C_addX, C_addY]
  simp only [forward, dif_neg hx, dif_neg hz, dif_neg hw]
  simp only [Point.add_of_X_ne hD, sec_slope hD, C_addX, C_addY, Point.some.injEq]
  simpa only [neg_mul,sub_neg_eq_add] using And.intro hX hY

theorem forward_add_torsion {a b x y : K} (hb : b ≠ 0) (hdsc : a^2-4*b≠0)
    {hT : (model a b).Nonsingular 0 0} {hP : (model a b).Nonsingular x y} (hx : x ≠ 0) :
    forward a b hb hdsc (Point.some 0 0 hT + Point.some x y hP) = forward a b hb hdsc (Point.some x y hP) := by
  have he := (eqn a b x y).mp hP.1
  have hX : (y / x) ^ 2 - a - x = b / x := by
    field_simp
    linear_combination he
  simp only [Point.add_of_X_ne hx.symm, sec_slope hx.symm, C_addX, C_addY, sub_zero, hX]

  simp only [forward, dif_neg hx, dif_neg (div_ne_zero hb hx), Point.some.injEq]
  unfold X Y
  constructor <;> field_simp <;> ring

omit [CharZero K] [DecidableEq K] in
def coords {a b : K} : (model a b).Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

omit [CharZero K] [DecidableEq K] in
theorem coords_injective {a b : K} : Function.Injective (coords (a := a) (b := b)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

omit [CharZero K] [DecidableEq K] in
def vertical (a b x : K) : Set (model a b).Point :=
  {P | ∃ y : K, ∃ h : (model a b).Nonsingular x y, P = .some x y h}

omit [CharZero K] [DecidableEq K] in
theorem finite_vertical (a b x : K) : (vertical a b x).Finite := by
  by_cases h : ∃ y : K, y ^ 2 = x * (x ^ 2 + a*x + b)
  · obtain ⟨y, hy⟩ := h
    have hf : ({some (x, y), some (x, -y)} : Set (Option (K × K))).Finite := by simp
    apply (hf.preimage coords_injective.injOn).subset
    rintro P ⟨z, hz, rfl⟩
    simp only [Set.mem_preimage, coords, Set.mem_insert_iff, Set.mem_singleton_iff,
      Option.some.injEq, Prod.mk.injEq, true_and]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (((eqn a b x z).mp hz.1).trans hy.symm)
  · exact Set.finite_empty.subset (fun _ ⟨y, hy, _⟩ => h ⟨y, (eqn a b x y).mp hy.1⟩)

omit [CharZero K] [DecidableEq K] in
theorem mul_eq_of_X_eq {a b x z : K} (hx : x ≠ 0) (hz : z ≠ 0) (hd : x ≠ z)
    (h : X a b x = X a b z) : x * z = b := by
  unfold X at h
  field_simp at h
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
  rw [mul_zero]
  linear_combination h

theorem forward_add_of_infinite {a b : K} (hb : b ≠ 0) (hdsc : a^2-4*b≠0) [Infinite (model a b).Point]
    (P Q : (model a b).Point) : forward a b hb hdsc (P + Q) = forward a b hb hdsc P + forward a b hb hdsc Q := by
  apply BSDIsogenyChord.add_of_finite_exceptions
  intro A
  cases A with
  | zero => simp [forward, ← Point.zero_def]
  | some x y h =>
    apply ((((Set.finite_singleton (0 : (model a b).Point)).union (finite_vertical a b 0)).union
      (finite_vertical a b x)).union (finite_vertical a b (b / x))).subset
    intro B hB
    by_contra! hOutside
    rcases B with _ | ⟨z, t, ht⟩
    · exact hOutside (Or.inl (Or.inl (Or.inl rfl)))
    have hz : z ≠ 0 := fun hz => hOutside (Or.inl (Or.inl (Or.inr ⟨t, hz ▸ ht, by cases hz; rfl⟩)))
    by_cases hx : x = 0
    · subst x
      have e := (eqn a b 0 y).mp h.1
      rw [zero_mul] at e
      have hy : y = 0 := by
        by_contra hn
        exact (pow_ne_zero 2 hn) e
      subst y
      exact hB (by simpa [forward, ← Point.zero_def] using forward_add_torsion hb hdsc (hT := h) (hP := ht) hz)
    have hd : x ≠ z := fun e => hOutside (Or.inl (Or.inr ⟨t, e.symm ▸ ht, by cases e; rfl⟩))
    have hD : X a b x ≠ X a b z := fun e => by
      have hz' : z = b / x := (eq_div_iff hx).mpr (by rw [mul_comm]; exact mul_eq_of_X_eq hx hz hd e)

      exact hOutside (Or.inr ⟨t, hz' ▸ ht, by cases hz'; rfl⟩)
    exact hB (forward_add_secant hb hdsc hx hz hd hD)

omit [DecidableEq K] in
theorem infinite_points [IsAlgClosed K] {a b : K} (hb : b ≠ 0) (hdsc : a^2-4*b≠0) : Infinite (model a b).Point := by
  classical
  let e (x : K) := IsAlgClosed.exists_pow_nat_eq (x * (x ^ 2 + a*x + b)) (n := 2) (by decide)
  let f (x : K) : (model a b).Point := .some x (e x).choose (ns hb hdsc (e x).choose_spec)
  have hf : Function.Injective f := by
    intro x z h
    have hh := congrArg coords h
    change some (x, (e x).choose) = some (z, (e z).choose) at hh
    exact congrArg Prod.fst (Option.some.inj hh)
  exact Infinite.of_injective f hf

noncomputable def forwardHom [IsAlgClosed K] {a b : K} (hb : b ≠ 0) (hdsc : a^2-4*b≠0) : (model a b).Point →+ (target a b).Point where
  toFun := forward a b hb hdsc
  map_zero' := rfl
  map_add' := letI := infinite_points hb hdsc; forward_add_of_infinite hb hdsc


#print axioms forwardHom
end SidePointMap
