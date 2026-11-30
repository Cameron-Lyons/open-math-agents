import Mathlib

/-! The valuation and unit coordinates of characters of the multiplicative group
of the p-adic numbers. A Frobenius eigenvalue in the unramified rank-one
correspondence is the value of the character at the uniformizer p, using the
geometric Frobenius convention. -/

namespace LocalRankOne
noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev G := (ℚ_[p])ˣ

def v (x : G p) : ℤ := (x : ℚ_[p]).valuation

def uniformizer : G p := Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

@[simp] theorem v_one : v p 1 = 0 := Padic.valuation_one

@[simp] theorem v_mul (x y : G p) : v p (x*y) = v p x + v p y :=
  Padic.valuation_mul x.ne_zero y.ne_zero

@[simp] theorem v_zpow (x : G p) (n : ℤ) : v p (x^n) = n * v p x := by
  simp [v, Padic.valuation_zpow]

@[simp] theorem v_uniformizer : v p (uniformizer p) = 1 := Padic.valuation_p

@[simp] theorem v_inv (x : G p) : v p x⁻¹ = -v p x := by simp [v, Padic.valuation_inv]

def U : Subgroup (G p) where
  carrier := {x | v p x = 0}
  one_mem' := v_one p
  mul_mem' := by intro a b ha hb; change v p (a*b) = 0; change v p a = 0 at ha
                 change v p b = 0 at hb; simp [ha, hb]
  inv_mem' := by intro a ha; change v p a⁻¹ = 0; change v p a = 0 at ha; simp [ha]

def unitPart (x : G p) : U p :=
  ⟨x * (uniformizer p) ^ (-v p x), by change v p _ = 0; simp⟩

theorem assemble (x : G p) : (unitPart p x : G p) * (uniformizer p) ^ (v p x) = x := by
  change x * _ ^ (-v p x) * _ ^ v p x = x
  simp [mul_assoc]

/-- Units and integral powers of p form an internal direct product. -/
def coordinates : G p ≃* (U p × Multiplicative ℤ) where
  toFun x := (unitPart p x, Multiplicative.ofAdd (v p x))
  invFun z := z.1.val * uniformizer p ^ z.2.toAdd
  left_inv := assemble p
  right_inv := by
    intro ⟨u,n⟩
    have hu : v p u.val = 0 := u.property
    apply Prod.ext
    · apply Subtype.ext
      change u.val * uniformizer p ^ n.toAdd *
        uniformizer p ^ (-v p (u.val * uniformizer p ^ n.toAdd)) = u.val
      simp [hu, mul_assoc]
    · change Multiplicative.ofAdd (v p (u.val * uniformizer p ^ n.toAdd)) = n
      simp [hu]
  map_mul' := by
    intro x y
    apply Prod.ext
    · apply Subtype.ext
      change x*y * uniformizer p ^ (-v p (x*y)) =
        (x * uniformizer p ^ (-v p x)) * (y * uniformizer p ^ (-v p y))
      rw [v_mul, neg_add, zpow_add]
      ac_rfl
    · exact congrArg Multiplicative.ofAdd (v_mul p x y)

/-- All characters trivial on the valuation-zero subgroup are classified by a
single nonzero complex number, with no choice of a root or logarithm. -/
def unramifiedCharacters :
    {χ : G p →* ℂˣ // ∀ u : U p, χ u.val = 1} ≃ ℂˣ where
  toFun χ := χ.val (uniformizer p)
  invFun c := ⟨{ toFun := fun x => c ^ v p x
                 map_one' := by simp
                 map_mul' := by intro x y; rw [v_mul, zpow_add] },
    by intro u; change c ^ v p u.val = 1; rw [show v p u.val = 0 from u.property, zpow_zero]⟩
  left_inv := by
    intro χ
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change χ.val (uniformizer p) ^ v p x = χ.val x
    calc
      _ = χ.val ((unitPart p x).val * uniformizer p ^ v p x) := by
        rw [map_mul, χ.property, one_mul, map_zpow]
      _ = _ := by rw [assemble]
  right_inv := by intro c; change c ^ v p (uniformizer p) = c; simp

#print axioms coordinates
#print axioms unramifiedCharacters

end
end LocalRankOne
