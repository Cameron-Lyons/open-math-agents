import SideNeighbor

/-! Chord compatibility for the degree-two map with arbitrary quadratic
coefficient. This generalizes the short-model coordinate proof by @theopavlove
(desk notes #501907, #501931, #501967, #501994). -/
namespace SideChord
variable {K : Type*} [Field K]

def X (a b x : K) : K := x + a + b / x

def Y (b x y : K) : K := y * (x ^ 2 - b) / x ^ 2

theorem transport_line {a b x y m c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a*x + b)) (hy : y = m * x + c) :
    Y b x y = (m - b / c) * X a b x + (c + b * m ^ 2 / c - m*a) := by
  unfold X Y
  calc
    _ = (m - b / c) * (x + a + b / x) + (c + b * m ^ 2 / c - m*a) +
        b * (x ^ 3 + a*x^2 + b * x - y ^ 2) / (c * x ^ 2) := by
      rw [hy]
      field_simp
      ring
    _ = _ := by
      have hz : x ^ 3 + a*x^2 + b * x - y ^ 2 = 0 := by rw [h]; ring
      rw [hz, mul_zero, zero_div, add_zero]

theorem secant_vieta {a b x z m c : K} (hxd : x ≠ z)
    (hx : (m * x + c) ^ 2 = x * (x ^ 2 + a*x + b))
    (hz : (m * z + c) ^ 2 = z * (z ^ 2 + a*z + b)) :
    let w := m ^ 2 - a - x - z
    x * z * w = c ^ 2 ∧ x * z + (x + z) * w = b - 2 * m * c := by
  dsimp only
  have hh : x * z + (x + z) * (m ^ 2 - a - x - z) - b + 2 * m * c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxd)
    rw [mul_zero]
    linear_combination hx - hz
  constructor
  · linear_combination -hx + x * hh
  · linear_combination hh

theorem image_roots_sum {a b x z w m c : K}
    (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (h₁ : x + z + w = m ^ 2 - a) (h₂ : x * z + (x + z) * w = b - 2 * m * c)
    (h₃ : x * z * w = c ^ 2) :
    X a b x + X a b z + X a b w = (m - b / c) ^ 2 + 2*a := by
  have hf : b / x + b / z + b / w = b * (x * z + (x + z) * w) / (x * z * w) := by
    field_simp
    ring
  unfold X
  calc
    _ = (x + z + w) + (b / x + b / z + b / w) + 3*a := by ring
    _ = (m ^ 2 - a) + b * (b - 2 * m * c) / c ^ 2 + 3*a := by rw [h₁, hf, h₂, h₃]
    _ = _ := by field_simp; ring

theorem secant_add_coordinates {a b x y z t : K} (hx : x ≠ 0) (hz : z ≠ 0)
    (hd : x ≠ z) (hD : X a b x ≠ X a b z)
    (h₁ : y ^ 2 = x * (x ^ 2 + a*x + b)) (h₂ : t ^ 2 = z * (z ^ 2 + a*z + b)) :
    let m := (t - y) / (z - x)
    let w := m ^ 2 - a - x - z
    let M := (Y b z t - Y b x y) / (X a b z - X a b x)
    let W := M ^ 2 + 2*a - X a b x - X a b z
    w ≠ 0 ∧ X a b w = W ∧ Y b w (m * (x - w) - y) = M * (X a b x - W) - Y b x y := by
  dsimp only
  set m := (t - y) / (z - x)
  let c := y - m * x
  set w := m ^ 2 - a - x - z
  set M := (Y b z t - Y b x y) / (X a b z - X a b x)
  set W := M ^ 2 + 2*a - X a b x - X a b z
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
  have hsum : x + z + w = m ^ 2 - a := by dsimp [w]; ring
  have h3 : (m * w + c) ^ 2 = w * (w ^ 2 + a*w + b) := by
    linear_combination -w ^ 2 * hsum + w * hs - hp

  have hY₁ := transport_line hx hc h₁ hy
  have hY₂ := transport_line hz hc h₂ ht
  have hY₃ := transport_line hw hc h3 rfl
  have hM : M = m - b / c := by
    dsimp [M]
    apply (div_eq_iff (sub_ne_zero.mpr hD.symm)).mpr
    rw [hY₁, hY₂]
    ring
  have hW : X a b w = W := by
    dsimp [W]
    rw [hM]
    linear_combination image_roots_sum hx hz hw hc hsum hs hp
  refine ⟨hw, hW, ?_⟩
  have he : m * (x - w) - y = -(m * w + c) := by linear_combination -hy
  rw [← hW, hM, he, hY₁]
  calc
    Y b w (-(m * w + c)) = -Y b w (m * w + c) := by unfold Y; ring
    _ = _ := by rw [hY₃]; ring

#print axioms secant_add_coordinates
end SideChord
