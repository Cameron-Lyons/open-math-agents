import Mathlib

/-! Sharpness of the four-letter obstruction. In type A₂ the usual nilCoxeter
algebra does admit separate quantum row factors for arbitrary x and q. -/
namespace QuantumThree
inductive P where
  | e | s₁ | s₂ | s₁₂ | s₂₁ | longest
  deriving DecidableEq

variable {R : Type*} [CommRing R]

/-- Quantum doubles in S₃; the longest is the product of the 1-by-1 and
2-by-2 tridiagonal determinants. Only q₁ occurs. -/
def doubleQ (a b q u v t : R) : P → R
  | .e => 1
  | .s₁ => a-u
  | .s₂ => a+b-u-v
  | .s₁₂ => (a-u)*(b-u)+q
  | .s₂₁ => (a-u)*(a-v)-q
  | .longest => (a-v)*((a-u)*(b-u)+q)

/-- All negative divided-difference recurrences in the y variables. Clearing
the divided differences makes the polynomial identities valid over any ring. -/
theorem doubles_recurrences (a b q u v t : R) :
    let D := doubleQ a b q u v t
    let S := doubleQ a b q v u t
    let T := doubleQ a b q u t v
    (u-v)*D .s₂₁ = S .longest-D .longest ∧
    (v-t)*D .s₁₂ = T .longest-D .longest ∧
    (v-t)*D .s₁ = T .s₂₁-D .s₂₁ ∧
    (u-v)*D .s₂ = S .s₁₂-D .s₁₂ ∧
    (u-v)*D .e = S .s₁-D .s₁ ∧
    (v-t)*D .e = T .s₂-D .s₂ := by
  dsimp [doubleQ]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

/-- Coefficients of the ordinary nilCoxeter product, summing over all
length-additive factorizations of the six permutations. -/
def mul (f g : P → R) : P → R
  | .e => f .e*g .e
  | .s₁ => f .s₁*g .e+f .e*g .s₁
  | .s₂ => f .s₂*g .e+f .e*g .s₂
  | .s₁₂ => f .s₁₂*g .e+f .s₁*g .s₂+f .e*g .s₁₂
  | .s₂₁ => f .s₂₁*g .e+f .s₂*g .s₁+f .e*g .s₂₁
  | .longest => f .longest*g .e+f .s₁₂*g .s₁+f .s₂₁*g .s₂+
      f .s₁*g .s₂₁+f .s₂*g .s₁₂+f .e*g .longest

def row₁ (a q : R) : P → R := doubleQ a 0 q 0 0 0

def row₂ (b q : R) : P → R
  | .e => 1
  | .s₂ => b
  | .longest => b*q
  | _ => 0

theorem factor (a b q : R) : mul (row₁ a q) (row₂ b q) = doubleQ a b q 0 0 0 := by
  funext w
  cases w <;> simp [mul,row₁,row₂,doubleQ] <;> ring

#print axioms doubles_recurrences
#print axioms factor
end QuantumThree
