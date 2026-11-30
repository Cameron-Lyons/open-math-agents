import Mathlib.Algebra.Group.Center
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-! A central extension of two vector groups in coordinates over any ring.
For Pink's rational extension take c to be half the alternating form.
Keeping both slots of c independent also permits general bilinear cocycles. -/
namespace VectorExtension
variable {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
abbrev Coeff (I J R : Type*) := J → I → I → R

def pairing (c : Coeff I J R) (x y : I → R) (k : J) : R :=
  ∑ i, ∑ j, c k i j * x i * y j

@[simp] theorem pairing_zero_left (c : Coeff I J R) (v : I → R) :
    pairing c 0 v = 0 := by funext k; simp [pairing]
@[simp] theorem pairing_zero_right (c : Coeff I J R) (v : I → R) :
    pairing c v 0 = 0 := by funext k; simp [pairing]
@[simp] theorem pairing_add_left (c : Coeff I J R) (v w t : I → R) :
    pairing c (v+w) t = pairing c v t + pairing c w t := by
  funext k; simp [pairing, mul_add, add_mul, Finset.sum_add_distrib]
@[simp] theorem pairing_add_right (c : Coeff I J R) (v w t : I → R) :
    pairing c v (w+t) = pairing c v w + pairing c v t := by
  funext k; simp [pairing, mul_add,Finset.sum_add_distrib]
@[simp] theorem pairing_neg_left (c : Coeff I J R) (v w : I → R) :
    pairing c (-v) w = -pairing c v w := by funext k; simp [pairing]
@[simp] theorem pairing_neg_right (c : Coeff I J R) (v w : I → R) :
    pairing c v (-w) = -pairing c v w := by funext k; simp [pairing]

@[ext] structure Point (c : Coeff I J R) where
  v : I → R
  u : J → R

variable {c : Coeff I J R}
instance : Group (Point c) where
  mul x y := ⟨x.v+y.v, x.u+y.u+pairing c x.v y.v⟩
  one := ⟨0,0⟩
  inv x := ⟨-x.v,-x.u+pairing c x.v x.v⟩
  mul_assoc x y z := by
    apply Point.ext
    · exact add_assoc _ _ _
    · change x.u+y.u+pairing c x.v y.v+z.u+pairing c (x.v+y.v) z.v =
        x.u+(y.u+z.u+pairing c y.v z.v)+pairing c x.v (y.v+z.v)
      rw [pairing_add_left,pairing_add_right]; abel
  one_mul x := Point.ext (zero_add x.v) (show 0+x.u+pairing c 0 x.v = x.u by simp)
  mul_one x := Point.ext (add_zero x.v) (show x.u+0+pairing c x.v 0 = x.u by simp)
  inv_mul_cancel x := by
    apply Point.ext
    · exact neg_add_cancel _
    · change -x.u+pairing c x.v x.v+x.u+pairing c (-x.v) x.v=0
      rw [pairing_neg_left]; abel

@[simp] theorem mul_v (x y : Point c) : (x*y).v=x.v+y.v := rfl
@[simp] theorem mul_u (x y : Point c) : (x*y).u=x.u+y.u+pairing c x.v y.v := rfl
@[simp] theorem inv_v (x : Point c) : x⁻¹.v= -x.v := rfl
@[simp] theorem inv_u (x : Point c) : x⁻¹.u= -x.u+pairing c x.v x.v := rfl

def projection (c : Coeff I J R) : Point c →* Multiplicative (I → R) where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' _ _ := rfl

def inclusion (c : Coeff I J R) : Multiplicative (J → R) →* Point c where
  toFun z := ⟨0, z.toAdd⟩
  map_one' := rfl
  map_mul' x y := by apply Point.ext <;> simp

theorem projection_surjective : Function.Surjective (projection c) :=
  fun x => ⟨⟨x.toAdd,0⟩,rfl⟩
theorem inclusion_injective : Function.Injective (inclusion c) :=
  fun _ _ h => congrArg Point.u h
theorem kernel : (projection c).ker = (inclusion c).range := by
  ext x
  change x.v = 0 ↔ ∃ z, inclusion c z = x
  constructor
  · intro hx; exact ⟨Multiplicative.ofAdd x.u,Point.ext hx.symm rfl⟩
  · rintro ⟨z,rfl⟩; rfl

theorem central (z : Multiplicative (J → R)) (x : Point c) :
    inclusion c z * x = x * inclusion c z := by
  apply Point.ext
  · change 0+x.v=x.v+0; simp
  · change z.toAdd+x.u+pairing c 0 x.v=x.u+z.toAdd+pairing c x.v 0
    simp [add_comm]

theorem commutator (x y : Point c) :
    x*y*x⁻¹*y⁻¹ = inclusion c (Multiplicative.ofAdd (pairing c x.v y.v-pairing c y.v x.v)) := by
  apply Point.ext
  · change x.v+y.v+-x.v+-y.v=0; abel
  · change _ = pairing c x.v y.v-pairing c y.v x.v
    simp only [mul_u,mul_v,inv_u,inv_v,pairing_add_left,pairing_neg_left,pairing_neg_right]
    abel

theorem pairing_map (f : R →+* S) {d : Coeff I J S} (h : ∀ k i j, f (c k i j) = d k i j)
    (v w : I → R) (k : J) :
    f (pairing c v w k) = pairing d (f ∘ v) (f ∘ w) k := by simp [pairing,h]

def map (f : R →+* S) {d : Coeff I J S} (h : ∀ k i j, f (c k i j) = d k i j) :
    Point c →* Point d where
  toFun x := ⟨f ∘ x.v, f ∘ x.u⟩
  map_one' := by apply Point.ext <;> funext k <;> exact f.map_zero
  map_mul' x y := by
    apply Point.ext <;> funext k
    · exact f.map_add _ _
    · change f (x.u k+y.u k+pairing c x.v y.v k)=_+_+_
      rw [map_add,map_add,pairing_map f h]; rfl

#print axioms kernel
#print axioms commutator
#print axioms map
end VectorExtension
