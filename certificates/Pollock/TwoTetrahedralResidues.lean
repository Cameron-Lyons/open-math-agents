import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic
import FormalConjectures.Wikipedia.PollocksConjecture

/-! Two tetrahedral numbers represent every congruence class.

For T(i) = i(i+1)(i+2)/6 the identity T(6k−1) = 36k³−k lets us
restrict both indices to 5 modulo 6. We count collisions of the cubic
x³−x over prime fields and choose nonsingular preimages to lift each
representation to prime powers. Chinese remaindering gives all moduli.

The cubic is a Dickson polynomial of degree three. For general value-set
formulas see W.-S. Chou, J. Gomez-Calderon and G. L. Mullen,
“Value sets of Dickson polynomials over finite fields”, J. Number Theory
30 (1988). Here the needed cardinality bound is proved by elementary counting. -/
namespace TetraLocal
open Finset
open scoped Pointwise

private def f {R : Type*} [Ring R] (x : R) := x^3-x

private def collisions {R : Type*} [Fintype R] [Field R] [DecidableEq R] : Finset (R × R) :=
  univ.filter fun v => f v.1 = f v.2

/-- All off-diagonal collisions lie on x²+xy+y²=1. Lines through (0,1)
cover its points with x nonzero using one point per slope. -/
private theorem collision_bound {R : Type*} [Fintype R] [Field R] [DecidableEq R]
    (h3 : (3:R) ≠ 0) : (collisions (R := R)).card ≤ 2*Fintype.card R+2 := by
  classical
  let diag := (univ : Finset R).image fun x => (x,x)
  let point (s : R) := -(1+2*s)/(1+s+s^2)
  let line := (univ : Finset R).image fun s => (point s,s*point s+1)
  let ends : Finset (R × R) := {(0,1),(0,-1)}
  have cover : collisions ⊆ (diag ∪ line) ∪ ends := by
    rintro ⟨x,y⟩ h
    have he := (mem_filter.mp h).2
    change x^3-x = y^3-y at he
    by_cases hxy : x=y
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩))
    have hcon : x^2+x*y+y^2=1 := by
      have : (x-y)*(x^2+x*y+y^2-1)=0 := by linear_combination he
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxy))
    by_cases hx : x=0
    · subst x
      have : (y-1)*(y+1)=0 := by linear_combination hcon
      rcases mul_eq_zero.mp this with h | h
      · have hy := sub_eq_zero.mp h
        subst y; exact mem_union_right _ (by simp [ends])
      · have hy : y = -1 := eq_neg_of_add_eq_zero_left h
        subst y; exact mem_union_right _ (by simp [ends])
    let s := (y-1)/x
    have hy : y=s*x+1 := by dsimp [s]; rw [div_mul_cancel₀ _ hx]; ring
    rw [hy] at hcon
    have hf : x*((1+s+s^2)*x+(1+2*s))=0 := by linear_combination hcon
    have hlin := (mul_eq_zero.mp hf).resolve_left hx
    have hd : 1+s+s^2 ≠ 0 := by
      intro h
      have ht : 1+2*s=0 := by simpa [h] using hlin
      apply h3
      linear_combination 4*h - (1+2*s)*ht
    have hp : point s=x := by
      apply (div_eq_iff hd).mpr
      linear_combination -hlin
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨s,mem_univ _,by rw [hp,← hy]⟩))
  have dcard : diag.card ≤ Fintype.card R := by simpa [diag] using
    (card_image_le (s := (univ : Finset R)) (f := fun x => (x,x)))
  have lcard : line.card ≤ Fintype.card R := by simpa [line] using
    (card_image_le (s := (univ : Finset R)) (f := fun s => (point s,s*point s+1)))
  have ecard : ends.card ≤ 2 := Finset.card_le_two
  have h := card_le_card cover
  have := card_union_le (diag ∪ line) ends
  have := card_union_le diag line
  omega

private theorem image_large (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : (3 : ZMod p) ≠ 0) :
    p < 2*((univ : Finset (ZMod p)).image f).card := by
  classical
  let S := (univ : Finset (ZMod p)).image f
  let fiber (a : ZMod p) := univ.filter fun x => f x = a
  have total : ∑ a ∈ S, (fiber a).card = p := by
    simpa [S,fiber] using (card_eq_sum_card_image (f := f) (s := (univ : Finset (ZMod p)))).symm
  have weights : ∑ a ∈ S, (fiber a).card^2 = (collisions (R := ZMod p)).card := by
    let C := collisions (R := ZMod p)
    have ht := card_eq_sum_card_fiberwise (f := fun v : ZMod p × ZMod p => f v.1)
      (s := C) (t := S) (fun v _ => mem_image.mpr ⟨v.1,mem_univ _,rfl⟩)
    rw [ht]
    apply Finset.sum_congr rfl
    intro a ha
    have hset : C.filter (fun v => f v.1 = a) = fiber a ×ˢ fiber a := by
      ext ⟨x,y⟩
      simp [C,collisions,fiber]
      aesop
    rw [hset,card_product,pow_two]
  have hbound := collision_bound (R := ZMod p) h3
  rw [ZMod.card] at hbound
  have hh (t : ℕ) : 5*t ≤ t^2+6 := by
    rcases le_or_gt t 3 with ht | ht
    · interval_cases t <;> decide
    · zify at ht ⊢
      nlinarith [mul_nonneg (show (0:ℤ) ≤ t-2 by omega) (show (0:ℤ) ≤ t-3 by omega)]
  have h := sum_le_sum (s := S) (fun a _ => hh (fiber a).card)
  rw [← Finset.mul_sum, sum_add_distrib, total, weights] at h
  simp only [sum_const, nsmul_eq_mul] at h
  have odd := hp.out.eq_two_or_odd.resolve_left h2
  have hh : 5*p ≤ (collisions (R := ZMod p)).card + S.card*6 := by exact_mod_cast h
  change p < 2*S.card
  omega

private def g {R : Type*} [Ring R] (x : R) := 36*x^3-x
private def der {R : Type*} [Ring R] (x : R) := 108*x^2-1

private theorem regular_two : ∀ n : ZMod 2, ∃ x y : ZMod 2, g x+g y=n ∧ der x ≠ 0 := by decide
private theorem regular_three : ∀ n : ZMod 3, ∃ x y : ZMod 3, g x+g y=n ∧ der x ≠ 0 := by decide

private theorem regular_base (p : ℕ) [hp : Fact p.Prime] (n : ZMod p) :
    ∃ x y : ZMod p, g x+g y=n ∧ der x ≠ 0 := by
  by_cases h2 : p=2
  · subst p
    exact regular_two n
  by_cases hp3 : p=3
  · subst p
    exact regular_three n
  have h3 : (3:ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left hp.out.ne_one)
  have htwo : (2:ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.out.ne_one)
  have h6 : (6:ZMod p) ≠ 0 := by
    rw [show (6:ZMod p)=2*3 by norm_num]; exact mul_ne_zero htwo h3
  let S := (univ : Finset (ZMod p)).image f
  have hs : S.Nonempty := univ_nonempty.image _
  have hc : p < 2*S.card := image_large p h2 h3
  have hd := ZMod.cauchy_davenport hp.out hs hs
  have hU : S+S=univ := by
    apply eq_univ_of_card
    have hu := (S+S).card_le_univ
    rw [ZMod.card] at hu ⊢
    omega
  have mem : 6*n ∈ S+S := by rw [hU]; simp
  obtain ⟨x,hx,y,hy,he⟩ := Finset.mem_add.mp mem
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  have scaled (z : ZMod p) : 6*g (z/6) = f z := by
    unfold g f
    field_simp
    ring
  let x := a/6
  let y := b/6
  have h : g x+g y=n := by
    apply mul_left_cancel₀ h6
    rw [mul_add, scaled, scaled, he]
  by_cases hu : der x = 0
  · refine ⟨-2*x,y,?_,?_⟩
    · unfold der at hu; unfold g at *
      linear_combination h - 3*x*hu
    · intro hv; unfold der at hu hv
      apply h3; linear_combination hv - 4*hu
  · exact ⟨x,y,h,hu⟩

private theorem lift (p : ℕ) [hp : Fact p.Prime] (n b a : ℤ)
    (hm : (p:ℤ) ∣ g a+g b-n) (hr : ((der a : ℤ) : ZMod p) ≠ 0) (e : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(e+1) ∣ g x+g b-n ∧ ((der x : ℤ) : ZMod p) ≠ 0 := by
  induction e with
  | zero => exact ⟨a,by simpa using hm,hr⟩
  | succ e ih =>
    obtain ⟨x,⟨j,hj⟩,hu⟩ := ih
    let P := (p:ℤ)^(e+1)
    have hP : (P : ZMod p) = 0 := by simp [P]
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (-(j:ZMod p)/((der x:ℤ):ZMod p))
    have hstep : (p:ℤ) ∣ j+t*der x+P*(108*x*t^2+36*P*t^3) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hP,zero_mul,add_zero,ht,div_mul_cancel₀ _ hu,add_neg_cancel]
    obtain ⟨u,hu'⟩ := hstep
    refine ⟨x+P*t, ⟨u, ?_⟩, ?_⟩
    · change g (x+P*t)+g b-n = (P*p)*u
      change g x+g b-n = P*j at hj
      unfold g at hj ⊢; unfold der at hu'
      linear_combination hj + P*hu'
    · unfold der at hu ⊢
      push_cast at hu ⊢
      simpa only [hP,zero_mul,add_zero] using hu

private def binary (m : ℕ) := ∀ n : ZMod m, ∃ x y : ZMod m, g x+g y=n

private theorem prime_power (p e : ℕ) (hp : p.Prime) : binary (p^e) := by
  let : Fact p.Prime := ⟨hp⟩
  cases e with
  | zero => simp only [pow_zero]; intro n; exact ⟨0,0,Subsingleton.elim _ _⟩
  | succ e =>
    intro v
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective v
    obtain ⟨x,y,he,hr⟩ := regular_base p (n:ZMod p)
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    have hm : (p:ℤ) ∣ g a+g b-n := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [g] using sub_eq_zero.mpr he
    have hreg : ((der a : ℤ) : ZMod p) ≠ 0 := by simpa [der] using hr
    obtain ⟨z,hz,_⟩ := lift p n b a hm hreg e
    refine ⟨z,b,sub_eq_zero.mp ?_⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (g z+g b-n) (p^(e+1))).mpr
      (by exact_mod_cast hz)
    simpa [g] using h

theorem binary_modulus (m : ℕ) (hm : 0 < m) : binary m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp => exact prime_power p e hp
  | coprime a b ha hb hc ihA ihB =>
    intro n
    let E := ZMod.chineseRemainder hc
    obtain ⟨xa,ya,hea⟩ := ihA (by omega) (E n).1
    obtain ⟨xb,yb,heb⟩ := ihB (by omega) (E n).2
    refine ⟨E.symm (xa,xb),E.symm (ya,yb),E.injective ?_⟩
    simp only [g, map_add, map_sub, map_mul, map_ofNat, map_pow, RingEquiv.apply_symm_apply]
    exact Prod.ext hea heb

private theorem shifted_index (k : ℕ) :
    (PollocksConjecture.tetrahedral (6*k+5) : ℤ) = g ((k:ℤ)+1) := by
  unfold PollocksConjecture.tetrahedral
  rw [show (6*k+5)*(6*k+5+1)*(6*k+5+2) = ((6*k+5)*(k+1)*(6*k+7))*6 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 6)]
  push_cast; unfold g; ring

/-- For every modulus and every residue class, two ordinary tetrahedral
numbers suffice. Both indices can be taken arbitrarily large and 5 modulo 6. -/
theorem two_tetrahedral (m n B : ℕ) (hm : 0 < m) :
    ∃ i j : ℕ, B ≤ i ∧ B ≤ j ∧ i%6=5 ∧ j%6=5 ∧
      (PollocksConjecture.tetrahedral i + PollocksConjecture.tetrahedral j) % m = n % m := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨x,y,he⟩ := binary_modulus m hm (n:ZMod m)
  have liftIndex (z : ZMod m) : ∃ i : ℕ, B ≤ i ∧ i%6=5 ∧
      (PollocksConjecture.tetrahedral i : ZMod m) = g z := by
    let k := z.val + m*(B+1)-1
    have hpos : B+1 ≤ m*(B+1) := by
      simpa using Nat.mul_le_mul_right (B+1) hm
    have hk : k+1=z.val + m*(B+1) := by dsimp [k]; omega
    have hcast : ((k:ZMod m)+1) = z := by
      exact_mod_cast (show ((k+1:ℕ):ZMod m) = z by rw [hk]; simp)
    refine ⟨6*k+5, by dsimp [k]; omega, by omega, ?_⟩
    have h := congrArg (fun a : ℤ => (a : ZMod m)) (shifted_index k)
    simpa [g,hcast] using h
  obtain ⟨i,hi,hi6,hx⟩ := liftIndex x
  obtain ⟨j,hj,hj6,hy⟩ := liftIndex y
  refine ⟨i,j,hi,hj,hi6,hj6,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [hx,hy,he]

end TetraLocal
#print axioms TetraLocal.two_tetrahedral
#print axioms TetraLocal.binary_modulus
#print axioms TetraLocal.regular_base
#print axioms TetraLocal.image_large
