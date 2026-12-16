import OMAStatements.S_mo_121887
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Ring.Pi

/-!
# Separating prime ideals and extending filters

Source: https://mathoverflow.net/questions/121887
Credit: @Cameron-Lyons

## Answer over ZF

The criterion has the strength of the ultrafilter theorem, strictly
weaker than full choice. In fact, just the implication from all primes
maximal to Hausdorffness implies the ultrafilter theorem. Here is the
reduction, including a ring for each individual extension problem.

Fix a proper filter F on X. In K^X, for K the rationals or any field
of characteristic zero, take the functions which, on some member of F,
have integer values in a single residue class modulo six. This is a
unital subring. The kernels of the eventual residues modulo two and
three are distinct primes. Every basic neighborhood of either contains
the point evaluation kernels on some member of F. Two such members
meet, so the spectrum is never Hausdorff.

Suppose P is a nonmaximal prime. Six is outside P. Indeed, for every f
the function (f^3-f)^2/6 belongs to the ring, since every integer cube
agrees with its base modulo six. Hence if six belonged to P, every f
would satisfy f^3=f modulo P, making the quotient a field.

Also, P contains every a vanishing on a member of F. Otherwise for
each f take g equal to the reciprocal of f where both f and a are
nonzero, and zero elsewhere. This function is in the ring and
a*(g*f-1)*f=0. Primality again makes the quotient a field.

Write e(A) for six times the indicator of A. Take U to be the sets A
with e(A) outside P. This extends F by the preceding paragraph.
The product e(A)e(B) is six times e of the intersection, and e(A)
plus e of the complement equals six. Thus U is an ultrafilter.
Conversely for an ultrafilter U extending F, functions zero on some
member of U form a prime strictly contained in the kernel at two.

## The return implication

For a proper ideal I disjoint from a multiplicative set M, consider
the poset of ideals extending I and missing M. The subsets containing
a dense upward closed set form a proper filter. Use UFT once. The
ideal of elements belonging to almost every ideal for the resulting
ultrafilter is prime. If x and y are outside this limit and xy inside,
there is an admissible J containing xy that cannot be extended to
include either x or y, since each decision is dense. Multiplying
witnesses in M from J+(x) and J+(y) gives a contradiction.

This prime ideal separation principle gives the spectrum criterion.
For distinct maximal primes P and Q the products of elements outside
P and outside Q must include zero, since otherwise a prime below both
would exist. A zero product supplies disjoint basic opens. Conversely
a proper ideal above P extends to a prime Q. Hausdorffness rules out a
strict inclusion P ⊂ Q, so P is maximal.

## Logical scope and previous work

The proof has explicit parameters for classical truth values and K.
These are available in ZF. The former only supplies the two cases of
a proposition, including when defining an indicator by cases. All
arguments use sets, their powersets, function sets and separation.
No choice function selecting witnesses from a family is needed.
The kernel audit of OMA.solution gives only propext and Quot.sound.

The equivalences above are the formal result. For the negative answer
to the question, use the standard equivalence of UFT with the Boolean
prime ideal theorem and the separation result of Halpern and Lévy,
The Boolean prime ideal theorem does not imply the axiom of choice,
Axiomatic Set Theory (1971). This metatheorem is external to Lean.
See also Jech, The Axiom of Choice, Theorem 7.1.

For a related result in the other direction, Harry West proved the
Boolean prime ideal theorem equivalent to the assertion that a domain
with no nonzero prime ideal is a field. Its spectrum is a singleton.
https://math.stackexchange.com/a/4158226
The present construction starts with the forward implication alone.
-/

open OMA.S_mo_121887
namespace ChoiceFree

/-- If adjoining x is impossible, some j + a x belongs to the multiplicative set. -/
theorem extension_obstruction (em : ∀ p : Prop, p ∨ ¬p)
    {R : Type} [CommRing R] {S J M : Pred R} {x : R}
    (s : RingPart S) (j : Proper S J) (m : M 1) (sx : S x)
    (blocked : ∀ K, Proper S K → Sub J K → (∀ z, K z → ¬ M z) → ¬ K x) :
    ∃ i a, J i ∧ S a ∧ M (i + a*x) := by
  rcases em (∃ i a, J i ∧ S a ∧ M (i + a*x)) with h | h
  · exact h
  let K : Pred R := fun z => ∃ i a, J i ∧ S a ∧ z = i + a*x
  have avoid : ∀ z, K z → ¬ M z := by
    rintro z ⟨i, a, hi, ha, rfl⟩ hz
    exact h ⟨i, a, hi, ha, hz⟩
  have inc : Sub J K := fun i hi => ⟨i, 0, hi, s.zero, by ring⟩
  have proper : Proper S K := by
    refine ⟨?_, inc 0 j.zero, fun h1 => avoid 1 h1 m, ?_, ?_⟩
    · rintro z ⟨i, a, hi, ha, rfl⟩
      exact s.add (j.sub _ hi) (s.mul ha sx)
    · rintro _ _ ⟨i, a, hi, ha, rfl⟩ ⟨l, b, hl, hb, rfl⟩
      exact ⟨i+l, a+b, j.add hi hl, s.add ha hb, by ring⟩
    · rintro r _ hr ⟨i, a, hi, ha, rfl⟩
      exact ⟨r*i, r*a, j.mul hr hi, s.mul hr ha, by ring⟩
  exact False.elim (blocked K proper inc avoid ⟨0, 1, j.zero, s.one, by ring⟩)

/-- The upward dense sets of admissible ideals generate a proper filter.
An ultrafilter extending it decides membership of each ring element. -/
theorem UFTtoPIT (em : ∀ p : Prop, p ∨ ¬p) : UFT → PIT := by
  intro uft R _ S s I M i _ m mm im
  let X := {J : Pred R // Proper S J ∧ Sub I J ∧ ∀ z, J z → ¬ M z}
  let F : Pred (Pred X) := fun A =>
    ∀ J : X, ∃ K : X, Sub J.val K.val ∧ ∀ L : X, Sub K.val L.val → A L
  have refl : ∀ J : X, Sub J.val J.val := fun _ _ h => h
  have filterF : FilterOn F := by
    refine ⟨fun J => ⟨J, refl J, fun _ _ => True.intro⟩, ?_, ?_, ?_⟩
    · intro hf
      obtain ⟨K, _, hk⟩ := hf ⟨I, i, (fun _ h => h), im⟩
      exact hk K (refl K)
    · intro A B ha hab J
      obtain ⟨K, jk, hk⟩ := ha J
      exact ⟨K, jk, fun L kl => hab L (hk L kl)⟩
    · intro A B ha hb J
      obtain ⟨K, jk, hk⟩ := ha J
      obtain ⟨L, kl, hl⟩ := hb K
      exact ⟨L, (fun z hz => kl z (jk z hz)), fun T lt =>
        ⟨hk T (fun z hz => lt z (kl z hz)), hl T lt⟩⟩
  obtain ⟨U, ⟨u, ultra⟩, extF⟩ := uft X F filterF
  have witness : ∀ A, U A → ∃ J : X, A J := by
    intro A ha
    rcases em (∃ J : X, A J) with h | h
    · exact h
    exact False.elim (u.bot (u.up ha (fun J hj => h ⟨J, hj⟩)))
  let P : Pred R := fun x => U (fun J => J.val x)
  have proper : Proper S P := by
    refine ⟨?_, u.up u.top (fun J _ => J.property.1.zero), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨J, hj⟩ := witness _ hx
      exact J.property.1.sub x hj
    · intro h
      obtain ⟨J, hj⟩ := witness _ h
      exact J.property.1.one hj
    · intro x y hx hy
      exact u.up (u.meet hx hy) (fun J h => J.property.1.add h.1 h.2)
    · intro x y sx hy
      exact u.up hy (fun J hj => J.property.1.mul sx hj)
  have block : ∀ x, ¬ P x → U (fun J => ∀ K : X, Sub J.val K.val → ¬ K.val x) := by
    intro x hp
    let B : Pred X := fun J => ∀ K : X, Sub J.val K.val → ¬ K.val x
    have dense : F (fun J => J.val x ∨ B J) := by
      intro J
      rcases em (∃ K : X, Sub J.val K.val ∧ K.val x) with h | h
      · obtain ⟨K, jk, kx⟩ := h
        exact ⟨K, jk, fun L kl => Or.inl (kl x kx)⟩
      exact ⟨J, refl J, fun L jl => Or.inr (fun K lk kx =>
        h ⟨K, (fun z hz => lk z (jl z hz)), kx⟩)⟩
    have missed := (ultra (fun J => J.val x)).resolve_left hp
    exact u.up (u.meet (extF _ dense) missed) (fun J h => h.1.resolve_left h.2)
  refine ⟨P, ⟨proper, ?_⟩, ?_, ?_⟩
  · intro x y sx sy hxy
    rcases em (P x) with px | px
    · exact Or.inl px
    rcases em (P y) with py | py
    · exact Or.inr py
    obtain ⟨J, xy, bx, by'⟩ := witness _ (u.meet hxy (u.meet (block x px) (block y py)))
    have j := J.property.1
    have liftBlock : ∀ z, (∀ K : X, Sub J.val K.val → ¬ K.val z) →
        ∀ K, Proper S K → Sub J.val K → (∀ r, K r → ¬ M r) → ¬ K z :=
      fun z bz K k jk avoid =>
        bz ⟨K, k, (fun r ir => jk r (J.property.2.1 r ir)), avoid⟩ jk
    obtain ⟨a, b, ha, sb, mab⟩ := extension_obstruction em s j m sx (liftBlock x bx)
    obtain ⟨c, d, hc, sd, mcd⟩ := extension_obstruction em s j m sy (liftBlock y by')
    apply False.elim
    refine J.property.2.2 _ ?_ (mm _ _ mab mcd)
    rw [show (a + b*x)*(c + d*y) = (c + d*y)*a + (b*x)*c + (b*d)*(x*y) by ring]
    exact j.add (j.add (j.mul (s.add (j.sub c hc) (s.mul sd sy)) ha)
      (j.mul (s.mul sb sx) hc)) (j.mul (s.mul sb sd) xy)
  · intro x hx
    exact u.up u.top (fun J _ => J.property.2.1 x hx)
  · intro x hx
    obtain ⟨J, hj⟩ := witness _ hx
    exact J.property.2.2 x hj

end ChoiceFree

open OMA.S_mo_121887
namespace ChoiceFree

/-- If two primes share a prime below them, no pair of disjoint basic
opens can separate them. -/
private theorem equal_of_subprime {R : Type} [CommRing R] {S P Q J : Pred R}
    (sep : Hausdorff S) (hp : Prime S P) (hq : Prime S Q) (hj : Prime S J)
    (jp : Sub J P) (jq : Sub J Q) (ne : P ≠ Q) : False := by
  obtain ⟨x, y, _, _, nx, ny, cover⟩ := sep P Q hp hq ne
  exact (cover J hj).elim (fun h => nx (jp x h)) (fun h => ny (jq y h))

/-- Form the multiplicative set of products x*y with x outside P and y
outside Q. If it misses zero, a prime below both would force equality
by maximality. Conversely, extend a proper ideal to a prime and use
separation to rule out a strict inclusion of primes. -/
theorem PITtoLaw (em : ∀ p : Prop, p ∨ ¬p) : PIT → SpectrumLaw := by
  intro pit R _ _ S ringS
  constructor
  · intro dim P Q hp hq ne
    let M : Pred R := fun z =>
      ∃ x y, S x ∧ S y ∧ ¬ P x ∧ ¬ Q y ∧ x*y = z
    have msub : Sub M S := by
      rintro _ ⟨x, y, sx, sy, _, _, rfl⟩
      exact ringS.mul sx sy
    have mone : M 1 :=
      ⟨1, 1, ringS.one, ringS.one, hp.one, hq.one, one_mul 1⟩
    have mmul : ∀ z w, M z → M w → M (z*w) := by
      rintro _ _ ⟨x, y, sx, sy, nx, ny, rfl⟩ ⟨u, v, su, sv, nu, nv, rfl⟩
      refine ⟨x*u, y*v, ringS.mul sx su, ringS.mul sy sv, ?_, ?_, mul_mul_mul_comm x u y v⟩
      · exact fun h => (hp.split sx su h).elim nx nu
      · exact fun h => (hq.split sy sv h).elim ny nv
    rcases em (M 0) with hz | hz
    · obtain ⟨x, y, sx, sy, nx, ny, xy⟩ := hz
      refine ⟨x, y, sx, sy, nx, ny, fun J hj => hj.split sx sy ?_⟩
      rw [xy]
      exact hj.zero
    · have zero : Proper S (fun x => x = 0) := by
        refine ⟨?_, rfl, one_ne_zero, ?_, ?_⟩
        · rintro _ rfl
          exact ringS.zero
        · rintro _ _ rfl rfl
          exact add_zero _
        · rintro x _ _ rfl
          exact mul_zero x
      obtain ⟨J, hj, _, disj⟩ :=
        pit R S ringS _ M zero msub mone mmul (by rintro _ rfl; exact hz)
      have jp : Sub J P := by
        intro x hx
        exact (em (P x)).elim id fun nx =>
          False.elim (disj x hx ⟨x, 1, hj.sub x hx, ringS.one, nx, hq.one, mul_one x⟩)
      have jq : Sub J Q := by
        intro y hy
        exact (em (Q y)).elim id fun ny =>
          False.elim (disj y hy ⟨1, y, ringS.one, hj.sub y hy, hp.one, ny, one_mul y⟩)
      have pj := dim J hj P hp.toProper jp
      have qj := dim J hj Q hq.toProper jq
      exact False.elim (ne (funext fun x =>
        propext ⟨fun h => jq x (pj x h), fun h => jp x (qj x h)⟩))
  · intro sep P hp I hi pi
    obtain ⟨Q, hq, iq, _⟩ :=
      pit R S ringS I (fun x => x = 1) hi
        (by rintro _ rfl; exact ringS.one) rfl
        (by rintro _ _ rfl rfl; exact one_mul 1)
        (by rintro _ h rfl; exact hi.one h)
    rcases em (P = Q) with rfl | ne
    · exact iq
    · exact False.elim (equal_of_subprime sep hp hq hp (fun _ h => h)
        (fun x h => iq x (pi x h)) ne)

end ChoiceFree

namespace ChoiceFree

private theorem remainder (x : ℤ) (p : ℕ) (hp : 0 < p) :
    ∃ r : Fin p, (r.val : ℤ) = x % p := by
  have pos : 0 < (p : ℤ) := Int.ofNat_lt.mpr hp
  have nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (Int.ne_of_gt pos)
  exact ⟨⟨_, (Int.toNat_lt nonneg).mpr (Int.emod_lt_of_pos x pos)⟩,
    Int.toNat_of_nonneg nonneg⟩

theorem cubeMod (n : ℤ) : ∃ k : ℤ, n ^ 3 - n = 6 * k := by
  change (6 : ℤ) ∣ n ^ 3 - n
  have table : ∀ z : Fin 6, let r : ℤ := z.val
                            (r * r % 6 * r % 6 - r) % 6 = 0 := by decide
  obtain ⟨z, hz⟩ := remainder n 6 (by decide)
  change (z.val : ℤ) = n % 6 at hz
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.pow_succ, Int.pow_succ, Int.pow_one,
      Int.mul_emod, Int.mul_emod n n, ← hz]
  exact table z

private theorem primeTable (p : ℕ) (hp : 0 < p)
    (table : ∀ r s : Fin p, (r.val : ℤ) * s.val % p = 0 →
        (r.val : ℤ) = 0 ∨ (s.val : ℤ) = 0) :
    ∀ x y : ℤ, (p : ℤ) ∣ x * y → (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  intro x y h
  obtain ⟨r, hr⟩ := remainder x p hp
  obtain ⟨s, hs⟩ := remainder y p hp
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod, ← hr, ← hs] at h
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, ← hr, ← hs]
  exact table r s h

theorem primeMod (p : ℤ) (hp : p = 2 ∨ p = 3) :
    (¬ p ∣ 1) ∧ (∀ x y : ℤ, p ∣ x * y → p ∣ x ∨ p ∣ y) := by
  rcases hp with rfl | rfl
  · exact ⟨by decide, primeTable 2 (by decide) (by decide)⟩
  · exact ⟨by decide, primeTable 3 (by decide) (by decide)⟩

theorem distinctMod : ¬ (3 : ℤ) ∣ 2 := by decide

end ChoiceFree

open OMA.S_mo_121887
namespace ChoiceFree
variable {X K : Type} [Field K] {F : Pred (Pred X)}

private theorem hasPoint (em : ∀ p : Prop, p ∨ ¬p) (h : FilterOn F)
    {A : Pred X} (ha : F A) : ∃ i, A i := by
  rcases em (∃ i, A i) with ok | bad
  · exact ok
  · exact (h.bot (h.up ha (fun i ai => bad ⟨i, ai⟩))).elim

private theorem intFn (h : FilterOn F) (z : ℤ) : Res F K (fun _ => z) := by
  refine ⟨z, h.up h.top ?_⟩
  intro i _
  exact ⟨0, by rw [mul_zero, add_zero]⟩

private theorem vanishes (h : FilterOn F) {f : X → K}
    (hz : F (fun i => f i = 0)) : Res F K f := by
  refine ⟨0, h.up hz ?_⟩
  intro i hi
  exact ⟨0, by rw [mul_zero, add_zero, Int.cast_zero]; exact hi⟩

private theorem sixFn (h : FilterOn F) : Res F K (fun _ => 6) := by
  have ok := intFn (K := K) h 6
  rw [Int.cast_ofNat] at ok
  exact ok

theorem resRing (h : FilterOn F) : RingPart (Res F K) := by
  constructor
  · exact vanishes h (h.up h.top (fun _ _ => rfl))
  · have ok := intFn (K := K) h 1
    rw [Int.cast_one] at ok
    exact ok
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, h.up (h.meet ha hb) ?_⟩
    rintro i ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨x+y, ?_⟩
    rw [Pi.add_apply, hx, hy, ← Int.cast_add]
    exact congrArg (fun n : ℤ => (n : K)) (by ring)
  · rintro f ⟨a, ha⟩
    refine ⟨-a, h.up ha ?_⟩
    rintro i ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    rw [Pi.neg_apply, hx, ← Int.cast_neg]
    exact congrArg (fun n : ℤ => (n : K)) (by ring)
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a*b, h.up (h.meet ha hb) ?_⟩
    rintro i ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨a*y+b*x+6*x*y, ?_⟩
    rw [Pi.mul_apply, hx, hy, ← Int.cast_mul]
    exact congrArg (fun n : ℤ => (n : K)) (by ring)

/-- Each coordinate supplies a point of the spectrum. -/
private theorem atPoint (em : ∀ p : Prop, p ∨ ¬p) (h : FilterOn F) (i : X) :
    Prime (Res F K) (fun f => Res F K f ∧ f i = 0) := by
  have r := resRing (K := K) h
  refine ⟨⟨fun _ h => h.1, ⟨r.zero, rfl⟩, fun c => one_ne_zero c.2, ?_, ?_⟩, ?_⟩
  · rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨r.add hf hg, by rw [Pi.add_apply, hf', hg', add_zero]⟩
  · rintro f g hf ⟨hg, hg'⟩
    exact ⟨r.mul hf hg, by rw [Pi.mul_apply, hg', mul_zero]⟩
  · rintro f g hf hg ⟨_, e⟩
    rw [Pi.mul_apply] at e
    rcases em (f i = 0) with yes | no
    · exact Or.inl ⟨hf, yes⟩
    refine Or.inr ⟨hg, ?_⟩
    rw [← one_mul (g i), ← Field.mul_inv_cancel _ no, mul_comm (f i), mul_assoc, e, mul_zero]

/-- A basic open at either endpoint contains all coordinates in a member of F. -/
private theorem openLarge (h : FilterOn F) (p : ℤ) {f : X → K}
    (hf : Res F K f) (hn : ¬ AtMod F K p f) [CharZero K] (hp : p ∣ 6) :
    F (fun i => f i ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  refine h.up ha ?_
  rintro i ⟨z, hz⟩ eq
  have az : a + 6*z = 0 := Int.cast_injective (α := K) (hz.symm.trans (eq.trans Int.cast_zero.symm))
  have pa : p ∣ a := by
    have d := Int.dvd_sub (show p ∣ a+6*z by rw [az]; exact ⟨0,(mul_zero _).symm⟩)
      (Int.dvd_mul_of_dvd_left (c := z) hp)
    rw [add_sub_cancel_right] at d
    exact d
  apply hn
  refine ⟨⟨a,ha⟩, h.up ha ?_⟩
  rintro j ⟨b,hb⟩
  exact ⟨a+6*b, hb, Int.dvd_add pa (Int.dvd_mul_of_dvd_left hp)⟩

theorem notHaus [CharZero K] (em : ∀ p : Prop, p ∨ ¬p) (h : FilterOn F)
    (p : Prime (Res F K) (AtMod F K 2)) (q : Prime (Res F K) (AtMod F K 3))
    (ne : AtMod F K 2 ≠ AtMod F K 3) : ¬ Hausdorff (Res F K) := by
  intro haus
  obtain ⟨x,y,hx,hy,nx,ny,cover⟩ := haus _ _ p q ne
  obtain ⟨i, ix, iy⟩ := hasPoint em h
    (h.meet (openLarge h 2 hx nx (by decide)) (openLarge h 3 hy ny (by decide)))
  exact (cover _ (atPoint em h i)).elim (fun w => ix w.2) (fun w => iy w.2)

end ChoiceFree

open OMA.S_mo_121887
namespace ChoiceFree

/-- Divisibility at one point of a fixed residue class propagates to the whole class. -/
theorem endpoint_class {X K : Type} [Field K] {F : Pred (Pred X)}
    (h : FilterOn F) {p : ℤ} (hp : p ∣ 6) {f : X → K} {a b : ℤ}
    (ha : F (fun i => ∃ c : ℤ, f i = ((a + 6 * c : ℤ) : K)))
    (hb : p ∣ a + 6 * b) : AtMod F K p f := by
  refine ⟨⟨a, ha⟩, h.up ha ?_⟩
  rintro i ⟨c, hc⟩
  have pa : p ∣ a := by
    have sub := Int.dvd_sub hb (show p ∣ 6 * b from Int.dvd_mul_of_dvd_left hp)
    rw [add_sub_cancel_right] at sub
    exact sub
  exact ⟨a + 6 * c, hc, Int.dvd_add pa (Int.dvd_mul_of_dvd_left hp)⟩

theorem endpoint (em : ∀ p : Prop, p ∨ ¬p) {X K : Type} [Field K] [CharZero K]
    {F : Pred (Pred X)} (h : FilterOn F) (hR : RingPart (Res F K))
    (p : ℤ) (hp : p = 2 ∨ p = 3) : Prime (Res F K) (AtMod F K p) := by
  have six : p ∣ 6 := by rcases hp with rfl | rfl <;> decide
  refine ⟨⟨fun _ hx => hx.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨hR.zero, h.up h.top (fun _ _ => ⟨0, ?_, Int.dvd_zero p⟩)⟩
    exact (Int.cast_zero (R := K)).symm
  · intro hone
    refine h.bot (h.up hone.2 ?_)
    rintro i ⟨z, hz, dz⟩
    have e : (1 : K) = (z : K) := hz
    have ez : (1 : ℤ) = z := Int.cast_injective (α := K) (Int.cast_one.trans e)
    exact (primeMod p hp).1 (ez.symm ▸ dz)
  · rintro f g ⟨rf, df⟩ ⟨rg, dg⟩
    refine ⟨hR.add rf rg, h.up (h.meet df dg) ?_⟩
    rintro i ⟨⟨a, ha, da⟩, ⟨b, hb, db⟩⟩
    refine ⟨a+b, ?_, Int.dvd_add da db⟩
    change f i + g i = _
    rw [ha, hb, Int.cast_add]
  · rintro f g rf ⟨rg, dg⟩
    refine ⟨hR.mul rf rg, ?_⟩
    obtain ⟨a, ha⟩ := rf
    refine h.up (h.meet ha dg) ?_
    rintro i ⟨⟨b, hb⟩, ⟨c, hc, dc⟩⟩
    refine ⟨(a + 6*b) * c, ?_, Int.dvd_mul_of_dvd_right dc⟩
    change f i * g i = _
    rw [hb, hc, Int.cast_mul]
  · rintro f g ⟨a, ha⟩ ⟨c, hc⟩ ⟨_, dfg⟩
    have somePoint : ∀ A, F A → ∃ i, A i := by
      intro A fa
      rcases em (∃ i, A i) with e | e
      · exact e
      exact False.elim (h.bot (h.up fa (fun i hi => e ⟨i, hi⟩)))
    obtain ⟨i, ⟨b, hb⟩, ⟨d, hd⟩, z, hz, dz⟩ :=
      somePoint _ (h.meet ha (h.meet hc dfg))
    change f i * g i = (z : K) at hz
    rw [hb, hd, ← Int.cast_mul] at hz
    have eq := Int.cast_injective (α := K) hz
    rw [← eq] at dz
    rcases (primeMod p hp).2 _ _ dz with df | dg
    · exact Or.inl (endpoint_class h six ha df)
    · exact Or.inr (endpoint_class h six hc dg)

theorem endpoints_ne {X K : Type} [Field K] [CharZero K] {F : Pred (Pred X)}
    (h : FilterOn F) : AtMod F K 2 ≠ AtMod F K 3 := by
  intro eq
  let f : X → K := fun _ => ((2 : ℤ) : K)
  have two : AtMod F K 2 f := by
    refine ⟨⟨2, h.up h.top (fun i _ => ⟨0, ?_⟩)⟩,
      h.up h.top (fun i _ => ⟨2, rfl, Int.dvd_refl 2⟩)⟩
    rw [Int.mul_zero, Int.add_zero]
  rw [eq] at two
  refine h.bot (h.up two.2 ?_)
  rintro i ⟨z, hz, dz⟩
  have ez : (2 : ℤ) = z := Int.cast_injective (α := K) hz
  exact distinctMod (ez.symm ▸ dz)

end ChoiceFree

open OMA.S_mo_121887

namespace ChoiceFree

theorem cubeTail {X K : Type} [Field K] [CharZero K] {F : Pred (Pred X)}
    (h : FilterOn F) {f : X → K} (hf : Res F K f) :
    ∃ w, Res F K w ∧ w * (fun _ : X => (6 : K)) =
      (f * f * f + -f) * (f * f * f + -f) := by
  let _ : Inv K := Field.toInv
  have six : (6 : K) ≠ 0 := by norm_num
  have regroup (x y z : K) : x * y * (x * y) * z = (0 + x * (y * y)) * (x * z) := by ring
  let g := f * f * f + -f
  refine ⟨fun i => g i * g i * (6 : K)⁻¹, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hf
    refine ⟨0, h.up ha ?_⟩
    intro i hi
    obtain ⟨b, hb⟩ := hi
    obtain ⟨k, hk⟩ := cubeMod (a + 6 * b)
    have hg : g i = 6 * (k : K) := by
      change f i * f i * f i + -f i = 6 * (k : K)
      have hcast := congrArg (fun n : ℤ => (n : K)) hk
      rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at hcast
      rw [hb, ← hcast]
      ring
    refine ⟨k * k, ?_⟩
    change g i * g i * (6 : K)⁻¹ = ((0 + 6 * (k * k) : ℤ) : K)
    rw [hg, Int.cast_add, Int.cast_zero, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
    calc
      _ = (0 + 6 * ((k : K) * k)) * (6 * (6 : K)⁻¹) := regroup _ _ _
      _ = _ := by rw [Field.mul_inv_cancel _ six, mul_one]
  · funext i
    change g i * g i * (6 : K)⁻¹ * 6 = g i * g i
    rw [mul_assoc, mul_comm ((6 : K)⁻¹), Field.mul_inv_cancel _ six, mul_one]

end ChoiceFree

open OMA.S_mo_121887
namespace ChoiceFree

/-- If each element is regular modulo P then the integral domain
modulo P is a field. We work directly with the ideals. -/
private theorem maxRegular {R : Type} [CommRing R] {S P : Pred R}
    (ringS : RingPart S) (hp : Prime S P)
    (reg : ∀ f, S f → ∃ g, S g ∧ P ((g*f + -1)*f)) : Maximal S P := by
  intro J hj incl f hf
  have sf := hj.sub _ hf
  obtain ⟨g,hg,eg⟩ := reg f sf
  rcases hp.split (ringS.add (ringS.mul hg sf) (ringS.neg ringS.one)) sf eg with h | h
  · have bad := hj.add (hj.mul hg hf) (hj.mul (ringS.neg ringS.one) (incl _ h))
    rw [show g*f + -1 * (g*f + -1) = 1 by ring] at bad
    exact (hj.one bad).elim
  · exact h

variable {X K : Type} [Field K] {F : Pred (Pred X)} {P : Pred (X → K)}

/-- A prime containing the constant six is maximal. -/
private theorem maxSix [CharZero K] (h : FilterOn F) (hp : Prime (Res F K) P)
    (six : P (fun _ => 6)) : Maximal (Res F K) P := by
  have r := resRing (K := K) h
  apply maxRegular r hp
  intro f hf
  obtain ⟨w, hw, ew⟩ := cubeTail h hf
  have aux := hp.mul hw six
  rw [ew] at aux
  have hh := r.add (r.mul (r.mul hf hf) hf) (r.neg hf)
  refine ⟨f, hf, ?_⟩
  rw [show (f*f + -1)*f = f*f*f + -f by ring]
  exact (hp.split hh hh aux).elim id id

/-- Outside the filter, a function can be inverted point by point
wherever it is nonzero, without imposing any congruence condition. -/
private theorem maxAway (dec : ∀ p : Prop, Decidable p)
    (h : FilterOn F) (hp : Prime (Res F K) P)
    {a : X → K} (hz : F (fun i => a i = 0)) (na : ¬ P a) :
    Maximal (Res F K) P := by
  let _ := dec
  let _ : Inv K := Field.toInv
  have r := resRing (K := K) h
  apply maxRegular r hp
  intro f hf
  let g := fun i => if a i = 0 then (0 : K) else (f i)⁻¹
  have hg : Res F K g := by
    apply vanishes h
    exact h.up hz (fun i hi => if_pos hi)
  refine ⟨g, hg, ?_⟩
  have eq : a * ((g*f + -1)*f) = 0 := by
    funext i
    change a i * ((g i * f i + -1)*f i) = 0
    rcases dec (a i = 0) with han | ha
    · rcases dec (f i = 0) with hfn | hfi
      · unfold g
        rw [if_neg han, mul_comm ((f i)⁻¹), Field.mul_inv_cancel _ hfn, add_neg_cancel,
          zero_mul, mul_zero]
      · rw [hfi, mul_zero, mul_zero]
    · rw [ha, zero_mul]
  have mem : P (a * ((g*f + -1)*f)) := eq.symm ▸ hp.zero
  exact (hp.split (vanishes h hz) (r.mul (r.add (r.mul hg hf) (r.neg r.one)) hf) mem).resolve_left na

end ChoiceFree

open OMA.S_mo_121887
namespace ChoiceFree

/-- The indicator itself need not be in the ring. Multiplying by six
makes every indicator available, even for sets not decided by F. -/
theorem extractUltra (dec : ∀ p : Prop, Decidable p)
    {X K : Type} [Field K] [CharZero K] {F : Pred (Pred X)}
    (h : FilterOn F) {P : Pred (X → K)}
    (hp : Prime (Res F K) P) (nm : ¬ Maximal (Res F K) P) :
    ∃ U, Ultra U ∧ Sub F U := by
  let _ := dec
  let c := fun _ : X => (6 : K)
  let e := fun (A : Pred X) (i : X) => if A i then (6 : K) else 0
  have sc : Res F K c := sixFn h
  have nc : ¬ P c := fun pc => nm (maxSix h hp pc)
  have se (A : Pred X) : Res F K (e A) := by
    refine ⟨0, h.up h.top ?_⟩
    intro i _
    rcases dec (A i) with hn | ha
    · exact ⟨0, by unfold e; rw [if_neg hn, mul_zero, add_zero, Int.cast_zero]⟩
    · exact ⟨1, by unfold e; rw [if_pos ha, mul_one, zero_add, Int.cast_ofNat]⟩
  have inside {f : X → K} (hz : F (fun i => f i = 0)) : P f := by
    rcases dec (P f) with no | yes
    · exact (nm (maxAway dec h hp hz no)).elim
    · exact yes
  let U : Pred (Pred X) := fun A => ¬ P (e A)
  have inc : Sub F U := by
    intro A ha pa
    have r := resRing (K := K) h
    have rest : P (c + -e A) := by
      apply inside
      apply h.up ha
      intro i hi
      change 6 + -(if A i then (6 : K) else 0) = 0
      rw [if_pos hi, add_neg_cancel]
    have bad := hp.add rest pa
    rw [add_assoc, neg_add_cancel, add_zero] at bad
    exact nc bad
  have closed : FilterOn U := by
    refine ⟨inc _ h.top, ?_, ?_, ?_⟩
    · intro hu
      apply hu
      apply inside
      exact h.up h.top (fun _ _ => if_neg (fun v => v))
    · intro A B hu ab pb
      have eq : e A * e B = e A * c := by
        funext i
        change e A i * e B i = e A i * 6
        unfold e
        rcases dec (A i) with hn | ha
        · rw [if_neg hn, zero_mul, zero_mul]
        · rw [if_pos (ab i ha)]
      have bad := hp.mul (se A) pb
      rw [eq] at bad
      exact (hp.split (se A) sc bad).elim hu nc
    · intro A B ua ub pab
      have eq : c * e (fun i => A i ∧ B i) = e A * e B := by
        funext i
        change 6 * (if A i ∧ B i then (6 : K) else 0) = e A i * e B i
        unfold e
        rcases dec (A i) with na | ha
        · rw [if_neg (fun h => na h.1), if_neg na, mul_zero, zero_mul]
        rcases dec (B i) with nb | hb
        · rw [if_neg (fun h => nb h.2), if_neg nb, mul_zero, mul_zero]
        · rw [if_pos ⟨ha,hb⟩, if_pos ha, if_pos hb]
      have bad := hp.mul sc pab
      rw [eq] at bad
      exact (hp.split (se A) (se B) bad).elim ua ub
  refine ⟨U, ⟨closed, ?_⟩, inc⟩
  intro A
  rcases dec (P (e A)) with na | pa
  · exact Or.inl na
  right
  intro pn
  have eq : e A + e (fun i => ¬ A i) = c := by
    funext i
    change (if A i then (6 : K) else 0) + (if ¬ A i then (6 : K) else 0) = 6
    rcases dec (A i) with no | yes
    · rw [if_neg no, if_pos no, zero_add]
    · rw [if_pos yes, if_neg (fun h => h yes), add_zero]
  exact nc (eq ▸ hp.add pa pn)

end ChoiceFree

open OMA.S_mo_121887
namespace ChoiceFree

/-- A function vanishing on a U-large set cannot have odd residue on
an F-large set, since both sets belong to U. -/
private theorem vanishing_even {X K : Type} [Field K] [CharZero K]
    {F U : Pred (Pred X)} (h : FilterOn F) (u : FilterOn U) (incl : Sub F U)
    {f : X → K} (hf : Res F K f) (zero : U (fun i => f i = 0)) :
    AtMod F K 2 f := by
  refine ⟨hf, ?_⟩
  obtain ⟨a, ha⟩ := hf
  have six (b : ℤ) : (2 : ℤ) ∣ 6*b := Int.dvd_mul_of_dvd_left (by decide)
  have even : 2 ∣ a := by
    by_cases he : 2 ∣ a
    · exact he
    refine False.elim (u.bot (u.up (u.meet (incl _ ha) zero) ?_))
    rintro i ⟨⟨b, hb⟩, hz⟩
    have eq : a + 6*b = 0 := Int.cast_eq_zero.mp (hb.symm.trans hz)
    have hd : 2 ∣ a + 6*b := eq.symm ▸ Int.dvd_zero 2
    have diff := Int.dvd_sub hd (six b)
    rw [Int.add_sub_cancel] at diff
    exact he diff
  apply h.up ha
  rintro i ⟨b, hb⟩
  exact ⟨_, hb, Int.dvd_add even (six b)⟩

/-- The kernel of evaluation modulo U is prime. It is strictly below
the prime at 2, since the constant function 2 never vanishes. -/
theorem fromUltra {X K : Type} [Field K] [CharZero K] {F U : Pred (Pred X)}
    (h : FilterOn F) (hu : Ultra U) (incl : Sub F U)
    (h2 : Prime (Res F K) (AtMod F K 2)) : ¬ DimZero (Res F K) := by
  obtain ⟨u, ultra⟩ := hu
  let P : Pred (X → K) := fun f => AtMod F K 2 f ∧ U (fun i => f i = 0)
  have primeP : Prime (Res F K) P := by
    refine ⟨⟨fun _ hf => hf.1.1, ⟨h2.zero, u.up u.top (fun _ _ => rfl)⟩,
      fun h1 => h2.one h1.1, ?_, ?_⟩, ?_⟩
    · intro f g hf hg
      refine ⟨h2.add hf.1 hg.1, u.up (u.meet hf.2 hg.2) ?_⟩
      intro i hi
      rw [Pi.add_apply, hi.1, hi.2, add_zero]
    · intro f g hf hg
      refine ⟨h2.mul hf hg.1, u.up hg.2 ?_⟩
      intro i hi
      rw [Pi.mul_apply, hi, mul_zero]
    · intro f g hf hg hfg
      rcases ultra (fun i => f i = 0) with zf | nf
      · exact Or.inl ⟨vanishing_even h u incl hf zf, zf⟩
      have zg : U (fun i => g i = 0) := by
        apply u.up (u.meet hfg.2 nf)
        rintro i ⟨hi, ni⟩
        change f i * g i = 0 at hi
        have cancel := inv_mul_cancel_left₀ ni (g i)
        rw [hi, mul_zero] at cancel
        exact cancel.symm
      exact Or.inr ⟨vanishing_even h u incl hg zg, zg⟩
  let two : X → K := fun _ => ((2 : ℤ) : K)
  have ht : AtMod F K 2 two := by
    refine ⟨⟨2, h.up h.top (fun _ _ => ⟨0, ?_⟩)⟩,
      h.up h.top (fun _ _ => ⟨2, rfl, Int.dvd_refl 2⟩)⟩
    rw [Int.mul_zero, Int.add_zero]
  intro dim
  have vanish := (dim P primeP _ h2.toProper (fun _ hf => hf.1) two ht).2
  have nz : ((2 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  exact u.bot (u.up vanish (fun _ hx => nz hx))

end ChoiceFree

open OMA.S_mo_121887 ChoiceFree

theorem OMA.solution : type_of% @OMA.S_mo_121887.main := by
  intro dec K _ _
  have em (p : Prop) : p ∨ ¬p := by
    rcases dec p with no | yes
    · exact Or.inr no
    · exact Or.inl yes
  have witness (X : Type) (F : Pred (Pred X)) (h : FilterOn F) :
      RingPart (Res F K) ∧ ¬ Hausdorff (Res F K) ∧
      (¬ DimZero (Res F K) ↔ ∃ U, Ultra U ∧ Sub F U) := by
    have r := resRing (K := K) h
    have p := endpoint em h r 2 (.inl rfl)
    have q := endpoint em h r 3 (.inr rfl)
    refine ⟨r, notHaus em h p q (endpoints_ne h), ?_, ?_⟩
    · intro nd
      rcases em (∃ U, Ultra U ∧ Sub F U) with ok | no
      · exact ok
      apply False.elim
      apply nd
      intro P hp
      rcases em (Maximal (Res F K) P) with yes | nm
      · exact yes
      · exact (no (extractUltra dec h hp nm)).elim
    · rintro ⟨U, hu, incl⟩
      exact fromUltra h hu incl p
  have back : Forward → UFT := by
    intro fw X F h
    obtain ⟨r, bad, correspondence⟩ := witness X F h
    obtain ⟨i, _⟩ := hasPoint em h h.top
    let _ : Nontrivial (X → K) :=
      ⟨⟨0, 1, fun e => zero_ne_one (congrFun e i)⟩⟩
    exact correspondence.mp (fun d => bad (fw _ _ r d))
  have toFw : SpectrumLaw → Forward := fun law R _ _ S hr => (law R S hr).mp
  have toLaw : UFT → SpectrumLaw := fun u => PITtoLaw em (UFTtoPIT em u)
  exact ⟨⟨fun law => back (toFw law), toLaw⟩, ⟨back, fun u => toFw (toLaw u)⟩, witness⟩
