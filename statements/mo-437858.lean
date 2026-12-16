import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Find

/-!
# Choice-free rearrangement to a Cantor real

Source: https://mathoverflow.net/questions/437858

Conditional convergence includes divergence of the sums of absolute values
to positive infinity, as in Berger and Bridges, Rearranging Series Constructively,
J.UCS 15 (2009), p. 3161. A Cantor real is represented by a rational Cauchy
sequence without a required modulus.

RationalGoal answers the rational-terms question. The target q is a single
representative of the requested Cantor real. The proof applies in particular
to the ordered additive group of rationals and assumes only Cauchyness of
the original sums and divergence of the absolute sums.

NegativeGoal gives a constructive obstruction for both Cantor-terms questions.
The original limit is zero and the requested limit is one. For any rearrangement
to one it constructs a rational representative of the given Dedekind real t.
Only the weak order on the ambient ring is used. With the choices in NegativeGoal,
such a representative would give a Cantor limit for the original fast Cauchy
sequence by taking reciprocals away from zero. The metamathematical application
uses Lubarsky, On the Cauchy Completeness of the Constructive Cauchy Reals,
Theorem 6.1, https://doi.org/10.1002/malq.200710007. The external independence
result and its model are outside the scope of the Lean statement.
-/

namespace OMA.S_mo_437858

namespace Rearrange

def sum {Q : Type} [Zero Q] [Add Q] (a : ℕ → Q) : ℕ → Q
  | 0 => 0
  | n+1 => sum a n + a n

variable {Q : Type} [AddCommGroup Q] [LinearOrder Q]

def cauchy (q : ℕ → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → q m < q n + ε

def infiniteMass (a : ℕ → Q) : Prop :=
  ∀ B : Q, ∃ N : ℕ, ∀ m, N ≤ m → B < sum (fun i => |a i|) m

def reaches (a q : ℕ → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
    sum a m < q n + ε ∧ q n < sum a m + ε

def RationalGoal : Prop :=
  ∀ (Q : Type) [AddCommGroup Q] [LinearOrder Q] [IsOrderedAddMonoid Q]
    [AddLeftStrictMono Q] [AddRightStrictMono Q],
    (∃ e : Q, 0 < e) → (∀ ε : Q, 0 < ε → ∃ d : Q, 0 < d ∧ d + d < ε) →
    ∀ a q : ℕ → Q, cauchy (sum a) → infiniteMass a → cauchy q →
      ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ reaches (a ∘ σ) q

end Rearrange

namespace Rearrange.Twin

variable {K : Type} [CommRing K] [PartialOrder K]

/-- A prescribed sequence of tolerances, for example the positive dyadic rationals. -/
def Near (x y b : K) : Prop := x ≤ y+b ∧ y ≤ x+b

def HasLimit (ε f : ℕ → K) (x : K) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → Near (f n) x (ε k)

def Cantor (Q : K → Prop) (ε : ℕ → K) (x : K) : Prop :=
  ∃ f : ℕ → K, (∀ n, Q (f n)) ∧ HasLimit ε f x

def Diverges (u : ℕ → K) : Prop :=
  ∀ B : K, ∃ N : ℕ, ∀ n, N ≤ n → B ≤ sum u n

def paired (a : ℕ → K) (i : ℕ) : K :=
  if i % 2 = 0 then a (i / 2) else -a (i / 2)

/-- A rearrangement of this particular Cantor-valued series from zero to one
would produce a single rational sequence converging to t. Take K to be the
Dedekind reals, Q the rational subring, ε k = 2^(-k), u j = 1/(j+1),
r j = 2^(1-j), t = 1/L, and c j a fast Cantor approximation to L in [1,2].
No total comparison of Dedekind reals is required. -/
def NegativeGoal : Prop :=
  ∀ (K : Type) [CommRing K] [PartialOrder K] [IsOrderedRing K]
    (Q : K → Prop), Q 0 → (∀ x y, Q x → Q y → Q (x+y)) →
    (∀ x, Q x → Q (-x)) → (∀ x y, Q x → Q y → Q (x*y)) →
    ∀ (ε : ℕ → K), (∀ k, 0 ≤ ε k) → (∀ k, ε (k+1) + ε (k+1) ≤ ε k) →
    ∀ (u : ℕ → K), (∀ j, Q (u j) ∧ 0 ≤ u j ∧ u j ≤ 1) →
    HasLimit ε u 0 → Diverges u →
    ∀ (t : K), 0 ≤ t → t ≤ 1 →
    ∀ (r c : ℕ → K), (∀ j, 0 ≤ r j) → (∀ j, r (j+1) ≤ r j) → HasLimit ε r 0 →
    (∀ j, Cantor Q ε (c j) ∧ 1 ≤ c j ∧ c j ≤ 1+1) →
    (∀ j, Near (t * c j) 1 (r j - r (j+1))) →
    let a := paired (fun j => u j * c j)
    (∀ i, Cantor Q ε (a i)) ∧ HasLimit ε (sum a) 0 ∧
    (∃ b : ℕ → K, (∀ i, 0 ≤ b i ∧ (a i = b i ∨ a i = -b i)) ∧ Diverges b) ∧
    (∀ σ : ℕ → ℕ, Function.Bijective σ → HasLimit ε (sum (a ∘ σ)) 1 → Cantor Q ε t)

end Rearrange.Twin

theorem main : Rearrange.RationalGoal ∧ Rearrange.Twin.NegativeGoal := by
  sorry

end OMA.S_mo_437858
