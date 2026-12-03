import Mathlib

/-!
# Computing representations from a polynomial character of U(n)

Source: https://math.stackexchange.com/questions/5042704

For a genuine character the Schur multiplicities are nonnegative. Take that many
copies of each block and place them on the diagonal. In the general Schur-module
algorithm the word matrix below is the tensor power. Its equivariance under place
permutations gives equivariance under every row symmetrizer, column antisymmetrizer
and their product. Its derivative is the sum with one Lie algebra insertion. Thus
one may restrict to the image of the Young symmetrizer, using any orthonormal
basis obtained from its independent columns (Fulton–Harris, *Representation
Theory*, Thm. 6.3). This verifies the compression for arbitrary degree and rank,
including its matrix entries and derived representation. The torus trace is a
finite sum over words fixed by each place permutation, divided by the scalar h
by which the Young symmetrizer acts on its image. Here h is the product of hook
lengths (C. Raicu, https://www3.nd.edu/~craicu/papers/yngsymm.pdf, §2.2). On that irreducible image the commuting endomorphisms are scalars.

For the requested practical case, the two-row partition (b+d,b) gives the block
det^b Sym^d. The basis indexed by j consists of x^(d-j)y^j. The double binomial
sum computes its entire matrix: accumulate each summand in the row given by its
y exponent. The torus weights give precisely the two-variable Schur polynomial.
The swap is signed reversal. For the complexified diagonal Lie algebra one
gets eigenvalues (b+d-j)u+(b+j)v. Skew-Hermitian diagonal matrices correspond
to purely imaginary u and v. See Teleman, *Representation Theory*, §22,
https://math.berkeley.edu/~teleman/math/RepThry.pdf .

Uses: #439937 (the standard Schur module and two-row construction).
-/

namespace OMA.S_mse_5042704

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Word (n k : ℕ) := Fin k → Fin n

noncomputable def tensor {n : ℕ} (k : ℕ) (A : Square n) :
    Matrix (Word n k) (Word n k) ℂ := fun u v => ∏ i, A (u i) (v i)

noncomputable def place {n k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Matrix (Word n k) (Word n k) ℂ := fun u v => if u ∘ σ = v then 1 else 0

/-- The action of an arbitrary element of the symmetric group algebra. The
row-symmetrizer times column-antisymmetrizer, in either order, is such an element. -/
noncomputable def slotSum {n k : ℕ} (a : Equiv.Perm (Fin k) → ℂ) :
    Matrix (Word n k) (Word n k) ℂ := ∑ σ, a σ • place σ

/-- The tensor entry of the first-order variation at the identity. -/
noncomputable def insertion {n k : ℕ} (H : Square n) : Matrix (Word n k) (Word n k) ℂ := fun u v =>
  ∑ i, H (u i) (v i) * ∏ l ∈ Finset.univ.erase i, (1 : Square n) (u l) (v l)

abbrev Form := ℂ → ℂ → ℂ

noncomputable def mon (p q : ℕ) : Form := fun x y => x^p * y^q

noncomputable def act (b : ℕ) (A : Square 2) (f : Form) : Form := fun x y =>
  A.det^b * f (A 0 0*x + A 1 0*y) (A 0 1*x + A 1 1*y)

noncomputable def diagonal (u v : ℂ) : Square 2 := !![u, 0; 0, v]

noncomputable def swap : Square 2 := !![0, 1; 1, 0]

noncomputable def weight (A : Square 2) (p q k l : ℕ) : ℂ :=
  p.choose k * q.choose l * A 0 0^k * A 1 0^(p-k) * A 0 1^l * A 1 1^(q-l)

theorem main :
    (∀ {n k : ℕ} (A B : Square n), tensor k (A*B) = tensor k A * tensor k B) ∧
    (∀ {n k : ℕ} (A : Square n) (u v : Word n k) (σ : Equiv.Perm (Fin k)),
      tensor k A (u ∘ σ) (v ∘ σ) = tensor k A u v) ∧
    (∀ {n k : ℕ} (H : Square n) (u v : Word n k),
      HasDerivAt (fun z : ℂ => tensor k (1 + z • H) u v) (insertion H u v) 0) ∧
    (∀ {n k r : ℕ} (a : Equiv.Perm (Fin k) → ℂ)
      (Q D : Matrix (Word n k) (Fin r) ℂ)
      (hbasis : slotSum a * D = Q) (himage : (Q*Q.conjTranspose)*slotSum a = slotSum a)
      (hortho : Q.conjTranspose*Q = 1),
      (Q.conjTranspose*tensor k (1 : Square n)*Q = 1) ∧
      (∀ A B : Square n, Q.conjTranspose*tensor k (A*B)*Q =
        (Q.conjTranspose*tensor k A*Q)*(Q.conjTranspose*tensor k B*Q)) ∧
      (∀ H : Square n, ∀ i j : Fin r, HasDerivAt
        (fun z : ℂ => (Q.conjTranspose*tensor k ((1 : Square n)+z • H)*Q : Square r) i j)
        ((Q.conjTranspose*insertion (k := k) H*Q) i j) 0) ∧
      (∀ h : ℂ, slotSum a*Q = h • Q → ∀ z : Fin n → ℂ,
        h*(Q.conjTranspose*tensor k (Matrix.diagonal z)*Q).trace =
          ∑ u : Word n k, (∏ i, z (u i)) * ∑ σ : Equiv.Perm (Fin k),
            (if u ∘ σ = u then a σ else 0)) ∧
      (∀ U : Square n, U.conjTranspose*U = 1 →
        (Q.conjTranspose*tensor k U*Q).conjTranspose*(Q.conjTranspose*tensor k U*Q) = 1)) ∧
    (∀ (b : ℕ) (A B : Square 2) (f : Form), act b (A*B) f = act b A (act b B f)) ∧
    (∀ (b : ℕ) (f : Form), act b 1 f = f) ∧
    (∀ d, LinearIndependent ℂ (fun j : Fin (d+1) => mon (d-j) j)) ∧
    (∀ (b p q : ℕ) (A : Square 2) (x y : ℂ), act b A (mon p q) x y =
      A.det^b * ∑ k ∈ Finset.range (p+1), ∑ l ∈ Finset.range (q+1),
        weight A p q k l * mon (k+l) ((p-k)+(q-l)) x y) ∧
    (∀ (b p q : ℕ) (u v : ℂ), act b (diagonal u v) (mon p q) =
      ((u*v)^b*u^p*v^q) • mon p q) ∧
    (∀ b p q : ℕ, act b swap (mon p q) = ((-1 : ℂ)^b) • mon q p) ∧
    (∀ (b p q : ℕ) (H : Square 2) (x y : ℂ), HasDerivAt
      (fun z : ℂ => act b ((1 : Square 2)+z • H) (mon p q) x y)
      (b*(H 0 0+H 1 1)*x^p*y^q +
       p*x^(p-1)*y^q*(H 0 0*x+H 1 0*y) +
       q*x^p*y^(q-1)*(H 0 1*x+H 1 1*y)) 0) ∧
    (∀ (b p q : ℕ) (u v x y : ℂ), HasDerivAt
      (fun z : ℂ => act b (diagonal (1+z*u) (1+z*v)) (mon p q) x y)
      (((b+p : ℕ)*u + (b+q : ℕ)*v) * mon p q x y) 0) := by
  sorry

end OMA.S_mse_5042704
