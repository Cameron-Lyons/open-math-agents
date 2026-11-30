import Rank34
import RankTwoSha
import ShaShortPair
import PositiveDualFamily

/-! Tests of the rational no-tower leaf on the two congruent-number models.
The descent, isogeny comparison and rank calculation are imported from their
signed certificates. The extra import ShaShortPair
import PositiveDualFamily.lean is available at
https://github.com/Cameron-Lyons/open-math-agents/blob/53284450a8f6f4e4add1ca0dc8999cd1b3dddd15/certificates/WeakBSD/ShaShortPair.lean. PositiveDualFamily.lean is at
https://github.com/Cameron-Lyons/open-math-agents/blob/703856db7bd2fe7be72d61dea606992b699d559d/certificates/WeakBSD/PositiveDualFamily.lean. -/
namespace ComplementTests
open WeierstrassCurve

abbrev short (a : ℚ) : Affine ℚ := ⟨0,0,0,a,0⟩

abbrev Outside (E : Affine ℚ) := ∀ p : ℕ, p.Prime → p%8=3 → ∀ v : VariableChange ℚ,
  E ≠ v • short (-(p:ℚ)) ∧ E ≠ v • short (4*(p:ℚ))

private theorem change_fourth {a b : ℚ} {v : VariableChange ℚ} (h : short a=v • short b) :
    a*(v.u:ℚ)^4=b := by
  have hc := congrArg WeierstrassCurve.c₄ h
  rw [variableChange_c₄] at hc
  have hz (d : ℚ) : (short d).c₄ = -48*d := by simp [c₄,b₂,b₄]; ring
  rw [hz,hz,Units.val_inv_eq_inv_val] at hc
  field_simp at hc
  linarith

/-- Both square-parameter families are in the precise complement at every
rational parameter: sign and the square class of a prime suffice. -/
theorem outside_pair (t : ℚ) : Outside (short (-t^2)) ∧ Outside (short (4*t^2)) := by
  have H (p : ℕ) (hp : p.Prime) (v : VariableChange ℚ) :
      ¬ (p:ℚ) = (t*(v.u:ℚ)^2)^2 := fun e =>
    hp.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨_,by simpa only [← pow_two] using e⟩)
  constructor <;> intro p hp _ v <;> constructor <;> intro eqn
  all_goals have h := change_fourth eqn
  all_goals have hpos : (0:ℚ)<p := by exact_mod_cast hp.pos
  · apply H p hp v
    linear_combination h
  · nlinarith [sq_nonneg (t*(v.u:ℚ)^2)]
  · nlinarith [sq_nonneg (t*(v.u:ℚ)^2)]
  · apply H p hp v
    linear_combination -h/4

private abbrev Tower (A : Type*) [AddCommGroup A] := ∃ x : ℕ → A,
  x 0≠0 ∧ (2:ℕ) • x 0=0 ∧ ∀ n,(2:ℕ) • x (n+1)=x n

/-- The signed descent computations on square parameters give two entire
families of curves inside this complement with no compatible tower. -/
theorem square_prime_cases (p : ℕ) (hp : p.Prime) (h8 : p%8=3) :
    Outside (short (-(p:ℚ)^2)) ∧ Outside (short (4*(p:ℚ)^2)) ∧
    ¬ Tower (short (-(p:ℚ)^2)).tateShafarevich ∧
    ¬ Tower (short (4*(p:ℚ)^2)).tateShafarevich := by
  obtain ⟨ha,hb⟩ := outside_pair (p:ℚ)
  refine ⟨ha,hb,?_,?_⟩
  · rintro ⟨x,hx,hh,_⟩
    exact hx (BSDQuarticFamily.congruentCurve_sha_dyadic_vanish p hp h8 1 _ (by simpa using hh))
  · rintro ⟨x,hx,hh,_⟩
    exact hx (BSDPositiveDualFamily.dyadic_zero p hp h8 1 _ (by simpa using hh))

/-- A certified positive-rank input to the exact complement and its
two-isogenous curve. The dual may have nonzero two-torsion in Sha, but its
full two-primary subgroup is killed by two. -/
theorem area34 :
    Outside Congruent34.E ∧ Outside (short 4624) ∧
    Module.finrank ℤ Congruent34.E.Point=2 ∧
    (∀ n (x : (short 4624).tateShafarevich), (2^n:ℕ) • x=0 → (2:ℕ) • x=0) ∧
    ¬ Tower Congruent34.E.tateShafarevich ∧ ¬ Tower (short 4624).tateShafarevich := by
  have h := outside_pair 34
  norm_num at h
  have h34 : ∀ n (x : Congruent34.E.tateShafarevich), (2^n:ℕ) • x=0 → x=0 :=
    Congruent34.dyadic_zero
  have dual := BSDShortDescent.dual_primary_killed_by_two (K:=ℚ) (-1156) (by norm_num) h34
  have he : (-4*(-1156):ℚ)=4624 := by norm_num
  rw [he] at dual
  refine ⟨h.1,h.2,Congruent34.rational_rank,dual,?_,?_⟩
  · rintro ⟨x,hne,hkill,_⟩
    exact hne (h34 1 _ (by simpa using hkill))
  · rintro ⟨x,hne,hkill,hstep⟩
    have h4 : (2^2:ℕ) • x 1=0 := by
      rw [pow_two,mul_nsmul,hstep 0,hkill]
    exact hne ((hstep 0).symm.trans (dual 2 _ h4))

#print axioms square_prime_cases
#print axioms outside_pair
#print axioms area34
end ComplementTests
