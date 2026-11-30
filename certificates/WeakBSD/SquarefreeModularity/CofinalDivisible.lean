import CofinalReduced
import CofinalCurveChecks

/-! Identify the infinite-height subgroup used in the sharp constant with
the largest p-divisible subgroup of the p-power torsion. -/
namespace CofinalDivisible
open CofinalReduced CofinalHeightIndex
noncomputable section
variable (A : Type*) [AddCommGroup A] (p : ℕ)
abbrev divisiblePart := primary A p ⊓ infiniteRange A p
def HasLifts (S : AddSubgroup A) := ∀ x ∈ S, ∃ y ∈ S, p • y = x

/-- Finite p-torsion lets an element of infinite height be lifted inside
the infinite-height subgroup itself. -/
theorem lifts (hfin : Finite {x:A // p • x=0}) : HasLifts A p (divisiblePart A p) := by
  rintro x ⟨hu,hdeep⟩
  obtain ⟨n,hn⟩ := (AddSubgroup.mem_iSup_of_directed (monoT A p).directed_le).mp hu
  obtain ⟨m,hm,_⟩ := deep_depth A p hfin (n+1)
  obtain ⟨t,ht⟩ := (iInf_le (R A p) (m+1) : infiniteRange A p ≤ R A p (m+1)) hdeep
  change p^(m+1) • t=x at ht
  let y := p^m • t
  have hy : p • y=x := by simpa only [y,←mul_smul,←pow_succ'] using ht
  have hk : y ∈ torsionLayer A p (n+1) := by
    change p^(n+1) • y=0
    rw [pow_succ,mul_smul,hy]
    exact hn
  have hr : y ∈ R A p m := ⟨t,rfl⟩
  have hd : y ∈ deep A p (n+1) := hm ▸ (show y ∈ torsionLayer A p (n+1) ⊓ R A p m from ⟨hk,hr⟩)
  exact ⟨y,⟨(le_iSup (torsionLayer A p) (n+1)) hk,hd.2⟩,hy⟩

theorem largest {S : AddSubgroup A} (hprimary : S ≤ primary A p) (hS : HasLifts A p S) :
    S ≤ divisiblePart A p := by
  apply le_inf hprimary
  apply le_iInf
  intro k
  induction k with
  | zero => intro x hx; exact ⟨x,by simp [R]⟩
  | succ k ih =>
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hS x hx
    obtain ⟨z,hz⟩ := ih hy
    change p^k • z=y at hz
    exact ⟨z,by change p^(k+1) • z=p • y; rw [pow_succ',mul_smul,hz]⟩

/-- Quotienting the p-primary subgroup by its largest p-divisible subgroup
gives the sharp constant in the arithmetic comparison. -/
theorem least_constant (hfin : Finite {x:A // p • x=0}) (D B C : ℕ) (hD : 0<D) (hB : 0<B) :
    CofinalScale.Window (fun n => Nat.card (torsionLayer A p n)) D B C ↔
      D*Nat.card (allHeights A p)=B ∧ (divisiblePart A p).relIndex (primary A p) ≤ C := by
  obtain ⟨_,_,_,bounds⟩ := sharp_quotient A p hfin
  simpa only [divisiblePart,AddSubgroup.inf_relIndex_left,reducedSize] using bounds D B C hD hB

/-- If D/T and the infinite-height Sha[2] multiplicity are
respectively 2^r and 2^d, the cofinal exponent is r+d. -/
theorem curve_window (E : WeierstrassCurve.Affine ℚ) (r d a C : ℕ)
    (hfin : Finite {x:E.tateShafarevich // (2:ℕ) • x=0})
    (ht : 0 < CofinalCurveChecks.T E) (hd : CofinalCurveChecks.D E=2^r*CofinalCurveChecks.T E)
    (hv : Nat.card (allHeights E.tateShafarevich 2)=2^d) :
    CofinalCurveChecks.Window E a C ↔ a=r+d ∧
      (divisiblePart E.tateShafarevich 2).relIndex (primary E.tateShafarevich 2) ≤ C := by
  have hD : 0 < CofinalCurveChecks.D E := hd ▸ Nat.mul_pos (by positivity) ht
  rw [CofinalCurveChecks.Window]
  change CofinalScale.Window (fun n => Nat.card (torsionLayer E.tateShafarevich 2 n)) _ _ _ ↔ _
  rw [least_constant _ _ hfin _ _ _ hD (Nat.mul_pos (by positivity) ht),hd,hv,
    Nat.mul_right_comm (2^r) (CofinalCurveChecks.T E) (2^d),←pow_add]
  constructor
  · rintro ⟨e,hC⟩
    exact ⟨(Nat.pow_right_injective (by decide : 2≤2) (Nat.eq_of_mul_eq_mul_right ht e)).symm,hC⟩
  · rintro ⟨rfl,hC⟩
    exact ⟨rfl,hC⟩

#print axioms curve_window
#print axioms lifts
#print axioms largest
#print axioms least_constant
end
end CofinalDivisible
