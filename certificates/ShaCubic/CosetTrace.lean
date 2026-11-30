import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic

namespace ShaCubic
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- If a one-cocycle restricts to a coboundary on a finite-index subgroup,
its index multiple is a coboundary on the entire group, without having to
construct a corestriction homomorphism or assume the subgroup normal. -/
theorem trace_coboundary (H : Subgroup G) [Finite (G ⧸ H)]
    (c : G → A) (hc : ∀ g h, c (g*h)=c g+g • c h) (b : A)
    (hb : ∀ h ∈ H,c h = h • b-b) :
    ∃ v : A, ∀ g : G,H.index • c g=g • v-v := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  let d (g : G) := c g-(g • b-b)
  have hd (g h : G) : d (g*h)=d g+g • d h := by
    dsimp [d]; rw [hc,mul_smul,smul_sub,smul_sub]; abel
  have dz (h : G) (hh : h ∈ H) : d h=0 := by simp [d,hb h hh]
  let f : G ⧸ H → A := Quotient.lift d (by
    intro x y he
    have hmem : x⁻¹*y ∈ H := QuotientGroup.leftRel_apply.mp he
    have e := hd x (x⁻¹*y)
    rw [dz _ hmem,smul_zero,add_zero,← mul_assoc,mul_inv_cancel,one_mul] at e
    exact e.symm)
  have fe (g : G) (x : G ⧸ H) : f (g • x) = d g+g • f x := by
    induction x using QuotientGroup.induction_on with
    | _ x => exact hd g x
  let T := ∑ x : G ⧸ H,f x
  have hcard : Fintype.card (G ⧸ H)=H.index := Nat.card_eq_fintype_card.symm
  refine ⟨H.index • b-T,fun g => ?_⟩
  have permute : ∑ x : G ⧸ H,f (g • x)=T :=
    Equiv.sum_comp (MulAction.toPerm g) f
  simp_rw [fe g] at permute
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcard,← Finset.smul_sum] at permute
  change H.index • d g+g • T=T at permute
  calc
    H.index • c g = H.index • d g+(H.index • (g • b)-H.index • b) := by
      dsimp only [d]; rw [nsmul_sub,nsmul_sub]; abel
    _ = (T-g • T)+(H.index • (g • b)-H.index • b) := by
      rw [eq_sub_of_add_eq permute]
    _ = g • (H.index • b-T)-(H.index • b-T) := by
      rw [smul_sub,smul_comm g H.index b]; abel

#print axioms trace_coboundary
end ShaCubic
