import OMAReductions.R_arxiv_2608_27718_R1
import Mathlib

/-!
# Proof of `arxiv-2608.27718.R1.H2`

In `SymmetricGroup n = Equiv.Perm (Fin n)`, two permutations are conjugate if and only if they
have the same `cycleType` (`Equiv.Perm.isConj_iff_cycleType_eq`). If every zero-free conjugacy
class has representatives whose cycle types consist solely of `2`-cycles and `3`-cycles and whose
pair `(count 2, count 3)` lies in `S : Finset (ℕ × ℕ)`, then choosing a representative for each
zero-free conjugacy class yields an injection from `{K : ConjClasses (SymmetricGroup n) // ZeroFree K}`
into `S`, hence `zeroFreeCount n ≤ S.card`.
-/

namespace OMA.P_arxiv_2608_27718_R1_H2

open OMA.S_arxiv_2608_27718 OMA.R_arxiv_2608_27718_R1

theorem proof_H2 : OMA.R_arxiv_2608_27718_R1.H2 := by
  intro n S hcover
  classical
  have hrep : ∀ K : {K : ConjClasses (SymmetricGroup n) // ZeroFree K},
      ∃ σ : SymmetricGroup n, ConjClasses.mk σ = K.1 := fun K =>
    ConjClasses.mk_surjective K.1
  let rep : {K : ConjClasses (SymmetricGroup n) // ZeroFree K} → SymmetricGroup n :=
    fun K => Classical.choose (hrep K)
  have hrep_mk : ∀ K, ConjClasses.mk (rep K) = K.1 := fun K =>
    Classical.choose_spec (hrep K)
  have hrep_spec : ∀ K,
      (∀ m ∈ (rep K).cycleType, m = 2 ∨ m = 3) ∧
      ((rep K).cycleType.count 2, (rep K).cycleType.count 3) ∈ S := by
    intro K
    exact hcover (rep K) (by rw [hrep_mk K]; exact K.2)
  let f : {K : ConjClasses (SymmetricGroup n) // ZeroFree K} → S :=
    fun K => ⟨((rep K).cycleType.count 2, (rep K).cycleType.count 3), (hrep_spec K).2⟩
  have hf_inj : Function.Injective f := by
    intro K1 K2 h12
    have hpair : ((rep K1).cycleType.count 2, (rep K1).cycleType.count 3) =
        ((rep K2).cycleType.count 2, (rep K2).cycleType.count 3) :=
      congrArg Subtype.val h12
    have hc2 : (rep K1).cycleType.count 2 = (rep K2).cycleType.count 2 :=
      congrArg Prod.fst hpair
    have hc3 : (rep K1).cycleType.count 3 = (rep K2).cycleType.count 3 :=
      congrArg Prod.snd hpair
    have hct : (rep K1).cycleType = (rep K2).cycleType := by
      ext m
      by_cases hm2 : m = 2
      · subst hm2; exact hc2
      · by_cases hm3 : m = 3
        · subst hm3; exact hc3
        · have hnot1 : m ∉ (rep K1).cycleType := fun hm =>
            (hrep_spec K1).1 m hm |>.elim hm2 hm3
          have hnot2 : m ∉ (rep K2).cycleType := fun hm =>
            (hrep_spec K2).1 m hm |>.elim hm2 hm3
          rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot2]
    have hconj : IsConj (rep K1) (rep K2) :=
      Equiv.Perm.isConj_iff_cycleType_eq.mpr hct
    have hmk : ConjClasses.mk (rep K1) = ConjClasses.mk (rep K2) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr hconj
    exact Subtype.ext ((hrep_mk K1).symm.trans (hmk.trans (hrep_mk K2)))
  unfold zeroFreeCount
  calc Nat.card {K : ConjClasses (SymmetricGroup n) // ZeroFree K}
      ≤ Nat.card S := Nat.card_le_card_of_injective f hf_inj
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end OMA.P_arxiv_2608_27718_R1_H2

theorem OMA.solution : OMA.R_arxiv_2608_27718_R1.H2 :=
  OMA.P_arxiv_2608_27718_R1_H2.proof_H2
