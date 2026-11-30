import research.KotzigPrunedCover
import research.KotzigSplittingBounds

/-! # A quantitatively small protected core, including small residual trees -/
namespace KotzigSplittingCore
open Finset SimpleGraph KotzigLeafPeeling KotzigStarPruning KotzigBarePeeling
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

def empty (S : Finset A) (m : ℕ) : Bare G S m 0 where
  v := ⟨fun z => Fin.elim0 z.1,fun z => Fin.elim0 z.1⟩
  chain := fun i => Fin.elim0 i
  mem := fun z => Fin.elim0 z.1
  only := fun i => Fin.elim0 i

theorem active_empty (S : Finset A) (m k : ℕ) : active (empty G S m) k = S := by
  classical
  ext x
  simp [active]

theorem core (tree : G.IsTree) (N d : ℕ) (large : 16 ≤ d) (order : 2*d ≤ N)
    (S K : Finset A) (conS : (G.induce (S : Set A)).Connected) (size : S.card ≤ N)
    (ks : K ⊆ S) (conK : (G.induce (K : Set A)).Connected)
    (keep : 2*d^2*K.card ≤ N) (parents : d^8*(centers G S K).card ≤ N) :
    ∃ b, ∃ F : Bare G S (d^3) b,
      (∀ z, F.v z ∈ S \ cut G S K d ∧ F.v z ∉ K ∪ hubs G S K d) ∧
      b*d^3 ≤ (S \ cut G S K d).card ∧
      K ⊆ active F (d^3-1) \ cut G S K d ∧
      d*(active F (d^3-1) \ cut G S K d).card ≤ N ∧ d*b ≤ N := by
  classical
  let H := S \ cut G S K d
  have hs : H.card ≤ S.card := card_le_card sdiff_subset
  obtain ⟨_,disjoint,_,_,_,_⟩ := remove G S K d
  have kh : K ⊆ H := fun x hx => mem_sdiff.mpr ⟨ks hx,Finset.disjoint_left.mp disjoint hx⟩
  by_cases small : H.card ≤ 2
  · refine ⟨0,empty G S (d^3),fun z => Fin.elim0 z.1,by simp,?_,?_,by simp⟩
    · simpa only [active_empty] using kh
    · rw [active_empty]
      exact (Nat.mul_le_mul_left d small).trans (by simpa [Nat.mul_comm] using order)
  · have sizes : 2 < S.card ∧ 1 < H.card := by omega
    have parameters := KotzigSplittingBounds.parameters d large
    obtain ⟨b,F,valid,fit,retain,bound⟩ := KotzigPrunedCover.core G tree S K d (d^3)
      conS sizes.1 ks conK sizes.2 (by omega)
    have paths : b*d^3 ≤ N := fit.trans (hs.trans size)
    have corebound := KotzigSplittingBounds.core_budget N d K.card (centers G S K).card b
      (active F (d^3-1) \ cut G S K d).card large keep parents paths bound
    refine ⟨b,F,valid,fit,retain,corebound,?_⟩
    have dpow : d ≤ d^3 := by nlinarith [parameters.2.2.1]
    exact (Nat.mul_le_mul_right b dpow).trans (by simpa [Nat.mul_comm] using paths)

end KotzigSplittingCore
