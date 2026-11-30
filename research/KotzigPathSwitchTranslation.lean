import research.KotzigLeafMatching
import Mathlib.Tactic

/-! # Translating a path switcher between prescribed endpoints

Avoiding vertices forbids at most |S||X| shifts. Each outer edge forbids
at most |F| shifts. Equality of the two signed outer increments forbids at
most one more shift in an odd cyclic group. Opposite increments are ruled
out by choosing the core displacement t different from v-u.
-/
namespace KotzigPathSwitchTranslation
open Finset

theorem translate {n : ℕ} (u v t : Fin (2*n+1)) (different : t ≠ v-u)
    (S X F : Finset (Fin (2*n+1)))
    (room : S.card*X.card+2*F.card+1 < 2*n+1) :
    ∃ z, (∀ s ∈ S, z+s ∉ X) ∧ z-u ∉ F ∧ v-(z+t) ∉ F ∧
      z-u ≠ v-(z+t) ∧ z-u ≠ -(v-(z+t)) := by
  classical
  let vertices := S.biUnion (fun s => X.image (fun a => a-s))
  let first := F.image (fun a => u+a)
  let last := F.image (fun a => v-t-a)
  let equal := univ.filter (fun z : Fin (2*n+1) => z+z=u+v-t)
  let bad := vertices ∪ first ∪ last ∪ equal
  have vc : vertices.card ≤ S.card*X.card := by
    apply card_biUnion_le_card_mul
    intro s _
    exact card_image_le
  have fc : first.card ≤ F.card := card_image_le
  have lc : last.card ≤ F.card := card_image_le
  have ec : equal.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact KotzigLeaf.midpoint_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have bc : bad.card ≤ S.card*X.card+2*F.card+1 := by
    have h₁ := card_union_le vertices first
    have h₂ := card_union_le (vertices ∪ first) last
    have h₃ := card_union_le (vertices ∪ first ∪ last) equal
    dsimp only [bad]; omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (s:=bad) (t:=univ) (by simpa using bc.trans_lt room)
  have out : z ∉ vertices ∧ z ∉ first ∧ z ∉ last ∧ z ∉ equal := by
    simpa [bad,not_or,and_assoc] using hz
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · intro s hs hx
    apply out.1
    apply mem_biUnion.mpr
    refine ⟨s,hs,mem_image.mpr ⟨z+s,hx,?_⟩⟩
    simp
  · intro h
    apply out.2.1
    exact mem_image.mpr ⟨z-u,h,by abel⟩
  · intro h
    apply out.2.2.1
    exact mem_image.mpr ⟨v-(z+t),h,by abel⟩
  · intro eq
    apply out.2.2.2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    calc z+z = (z-u-(v-(z+t)))+(u+v-t) := by abel
         _ = u+v-t := by rw [eq,sub_self,zero_add]
  · intro eq
    apply different
    apply Eq.symm
    apply sub_eq_zero.mp
    calc v-u-t = (z-u)+(v-(z+t)) := by abel
         _ = 0 := by rw [eq,neg_add_cancel]

end KotzigPathSwitchTranslation
