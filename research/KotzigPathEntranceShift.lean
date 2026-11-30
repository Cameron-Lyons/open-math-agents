import research.KotzigSignedColours

/-! # Choosing the common shift for the two-edge absorber entrances -/
namespace KotzigPathEntranceShift
open Finset

theorem choose {n m : ℕ} (s : Fin m → Fin (2*n+1))
    (Y F : Finset (Fin (2*n+1)))
    (room : (m+1)*Y.card+m*F.card+m^2 < 2*n+1) :
    ∃ z, z ∉ Y ∧ (∀ i, z+s i ∉ Y ∧ z+s i ∉ F) ∧
      ∀ i j, z+s i ≠ -(z+s j) := by
  classical
  let vertices := univ.biUnion (fun i => Y.image (fun a => a-s i))
  let colours := univ.biUnion (fun i => F.image (fun a => a-s i))
  let equal (i j : Fin m) := univ.filter (fun z : Fin (2*n+1) => z+z= -(s i+s j))
  let opposite := univ.biUnion (fun i => univ.biUnion (equal i))
  let bad := Y ∪ vertices ∪ colours ∪ opposite
  have vc : vertices.card ≤ m*Y.card := by
    simpa only [vertices,card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul (univ : Finset (Fin m))
        (fun i => Y.image (fun a => a-s i)) Y.card (fun _ _ => card_image_le)
  have fc : colours.card ≤ m*F.card := by
    simpa only [colours,card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul (univ : Finset (Fin m))
        (fun i => F.image (fun a => a-s i)) F.card (fun _ _ => card_image_le)
  have ec (i j : Fin m) : (equal i j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact KotzigLeaf.midpoint_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have oc : opposite.card ≤ m^2 := by
    have row (i : Fin m) : (univ.biUnion (equal i)).card ≤ m := by
      simpa using card_biUnion_le_card_mul (univ : Finset (Fin m)) (equal i) 1
        (fun j _ => ec i j)
    simpa only [opposite,card_univ,Fintype.card_fin,pow_two] using
      card_biUnion_le_card_mul (univ : Finset (Fin m))
        (fun i => univ.biUnion (equal i)) m (fun i _ => row i)
  have bc : bad.card ≤ (m+1)*Y.card+m*F.card+m^2 := by
    have h₁ := card_union_le Y vertices
    have h₂ := card_union_le (Y ∪ vertices) colours
    have h₃ := card_union_le (Y ∪ vertices ∪ colours) opposite
    dsimp only [bad]
    nlinarith
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (s:=bad) (t:=univ) (by simpa using bc.trans_lt room)
  have out : z ∉ Y ∧ z ∉ vertices ∧ z ∉ colours ∧ z ∉ opposite := by
    simpa only [bad,mem_union,not_or,and_assoc] using hz
  refine ⟨z,out.1,?_,?_⟩
  · intro i
    constructor
    · intro h
      exact out.2.1 (mem_biUnion.mpr ⟨i,mem_univ _,
        mem_image.mpr ⟨z+s i,h,by simp⟩⟩)
    · intro h
      exact out.2.2.1 (mem_biUnion.mpr ⟨i,mem_univ _,
        mem_image.mpr ⟨z+s i,h,by simp⟩⟩)
  · intro i j eq
    apply out.2.2.2
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    calc z+z = ((z+s i)+(z+s j))-(s i+s j) := by abel
         _ = -(s i+s j) := by rw [eq,neg_add_cancel,zero_sub]

end KotzigPathEntranceShift
