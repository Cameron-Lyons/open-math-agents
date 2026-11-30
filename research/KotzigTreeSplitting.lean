import research.KotzigSplittingCore
import research.KotzigMarkedSubtree
import research.KotzigStarStep
import research.KotzigBareConnection

/-! # The five-stage tree splitting construction
An induced small forest retaining many marked vertices grows by large
stars, leaf matchings, disjoint length-three paths, then leaf matchings. -/
namespace KotzigTreeSplitting
open Finset SimpleGraph KotzigLeafPeeling KotzigStarPruning KotzigBarePeeling
open KotzigStarStep KotzigPathExtension
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

def AddsPaths (b : ℕ) (R S : Finset A) : Prop :=
  ∃ (u v : Fin b → R) (e : (R ⊕ (Fin b × Bool)) ≃ S),
    (∀ a, (e (.inl a)).val=a.val) ∧
    Function.Injective (fun z : Fin b × Bool => if z.2 then v z.1 else u z.1) ∧
    ∀ a b, G.Adj (e a).val (e b).val ↔ Joined (fun x y : R => G.Adj x.val y.val) u v a b

private theorem pad {K R S : Finset A} {k l : ℕ}
    (chain : Restores G K k R S) (kl : k ≤ l) : Restores G K l R S := by
  classical
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le kl
  induction t with
  | zero => simpa using chain
  | succ t ih =>
    have batch : Batch G S ∅ := by
      refine ⟨empty_subset _,⟨fun x => False.elim (Finset.notMem_empty _ x.property),?_⟩,?_,?_⟩
      · intro x; exact False.elim (Finset.notMem_empty _ x.property)
      · intro x; exact False.elim (Finset.notMem_empty _ x.property)
      · intro x; exact False.elim (Finset.notMem_empty _ x.property)
    have previous : Restores G K (k+t) R (S \ ∅) := by simpa using ih
    simpa [Nat.add_assoc] using Restores.step previous batch (disjoint_empty_right K)

private theorem forget {K R S : Finset A} {k : ℕ}
    (chain : Restores G K k R S) : Restores G ∅ k R S := by
  induction chain with
  | nil S => exact .nil S
  | step _ batch _ ih => exact .step ih batch (disjoint_empty_left _)

/-- MPS Lemma 3.9 with explicit integral hypotheses. The stages are
induced forests of the original tree and both matching phases are padded
to exactly d^8 layers. -/
theorem split (tree : G.IsTree) (U : Finset A) (d : ℕ) (large : 16 ≤ d)
    (order : 4*d^2 ≤ Fintype.card A) (marked : Fintype.card A ≤ d^3*U.card) :
    ∃ T₁ T₂ T₃ T₄ : Finset A, ∃ b : ℕ,
      T₁ ⊆ T₂ ∧ T₂ ⊆ T₃ ∧ T₃ ⊆ T₄ ∧
      d*T₁.card ≤ Fintype.card A ∧ Fintype.card A ≤ d^6*(U ∩ T₁).card ∧
      AddsStars G d T₁ T₂ ∧ Restores G ∅ (d^8) T₂ T₃ ∧
      d*b ≤ Fintype.card A ∧ AddsPaths G b T₃ T₄ ∧
      Restores G ∅ (d^8) T₄ univ := by
  classical
  let N := Fintype.card A
  let r : A := tree.connected.nonempty.some
  obtain ⟨K,conK,keep,covered⟩ := KotzigMarkedSubtree.protected_subtree tree.connected r U d large order marked
  have d0 : 0 < d := by omega
  have N0 : 0 < N := by dsimp [N]; nlinarith
  let h := (N-1)/d^8+1
  obtain ⟨h0,_,stop,layers⟩ := KotzigSplittingBounds.threshold N d N0 d0
  obtain ⟨S,k,_,retain,chain,low,budget⟩ := peel G univ K h h0
  have ks : K ⊆ S := by simpa using retain
  have conU : (G.induce (↑(univ : Finset A) : Set A)).Connected := by
    rw [coe_univ]
    exact tree.connected.map (induceUnivIso G).symm.toHom (induceUnivIso G).symm.toEquiv.surjective
  have conS := KotzigPeelingGraph.residual_connected chain conU
  have size : S.card ≤ N := by simpa [N] using card_le_univ S
  have parents : d^8*(centers G S K).card ≤ N := stop _ low
  have kl : k ≤ d^8 := layers k (by simpa [N] using (show k*h ≤ (univ : Finset A).card by omega))
  have order' : 2*d ≤ N := by dsimp [N]; nlinarith
  obtain ⟨b,F,valid,_,inside,small,pathCount⟩ := KotzigSplittingCore.core G tree N d large order'
    S K conS size ks conK keep parents
  let T₁ := active F (d^3-1) \ cut G S K d
  let T₂ := active F (d^3-1)
  let T₃ := active F 3
  have params := KotzigSplittingBounds.parameters d large
  have avoid (z) : F.v z ∉ (∅ : Finset A) := by simp
  have middle := KotzigBarePeeling.layers F params.1 avoid
  have final := forget G chain
  obtain ⟨u,v,e,_,fixed,disjoint,edges⟩ := KotzigBareConnection.reconnect F params.1
  refine ⟨T₁,T₂,T₃,S,b,sdiff_subset,?_,?_,small,?_,?_,pad G middle params.2.1,
    pathCount,⟨u,v,e,fixed,disjoint,edges⟩,pad G final kl⟩
  · intro x hx
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
    intro i j eq
    rcases (mem_filter.mp hx).2 i j eq with zero|high
    · exact .inl zero
    · exact .inr (by omega)
  · exact filter_subset ..
  · exact covered.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left inside)))
  · exact KotzigStarStep.pruned G S K d (d^3) b (d^3-1) F
      (fun z => (valid z).1) (fun z hv => (valid z).2 (mem_union_right K hv))

end KotzigTreeSplitting
