import research.KotzigCaseACoreScales
import research.KotzigCaseANearError
import research.KotzigNearTreeUniform
import research.KotzigLeafCore

/-! # The near-embedding construction under the catalogue Case A hypotheses -/
namespace KotzigCaseANearCatalogue
open Filter Topology Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigExactRequest KotzigAnchoredStarsFinite KotzigLeafPeeling
open KotzigThreshold KotzigCaseANearScales KotzigCaseACoreScales

/-- The original large-pruned-core and separated-leaf hypotheses suffice
for the whole near-embedding stage with explicit vanishing error. -/
theorem embed (η : ℝ) (η0 : 0 < η) (η1 : η ≤ 1) : ∀ᶠ n in atTop,
    ∀ (hn : 0 < n) (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj],
      G.IsTree → n/100 < (KotzigStarRemainder.retained G ((scale n)^4)).card →
      (∃ S : Finset (Fin (n+1)), leaves n ≤ S.card ∧
        (∀ x ∈ S, G.degree x=1) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y ∧ ∀ z, ¬(G.Adj x z ∧ G.Adj y z))) →
      ∃ (Q : Finset (Fin (n+1))) (parent : Q ↪ (univ \ Q : Finset (Fin (n+1)))),
        Q.card=leaves n ∧ (∀ x : Q, At G univ x.val (parent x).val) ∧
        (G.induce ((univ \ Q : Finset (Fin (n+1))) : Set (Fin (n+1)))).IsTree ∧
      ∃ (θ : KotzigNearEmbeddingFinite.Space n → ℝ)
        (V : KotzigNearEmbeddingFinite.Space n → Host n → Bool)
        (C : KotzigNearEmbeddingFinite.Space n → Fin n → Bool)
        (W : KotzigNearEmbeddingFinite.Space n → Field n)
        (g : KotzigNearEmbeddingFinite.Space n → (univ \ Q : Finset (Fin (n+1))) ↪ Host n),
        (∀ w, 0 ≤ θ w) ∧ HasLaw θ V (fun _ => 1/4800) ∧
        HasLaw θ C (fun _ => (1-η)*missing n) ∧ HasLaw θ W (rates (q n/2) (q n/2)) ∧
        (∀ w, Disjoint (bitSet (V w)) (verts (W w))) ∧
        (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) ∧
        prob θ (fun w => ¬Anchored hn G (univ \ Q)
          (univ.image (fun x : Q => (parent x).val)) (g w)
          (univ \ (bitSet (V w) ∪ verts (W w)))
          (univ \ (bitSet (C w) ∪ rainbowPool (W w))) (verts (W w))
          ((q n/(16*(d n:ℝ)^6))*n)) ≤ KotzigCaseANearError.error n := by
  classical
  filter_upwards [KotzigCaseANearScales.gates,sizes,density_bounds,density_gates η η0,pruning_gates]
    with n gates size bounds dens prune
  intro hn G _ tree retained enough
  obtain ⟨S,cardS,leafS,separate⟩ := enough
  obtain ⟨Q,_,qcard,batch⟩ := KotzigLeafCore.select G S leafS separate (leaves n) cardS
  obtain ⟨ktree,count,parent,atParent⟩ := KotzigLeafCore.residual G tree Q batch
  let K := univ \ Q
  let U := univ.image (fun x : Q => (parent x).val)
  have kc : K.card=core n := by
    have total : K.card+leaves n=n+1 := by simpa only [K,qcard,Fintype.card_fin] using count
    omega
  have uc : U.card=leaves n := by
    have inj : Function.Injective (fun x : Q => (parent x).val) :=
      fun _ _ eq => parent.injective (Subtype.ext eq)
    simpa only [U,card_image_of_injective _ inj,card_univ,Fintype.card_coe] using qcard
  have uk : U ⊆ K := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (parent a).property
  have order : 4*(d n)^2 ≤ K.card := kc.symm ▸ size.2.2.2.2.1
  have marked : K.card ≤ (d n)^3*U.card := by rw [kc,uc]; exact size.2.2.2.2.2
  have half : (n:ℝ)/2 ≤ K.card := by rw [kc]; exact size.2.2.1
  have full : (K.card:ℝ) ≤ (1-missing n)*n := by rw [kc,bounds.2.2.2.2]
  have keep : (1/200:ℝ)*n ≤ (KotzigStarRemainder.retained G ((scale n)^4)).card :=
    retained_bound n _ retained
  have hierarchy : (((scale n)^4:ℕ):ℝ)+2 ≤ (1/200:ℝ)*(d n)/4 := by
    simpa only [Nat.cast_pow] using prune.1
  obtain ⟨θ,V,C,W,g,pos,vl,cl,wl,vd,cd,bound⟩ :=
    KotzigNearTreeUniform.embed G tree.isAcyclic K U ktree uk n (d n) ((scale n)^4)
      hn gates.1 gates.2.1 (by simp) order marked
      (1/200) (missing n) η (q n) (beta n) (by norm_num) dens.1.le η0.le η1
      gates.2.2.1 gates.2.2.2.1 gates.2.2.2.2.1 (by norm_num at *; exact gates.2.2.2.2.2.1)
      dens.2.1 dens.2.2.1 half full keep hierarchy prune.2
      gates.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.2.1
      gates.2.2.2.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.2.2.2
  refine ⟨Q,parent,qcard,atParent,ktree,θ,V,C,W,g,pos,?_,cl,wl,vd,cd,bound⟩
  convert vl using 1 <;> norm_num

end KotzigCaseANearCatalogue
