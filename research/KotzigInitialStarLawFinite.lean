import research.KotzigSmallStarStartFinite
import research.KotzigInitialReservoirs
import research.KotzigFieldProjection

/-! # The first two stages with six disjoint initial reservoirs
Piece zero holds the small core. All other pieces, together with the
independent leftover from piece zero, remain unused after adding stars.
-/
namespace KotzigInitialStarLawFinite
open Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigExactRequest KotzigAnchoredStarsFinite

abbrev Initial (n : ℕ) := (Fin n ⊕ Host n) → Option (Fin 6)
abbrev Space (n : ℕ) := KotzigSmallStarStartFinite.Space (Initial n) n

noncomputable def reserveV {n : ℕ} (P : Fin 6 → Field n) :=
  (univ.erase 0).biUnion (fun j => verts (P j))
noncomputable def reserveC {n : ℕ} (P : Fin 6 → Field n) :=
  (univ.erase 0).biUnion (fun j => rainbowPool (P j))

theorem start {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (forest : G.IsAcyclic) (R S U : Finset A) (d : ℕ) (step : KotzigStarStep.AddsStars G d R S)
    (q ν p β : ℝ) (q0 : 0 < q) (q6 : 6*q ≤ 1) (ν0 : 0 < ν) (νq : ν ≤ q^2/65536)
    (p1 : p < 1) (β0 : 0 < β) (βp : β < p) (γsmall : 6*q ≤ β^2/1048576)
    {n : ℕ} (hn : 0 < n) (large : 65536 ≤ β^2*n)
    (small : (R.card:ℝ) ≤ (q^2/65536)*n)
    (lo : ν*n/2 ≤ ((U ∩ R).card:ℝ)) (hi : ((U ∩ R).card:ℝ) ≤ ν*n)
    (budget : (S.card:ℝ)-R.card ≤ (1-p)*n) (card : S.card ≤ 2*n+1) :
    ∃ (θ : Space n → ℝ) (V : Space n → Host n → Bool) (C : Space n → Fin n → Bool)
      (P : Fin 6 → Space n → Field n) (W : Space n → Field n) (g : Space n → S ↪ Host n),
      (∀ w, 0 ≤ θ w) ∧
      HasLaw θ V (fun _ => 1-p+β) ∧ HasLaw θ C (fun _ => 1-p+β) ∧
      (∀ j, HasLaw θ (P j) (rates q q)) ∧ HasLaw θ W (rates (q/2) (q/2)) ∧
      (∀ w, bitSet (W w) ⊆ bitSet (P 0 w)) ∧
      (∀ w, Pairwise (fun j k => Disjoint (bitSet (P j w)) (bitSet (P k w)))) ∧
      (∀ j w, verts (P j w) ⊆ bitSet (V w)) ∧
      (∀ j w, rainbowPool (P j w) ⊆ bitSet (C w)) ∧
      prob θ (fun w => ¬Anchored hn G S U (g w)
        (bitSet (V w) \ (reserveV (fun j => P j w) ∪ verts (W w)))
        (bitSet (C w) \ (reserveC (fun j => P j w) ∪ rainbowPool (W w))) (verts (W w)) ((q*ν/8)*n)) ≤
        (14*(n:ℝ)+4)*Real.exp (-q^2*ν^2*n/32768)+
          (2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d)) := by
  classical
  obtain ⟨ρ,H,P,nn,hl,pl,_,sub,dis⟩ := KotzigInitialReservoirs.build
    (fun _ : Fin 6 => rates (K:=Fin n) (V:=Host n) q q)
    (fun _ a => by cases a <;> exact q0.le)
    (fun a => by cases a <;> simpa [rates] using q6)
  have law : HasLaw ρ H (rates (6*q) (6*q)) := by simpa [rates] using hl
  obtain ⟨xl,yl⟩ := KotzigFieldProjection.marginals ρ H (6*q) (6*q) law
  let X (w : Initial n) (v : Host n) := H w (.inr v)
  let Y (w : Initial n) (c : Fin n) := H w (.inl c)
  let ZV (w : Initial n) := reserveV (fun j => P j w)
  let ZC (w : Initial n) := reserveC (fun j => P j w)
  have sv (j w) : verts (P j w) ⊆ bitSet (X w) := by
    intro a ha
    have h := sub j w (show Sum.inr a ∈ bitSet (P j w) by simpa [verts,bitSet] using ha)
    simpa [X,bitSet] using h
  have sc (j w) : rainbowPool (P j w) ⊆ bitSet (Y w) := by
    intro a ha
    have h := sub j w (show Sum.inl a ∈ bitSet (P j w) by simpa [rainbowPool,bitSet] using ha)
    simpa [Y,bitSet] using h
  have zv (w) : ZV w ⊆ bitSet (X w) := by
    intro a ha; obtain ⟨j,_,h⟩ := mem_biUnion.mp ha; exact sv j w h
  have zc (w) : ZC w ⊆ bitSet (Y w) := by
    intro a ha; obtain ⟨j,_,h⟩ := mem_biUnion.mp ha; exact sc j w h
  have dv (w) : Disjoint (verts (P 0 w)) (ZV w) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (dis w (Ne.symm (mem_erase.mp hj).1))
      (show Sum.inr a ∈ bitSet (P 0 w) by simpa [verts,bitSet] using ha)
      (show Sum.inr a ∈ bitSet (P j w) by simpa [verts,bitSet] using h)
  have dc (w) : Disjoint (rainbowPool (P 0 w)) (ZC w) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (dis w (Ne.symm (mem_erase.mp hj).1))
      (show Sum.inl a ∈ bitSet (P 0 w) by simpa [rainbowPool,bitSet] using ha)
      (show Sum.inl a ∈ bitSet (P j w) by simpa [rainbowPool,bitSet] using h)
  obtain ⟨θ,V,C,W,g,pos,keep,vl,cl,wl,ws,vsub,csub,bound⟩ := KotzigSmallStarStartFinite.start
    G forest R S U d step q ν p β (6*q) q0 (by linarith) ν0 νq p1 β0 βp
    (by positivity) γsmall hn large small lo hi budget card ρ nn (P 0) (pl 0) X Y xl yl
    (sv 0) (sc 0) ZV ZC zv zc dv dc
  refine ⟨θ,V,C,fun j w => P j (KotzigSmallStarStartFinite.original w),W,g,pos,vl,cl,
    fun j E => (keep _).trans (pl j E),wl,ws,fun w => dis _,
    fun j w => (sv j _).trans (vsub w),fun j w => (sc j _).trans (csub w),bound⟩

end KotzigInitialStarLawFinite
