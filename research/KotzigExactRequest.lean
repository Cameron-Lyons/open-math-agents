import research.KotzigExactParameters

/-! # Uniform requests for Case A
The target and palette of a request may be chosen after seeing all of the
random reservoirs. The reserved colours are included in the requested palette. -/
namespace KotzigExactRequest
open Finset Filter KotzigCyclicPrescribed KotzigCoupling KotzigReservoir KotzigFinishingLaw
  KotzigDistributive KotzigRandomSwitcher KotzigAlmostCoverWhp KotzigRandomAbsorber KotzigExactParameters

def Exact {n : ℕ} (hn : 0 < n) (V : Finset (Host n)) (I : Finset (Fin n)) (e ξ : ℝ) : Prop :=
  ∀ X Z : Finset (Host n), ∀ G : Finset (Fin n), Disjoint X V → Disjoint Z V → Disjoint X Z →
    I ⊆ G → X.card = G.card → e*n/2 ≤ (X.card:ℝ) → (X.card:ℝ) ≤ e*n →
    (∀ d, ξ*n ≤ ((edges (nd n hn) X Z d).card:ℝ)) → ∃ M, Covers (nd n hn) M X (V ∪ Z) G

theorem mono {n : ℕ} {hn : 0 < n} {U V : Finset (Host n)} {C D : Finset (Fin n)} {e ξ : ℝ}
    (uv : U ⊆ V) (cd : C ⊆ D) (ok : Exact hn U C e ξ) : Exact hn V D e ξ := by
  intro X Z G xv zv xz dg eq lo hi rep
  obtain ⟨M,h⟩ := ok X Z G (xv.mono_right uv) (zv.mono_right uv) xz (cd.trans dg) eq lo hi rep
  exact ⟨M,{h with targets := h.targets.trans (union_subset_union uv (Subset.rfl))}⟩

abbrev Field (n : ℕ) := Fin n ⊕ Host n → Bool
def verts {n : ℕ} (w : Field n) := bitSet (fun u => w (.inr u))

theorem realize (a : Rates) (P r e ξ μ u : ℝ) (ξ0 : 0 < ξ) (e1 : e ≤ 1)
    (v : Valid a μ u ξ) (room : a.surplus+2*(a.absorber+a.middle) < e/2)
    (cap : e ≤ r+(P-r/2)*r/256) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ (V₁ : Finset (Host n)) (I : Finset (Fin n)) (b d : Field n),
      Disjoint V₁ (verts b) → Disjoint (V₁ ∪ verts b) (verts d) →
      Disjoint I (rainbowPool b ∪ rainbowPool d) → Disjoint (rainbowPool b) (rainbowPool d) →
      Matchable hn V₁ I r ((P-r/2)*r/256) a.surplus →
      (∀ x, a.middle*u*n ≤ ((KotzigDegrees.available (nd n hn) b x).card:ℝ)) →
      a.middle*n/4 ≤ ((rainbowPool b).card:ℝ) → ((rainbowPool b).card:ℝ) ≤ 2*a.middle*n →
      Good (nd n hn) a.absorber ⌊2*a.middle*n⌋₊ d →
      Exact hn (V₁ ∪ verts b ∪ verts d) (I ∪ rainbowPool b ∪ rainbowPool d) e ξ := by
  filter_upwards [budgets a μ u ξ e v room e1,
    KotzigExactFinishing.from_reservoirs ξ a.sample a.error ξ0 v.sample0.le v.sample1 v.error0] with n bounds finish
  intro hn V₁ I b d vb vd ib bd first degree blo bhi good X Z G xv zv _ included cards xlo xhi rich
  let B := rainbowPool b
  let D := rainbowPool d
  let A := G \ (B ∪ D)
  have bdu : B ∪ D ⊆ G := by
    intro x hx
    apply included
    rcases mem_union.mp hx with h|h
    exacts [mem_union_left _ (mem_union_right _ h),mem_union_right _ h]
  have ab : Disjoint A B := (sdiff_disjoint (t:=G) (s:=B ∪ D)).mono_right subset_union_left
  have ad : Disjoint A D := (sdiff_disjoint (t:=G) (s:=B ∪ D)).mono_right subset_union_right
  have ia : I ⊆ A := fun x hx => Finset.mem_sdiff.mpr
    ⟨included (mem_union_left _ (mem_union_left _ hx)),disjoint_left.mp ib hx⟩
  have all : A ∪ B ∪ D = G := by ext x; simp only [A,mem_union,Finset.mem_sdiff]; grind
  have tot : X.card = A.card+B.card+D.card := by rw [cards,← all,card_union_of_disjoint (disjoint_union_left.mpr ⟨ad,bd⟩),card_union_of_disjoint ab]
  have dd : (D.card:ℝ) ≤ 2*a.absorber*n := by simpa only [Fintype.card_fin] using good.1
  obtain ⟨sa,lb,bp,bq,_,large,loss,sz,ret,deg⟩ := bounds A.card B.card D.card X.card blo bhi dd tot xlo xhi
  have lim := xhi.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
  have dg (x : Host n) : (verts b).filter (fun y => y ≠ x ∧ nd n hn x y ∈ B) =
      KotzigDegrees.available (nd n hn) b x := by ext y; simp [verts,bitSet,B,rainbowPool,KotzigDegrees.available]; tauto
  obtain ⟨M,h⟩ := finish hn V₁ (verts b) X Z A B I d r ((P-r/2)*r/256) a.surplus a.absorber
    ⌊2*a.middle*n⌋₊ ⌊a.remainder*n⌋₊ ⌈a.surplus*n⌉₊ vb vd zv.symm
    (xv.mono_right (subset_union_left.trans subset_union_left)) ab (disjoint_union_left.mpr ⟨ad,bd⟩)
    ia tot sa lb bp bq lim (Nat.le_ceil _) rich large loss sz ret first
    (fun x _ => by rw [dg]; exact_mod_cast deg.trans (degree x)) good
  exact ⟨M,all ▸ h⟩

end KotzigExactRequest
