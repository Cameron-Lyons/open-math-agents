import research.KotzigStarCoordinates
import research.KotzigInducedEmbedding
import research.KotzigLargeStarExtensionFinite

/-! # A random star extension on actual induced vertex sets
Old images remain fixed, and new vertices and edges avoid the old pools.
This preserves any protected leftover pools inside those old pools. -/
namespace KotzigInducedStars
open Finset SimpleGraph KotzigStarStep KotzigCoreLeaves KotzigStarCore
open KotzigReservoir KotzigCoupling KotzigCyclicPrescribed KotzigFinishingLaw KotzigLargeStarExtension
open KotzigRandomSwitcher

def Extension {A : Type*} [DecidableEq A] (G : SimpleGraph A) (R S : Finset A)
    {n : ℕ} (hn : 0 < n) (f : R ↪ Host n)
    (V : Finset (Host n)) (C : Finset (Fin n)) (oldV : Finset (Host n)) (oldC : Finset (Fin n)) : Prop :=
  ∃ g : S ↪ Host n,
    (∀ a : R, ∀ ha : a.val ∈ S, g ⟨a.val,ha⟩=f a) ∧
    Core hn g (fun a b => G.Adj a.val b.val) V C ∧
    (∀ a : S, a.val ∉ R → g a ∉ oldV) ∧
    ∀ a b : S, G.Adj a.val b.val → (a.val ∉ R ∨ b.val ∉ R) → nd n hn (g a) (g b) ∉ oldC

theorem transport {A : Type*} [DecidableEq A] (G : SimpleGraph A) (R S : Finset A)
    (J : Finset R) (deg : J → ℕ) (e : (R ⊕ (Σ j : J, Fin (deg j))) ≃ S)
    (left : ∀ a, (e (.inl a)).val=a.val)
    (adj : ∀ a b, G.Adj (e a).val (e b).val ↔
      Attached (fun x y : R => G.Adj x.val y.val) (fun z : Σ j : J, Fin (deg j) => z.1.val) a b)
    {n : ℕ} (hn : 0 < n) (f : R ↪ Host n)
    (V : Finset (Host n)) (C : Finset (Fin n)) (oldV : Finset (Host n)) (oldC : Finset (Fin n))
    (ok : Extended hn f (fun a b => G.Adj a.val b.val) (fun j : J => j.val) deg V C oldV oldC) :
    Extension G R S hn f V C oldV oldC := by
  obtain ⟨h,base,⟨rain,place,pal⟩,freshV,freshC⟩ := ok
  let g := e.symm.toEmbedding.trans h
  have mapped (z) : g (e z)=h z := by simp [g]
  refine ⟨g,?_,⟨?_,?_,?_⟩,?_,?_⟩
  · intro a ha
    have same : e (.inl a)=⟨a.val,ha⟩ := Subtype.ext (left a)
    rw [← same,mapped,base]
  · exact KotzigInducedEmbedding.transport e h (nd n hn)
      (Attached (fun x y : R => G.Adj x.val y.val) (fun z : Σ j : J, Fin (deg j) => z.1.val))
      (fun a b : S => G.Adj a.val b.val) adj rain
  · intro a
    obtain ⟨z,rfl⟩ := e.surjective a
    rw [mapped]
    exact place z
  · intro a b edge
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [mapped,mapped]
    exact pal x y ((adj x y).mp edge)
  · intro a outside
    obtain ⟨z,rfl⟩ := e.surjective a
    rw [mapped]
    cases z with
    | inl a => rw [left] at outside; exact (outside a.property).elim
    | inr a => exact freshV a
  · intro a b edge outside
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [mapped,mapped]
    cases (adj x y).mp edge with
    | core link =>
      rcases outside with no|no <;> rw [left] at no
      · exact (no (Subtype.property _)).elim
      · exact (no (Subtype.property _)).elim
    | leaf z => exact freshC z
    | reverse z => rw [nd_symm hn]; exact freshC z

theorem extension {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (R S : Finset A) (d : ℕ) (step : AddsStars G d R S)
    (p β : ℝ) (p1 : p < 1) (β0 : 0 < β) (βp : β < p)
    {n : ℕ} (hn : 0 < n) (large : 65536 ≤ β^2*n)
    (budget : (S.card:ℝ)-R.card ≤ (1-p)*n)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (f : Ω → R ↪ Host n)
    (X : Ω → Host n → Bool) (Y : Ω → Fin n → Bool) (γ : ℝ)
    (γ0 : 0 ≤ γ) (γsmall : γ ≤ β^2/1048576)
    (xl : HasLaw ρ X (fun _ => γ)) (yl : HasLaw ρ Y (fun _ => γ)) :
    ∃ (θ : Space Ω n → ℝ) (V : Space Ω n → Host n → Bool) (C : Space Ω n → Fin n → Bool),
      (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E (original w))=prob ρ E) ∧
      HasLaw θ V (fun _ => 1-p+β) ∧ HasLaw θ C (fun _ => 1-p+β) ∧
      (∀ w, bitSet (X (original w)) ⊆ bitSet (V w)) ∧
      (∀ w, bitSet (Y (original w)) ⊆ bitSet (C w)) ∧
      prob θ (fun w => Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
          (bitSet (X (original w))) (bitSet (Y (original w))) ∧
        ¬Extension G R S hn (f (original w)) (bitSet (V w)) (bitSet (C w))
          (bitSet (X (original w))) (bitSet (Y (original w)))) ≤
        2*Real.exp (-(β^2/1048576)^2*n)+R.card*Real.exp (-(β/16)^2*d) := by
  classical
  obtain ⟨J,deg,e,minDeg,count,left,adj⟩ := KotzigStarCoordinates.grouped G d R S step
  have rs : R ⊆ S := by
    obtain ⟨Q,_,rfl,_⟩ := step
    exact sdiff_subset
  have countNat : (∑ j, deg j)+R.card=S.card := by have := card_le_card rs; omega
  have countReal : (∑ j, (deg j:ℝ))+R.card=S.card := by exact_mod_cast countNat
  let P : J ↪ R := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨θ,V,C,nn',keep,vl,cl,vsub,csub,bound⟩ := KotzigLargeStarExtensionFinite.extension
    p β p1 β0 βp hn large (fun a b : R => G.Adj a.val b.val) P deg d
    (by linarith) minDeg ρ nn f X Y γ γ0 γsmall xl yl
  refine ⟨θ,V,C,nn',keep,vl,cl,vsub,csub,?_⟩
  have transfer := prob_mono θ nn' (E:=fun w =>
      Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
        (bitSet (X (original w))) (bitSet (Y (original w))) ∧
      ¬Extension G R S hn (f (original w)) (bitSet (V w)) (bitSet (C w))
        (bitSet (X (original w))) (bitSet (Y (original w))))
    (F:=fun w => Core hn (f (original w)) (fun a b => G.Adj a.val b.val)
        (bitSet (X (original w))) (bitSet (Y (original w))) ∧
      ¬Extended hn (f (original w)) (fun a b => G.Adj a.val b.val) P deg
        (bitSet (V w)) (bitSet (C w)) (bitSet (X (original w))) (bitSet (Y (original w)))) (by
      rintro w ⟨old,no⟩
      exact ⟨old,fun h => no (transport G R S J deg e left adj hn (f (original w)) _ _ _ _ h)⟩)
  apply (transfer.trans bound).trans
  have cardinal : (Fintype.card J:ℝ) ≤ R.card := by exact_mod_cast (by simpa using J.card_le_univ : Fintype.card J ≤ R.card)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cardinal (Real.exp_pos _).le)

/-- Reserved subsets of the old pools remain unused after the star step. -/
theorem preserve_pools {A : Type*} [DecidableEq A] (G : SimpleGraph A) (R S : Finset A)
    {n : ℕ} (hn : 0 < n) (f : R ↪ Host n)
    (V oldV ZV : Finset (Host n)) (C oldC ZC : Finset (Fin n))
    (zv : ZV ⊆ oldV) (zc : ZC ⊆ oldC)
    (old : Core hn f (fun a b => G.Adj a.val b.val) (oldV \ ZV) (oldC \ ZC))
    (ok : Extension G R S hn f V C oldV oldC) :
    ∃ g : S ↪ Host n,
      (∀ a : R, ∀ ha : a.val ∈ S, g ⟨a.val,ha⟩=f a) ∧
      Core hn g (fun a b => G.Adj a.val b.val) (V \ ZV) (C \ ZC) := by
  classical
  obtain ⟨g,fix,⟨rain,place,pal⟩,freshV,freshC⟩ := ok
  refine ⟨g,fix,rain,?_,?_⟩
  · intro a
    refine mem_sdiff.mpr ⟨place a,?_⟩
    by_cases ha : a.val ∈ R
    · have eq : g a=f ⟨a.val,ha⟩ := fix ⟨a.val,ha⟩ a.property
      rw [eq]
      exact (mem_sdiff.mp (old.2.1 ⟨a.val,ha⟩)).2
    · exact fun h => freshV a ha (zv h)
  · intro a b edge
    refine mem_sdiff.mpr ⟨pal a b edge,?_⟩
    by_cases ha : a.val ∈ R
    · by_cases hb : b.val ∈ R
      · have ea : g a=f ⟨a.val,ha⟩ := fix ⟨a.val,ha⟩ a.property
        have eb : g b=f ⟨b.val,hb⟩ := fix ⟨b.val,hb⟩ b.property
        rw [ea,eb]
        exact (mem_sdiff.mp (old.2.2 ⟨a.val,ha⟩ ⟨b.val,hb⟩ edge)).2
      · exact fun h => freshC a b edge (Or.inr hb) (zc h)
    · exact fun h => freshC a b edge (Or.inl ha) (zc h)

end KotzigInducedStars
