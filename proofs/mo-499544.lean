import OMAStatements.S_mo_499544
import Mathlib

namespace OMA.S_mo_499544

variable {R : Type} [CommRing R] {σ : R →+* R} {r : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

theorem aux_nsmul {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    (m : ℕ) (f : Hom F E) (x : X) : (m • f).val x = m • f.val x :=
  map_nsmul (homEval (F := F) (E := E) x) m f

theorem aux_pow {p : ℕ} {A : FilteredFrobenius σ r Y} {D : FilteredFrobenius σ r Z}
    (P : PeriodMaps p A D) (m : ℕ) (a : Y) :
    p ^ m • (P.j m).val a = (P.j 0).val a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_nsmul', P.transition m a, ih]

theorem aux_lift {p : ℕ} {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D) (g : ℕ → Hom F D)
    (h0 : ∀ n, p ^ (n + 1) • g n = 0) (h1 : ∀ n, p • g (n + 1) = g n) :
    ∃ f : Hom F A, ∀ n x, (P.j n).val (f.val x) = (g n).val x := by
  have hz : ∀ x : X, ∃ a : Y, ∀ n, (P.j n).val a = (g n).val x := by
    intro x
    refine P.complete (fun n => (g n).val x) ?_ ?_
    · intro n
      have := aux_nsmul (p ^ (n + 1)) (g n) x
      rw [h0 n] at this
      exact this.symm
    · intro n
      have := aux_nsmul p (g (n + 1)) x
      rw [h1 n] at this
      exact this.symm
  choose fx hfx using hz
  have hsep : ∀ a b : Y, (∀ n, (P.j n).val a = (P.j n).val b) → a = b := by
    intro a b h
    exact P.separated (funext h)
  let f₀ : X →ₗ[R] Y :=
    { toFun := fx
      map_add' := by
        intro x y
        show fx (x + y) = fx x + fx y
        apply hsep
        intro n
        rw [hfx, map_add, map_add, hfx, hfx]
      map_smul' := by
        intro c x
        show fx (c • x) = c • fx x
        apply hsep
        intro n
        rw [hfx, LinearMap.map_smul, LinearMap.map_smul, hfx] }
  have hf₀ : ∀ x, f₀ x = fx x := fun _ => rfl
  have hpres : Preserves F A f₀ := by
    intro i x
    have hmem : f₀ x ∈ A.fil i := by
      apply P.fil_reflect
      intro n
      rw [hf₀, hfx]
      obtain ⟨h3, _⟩ := (g n).property i x
      exact h3
    refine ⟨hmem, ?_⟩
    apply hsep
    intro n
    obtain ⟨h', e'⟩ := (P.j n).property i ⟨f₀ x, hmem⟩
    obtain ⟨h'', e''⟩ := (g n).property i x
    have e3 : (⟨(P.j n).val (f₀ x), h'⟩ : D.fil i) = ⟨(g n).val x, h''⟩ :=
      Subtype.ext (hfx x n)
    have e4 : (P.j n).val (f₀ (F.phi i x)) = (g n).val (F.phi i x) := hfx _ n
    exact e'.symm.trans ((congrArg (fun y => D.phi i y) e3).trans (e''.trans e4.symm))
  exact ⟨⟨f₀, hpres⟩, fun n x => hfx x n⟩

theorem aux_surj {p : ℕ} (F : FilteredFrobenius σ r X) {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D)
    (hExact : ∀ (n : ℕ) (f : Hom F D), p ^ (n + 1) • f = 0 → ∃ f' : Hom F D, p • f' = f) :
    Function.Surjective (compare (F := F) P) := by
  intro t
  have ht : p • t.val = 0 := t.property
  let s : ℕ → Hom F D := fun n =>
    Nat.rec (motive := fun _ => Hom F D) t.val
      (fun _ f => Classical.epsilon (fun f' : Hom F D => p • f' = f)) n
  have hs0 : s 0 = t.val := rfl
  have hstep : ∀ n, p ^ (n + 1) • s n = 0 → p • s (n + 1) = s n := by
    intro n hn
    exact Classical.epsilon_spec (hExact n (s n) hn)
  have h0 : ∀ n, p ^ (n + 1) • s n = 0 := by
    intro n
    induction n with
    | zero => rw [hs0]; simpa using ht
    | succ n ih =>
      rw [pow_succ, mul_nsmul', hstep n ih, ih]
  obtain ⟨f, hf⟩ := aux_lift P s h0 (fun n => hstep n (h0 n))
  refine ⟨f, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact hf 0 x

theorem aux_ker {p : ℕ} (F : FilteredFrobenius σ r X) {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D) :
    (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
  ext f
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨f', rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (P.j 0).val ((p • f').val x) = 0
    rw [aux_nsmul, map_nsmul]
    simpa using P.killed 0 (f'.val x)
  · intro hf
    have hf0 : ∀ x, (P.j 0).val (f.val x) = 0 := by
      intro x
      have h2 := congrArg (fun t : Torsion p F D => t.val.val x) hf
      exact h2
    let g : ℕ → Hom F D := fun n => postcompose (P.j (n + 1)) f
    have hg : ∀ n x, (g n).val x = (P.j (n + 1)).val (f.val x) := fun _ _ => rfl
    have h0 : ∀ n, p ^ (n + 1) • g n = 0 := by
      intro n
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      show (p ^ (n + 1) • g n).val x = 0
      rw [aux_nsmul, hg, aux_pow, hf0]
    have h1 : ∀ n, p • g (n + 1) = g n := by
      intro n
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      show (p • g (n + 1)).val x = (g n).val x
      rw [aux_nsmul, hg, hg, P.transition]
    obtain ⟨f', hf'⟩ := aux_lift P g h0 h1
    refine ⟨f', ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply P.separated
    funext n
    change (P.j n).val ((p • f').val x) = (P.j n).val (f.val x)
    rw [aux_nsmul, map_nsmul, hf', hg, P.transition]

end OMA.S_mo_499544

open OMA.S_mo_499544 in
theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  have key : ∀ f : Hom F A, ((QuotientAddGroup.quotientAddEquivOfEq (aux_ker F P)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (compare (F := F) P)
        (aux_surj F P hExact))) (QuotientAddGroup.mk f) = compare P f := fun f => rfl
  refine ⟨_, key, ?_⟩
  intro g f
  rw [key, key]
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact hG 0 g (f.val x)
