import OMAReductions.R_mo_512692_R1

/-!
# Proof of `mo-512692.R1.H2`

Any coordinate isomorphism `Isomorphic M N` between genus-two models over `ZMod p` preserves
`pointCount ι` for every ring homomorphism `ι : ZMod p →+* L` into a finite field `L` (in
particular for `RingHom.id (ZMod p)` and for any finite extension `L`).

1. Since `L` is finite, `L` is algebraic over `ZMod p` via `ι`, so `IsAlgClosed.lift` yields a
   `ZMod p`-embedding `φ : L →+* AlgebraicClosure (ZMod p)`. By injectivity of `φ`, the polynomial
   identities of `Isomorphic M N` descend to `L`, giving
   `equation ι N x' z' (ι u * y + shift) = (ι u)^2 * equation ι M x z y`.
2. Expressing `pointCount ι M` as the cardinality of canonical weighted projective points
   `(x, z, y)` with `z = 1 ∨ (x = 1 ∧ z = 0)`, the invertible linear transformation `(a, b; c, d)`
   composed with `y ↦ ι u * y + evalForm ι r x z` and weighted normalization
   `(x', z', y') ↦ (t * x', t * z', t^3 * y')` induces a bijection between canonical points of
   `M` and `N`.
-/

namespace OMA.Proof_mo_512692_R1_H2

open OMA.S_mo_512692

private def IsCanon {L : Type*} [Field L] (x z : L) : Prop :=
  z = 1 ∨ (x = 1 ∧ z = 0)

private abbrev CanonPoint {K L : Type*} [Field K] [Field L] (ι : K →+* L) (M : Model K) : Type _ :=
  {p : L × L × L // IsCanon p.1 p.2.1 ∧ equation ι M p.1 p.2.1 p.2.2 = 0}

private lemma canon_ne_zero {L : Type*} [Field L] {x z : L} (h : IsCanon x z) :
    x ≠ 0 ∨ z ≠ 0 := by
  rcases h with rfl | ⟨rfl, _⟩
  · exact Or.inr one_ne_zero
  · exact Or.inl one_ne_zero

private noncomputable def normScale {L : Type*} [Field L] (x z : L) : L := by
  classical
  exact if z ≠ 0 then z⁻¹ else x⁻¹

private lemma normScale_ne_zero {L : Type*} [Field L] {x z : L} (h : x ≠ 0 ∨ z ≠ 0) :
    normScale x z ≠ 0 := by
  classical
  unfold normScale
  split_ifs with hz
  · exact inv_ne_zero hz
  · push Not at hz
    exact inv_ne_zero (h.resolve_right (not_not.mpr hz))

private lemma isCanon_normScale {L : Type*} [Field L] {x z : L} (h : x ≠ 0 ∨ z ≠ 0) :
    IsCanon (normScale x z * x) (normScale x z * z) := by
  classical
  unfold normScale
  split_ifs with hz
  · left; exact inv_mul_cancel₀ hz
  · push Not at hz
    have hx : x ≠ 0 := h.resolve_right (not_not.mpr hz)
    right
    exact ⟨inv_mul_cancel₀ hx, by rw [hz, mul_zero]⟩

private lemma normScale_mul_canon {L : Type*} [Field L] {μ x z : L}
    (hμ : μ ≠ 0) (hc : IsCanon x z) :
    normScale (μ * x) (μ * z) = μ⁻¹ := by
  classical
  unfold normScale
  rcases hc with rfl | ⟨rfl, rfl⟩
  · rw [mul_one, if_pos hμ]
  · rw [mul_zero, mul_one, if_neg (not_not.mpr rfl)]

private lemma canon_proportional_eq {L : Type*} [Field L] {x₁ z₁ x₂ z₂ t : L}
    (h₁ : IsCanon x₁ z₁) (h₂ : IsCanon x₂ z₂) (ht : t ≠ 0)
    (hx : x₂ = t * x₁) (hz : z₂ = t * z₁) :
    t = 1 ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  rcases h₁ with rfl | ⟨rfl, rfl⟩ <;> rcases h₂ with rfl | ⟨rfl, rfl⟩
  · have ht1 : t = 1 := by simpa using hz.symm
    exact ⟨ht1, by rw [hx, ht1, one_mul], rfl⟩
  · exfalso; simp at hz; exact ht hz.symm
  · exfalso; simp at hz
  · have ht1 : t = 1 := by simpa using hx.symm
    exact ⟨ht1, rfl, rfl⟩

private lemma evalForm_scale {K L : Type*} [Field K] [Field L] {d : ℕ} (ι : K →+* L)
    (g : BinaryForm K d) (t x z : L) :
    evalForm ι g (t * x) (t * z) = t ^ d * evalForm ι g x z := by
  simp only [evalForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val + (d - j.val) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  rw [mul_pow, mul_pow]
  calc ι (g j) * (t ^ j.val * x ^ j.val) * (t ^ (d - j.val) * z ^ (d - j.val))
      = (t ^ j.val * t ^ (d - j.val)) * (ι (g j) * x ^ j.val * z ^ (d - j.val)) := by ring
    _ = t ^ (j.val + (d - j.val)) * (ι (g j) * x ^ j.val * z ^ (d - j.val)) := by rw [pow_add]
    _ = t ^ d * (ι (g j) * x ^ j.val * z ^ (d - j.val)) := by rw [hj]

private lemma equation_scale {K L : Type*} [Field K] [Field L] (ι : K →+* L) (M : Model K)
    (t x z y : L) :
    equation ι M (t * x) (t * z) (t ^ 3 * y) = t ^ 6 * equation ι M x z y := by
  simp only [equation, evalForm_scale]
  ring

private lemma map_evalForm {K L E : Type*} [Field K] [Field L] [Field E] {d : ℕ}
    (ι : K →+* L) (φ : L →+* E) (g : BinaryForm K d) (x z : L) :
    φ (evalForm ι g x z) = evalForm (φ.comp ι) g (φ x) (φ z) := by
  simp only [evalForm, map_sum, map_mul, map_pow, RingHom.comp_apply]

private lemma card_canonPoint_eq_pointCount {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (M : Model K) :
    Nat.card (CanonPoint ι M) = pointCount ι M := by
  classical
  let T := (Σ x : L, {y : L // equation ι M x 1 y = 0}) ⊕ {y : L // equation ι M 1 0 y = 0}
  let toT : CanonPoint ι M → T := fun ⟨⟨x, z, y⟩, hcan, heq⟩ =>
    if hz : z = 1 then
      Sum.inl ⟨x, ⟨y, hz ▸ heq⟩⟩
    else
      have h10 : x = 1 ∧ z = 0 := hcan.resolve_left hz
      Sum.inr ⟨y, h10.1 ▸ h10.2 ▸ heq⟩
  let ofT : T → CanonPoint ι M
    | Sum.inl ⟨x, ⟨y, hy⟩⟩ => ⟨(x, 1, y), ⟨Or.inl rfl, hy⟩⟩
    | Sum.inr ⟨y, hy⟩ => ⟨(1, 0, y), ⟨Or.inr ⟨rfl, rfl⟩, hy⟩⟩
  have hleft : Function.LeftInverse ofT toT := by
    intro ⟨⟨x, z, y⟩, hcan, heq⟩
    dsimp only [toT]
    split_ifs with hz
    · subst hz; rfl
    · have h10 : x = 1 ∧ z = 0 := hcan.resolve_left hz
      rcases h10 with ⟨rfl, rfl⟩
      rfl
  have hright : Function.RightInverse ofT toT := by
    rintro (⟨x, ⟨y, hy⟩⟩ | ⟨y, hy⟩)
    · simp [ofT, toT]
    · simp [ofT, toT]
  let e : CanonPoint ι M ≃ T := ⟨toT, ofT, hleft, hright⟩
  have hfin1 : ∀ x : L, Finite {y : L // equation ι M x 1 y = 0} := fun _ => inferInstance
  have hfin2 : Finite {y : L // equation ι M 1 0 y = 0} := inferInstance
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sigma]
  rfl

private lemma pointCount_eq_of_isomorphic {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (M N : Model (ZMod p)) (hiso : Isomorphic M N) :
    pointCount ι M = pointCount ι N := by
  classical
  rcases hiso with ⟨a, b, c, d, u, hdet, hu, r, hpoly⟩
  -- Embed L into AlgebraicClosure (ZMod p) over ZMod p
  let : Algebra (ZMod p) L := ι.toAlgebra
  have : Module.Finite (ZMod p) L := Module.Finite.of_finite
  have : Algebra.IsIntegral (ZMod p) L := Algebra.IsIntegral.of_finite (ZMod p) L
  have : Algebra.IsAlgebraic (ZMod p) L := Algebra.IsIntegral.isAlgebraic
  let φ : L →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  have hcomp : φ.toRingHom.comp ι = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) := by
    ext k
    exact φ.commutes k
  have hpolyL : ∀ x z : L,
      let x' := ι a * x + ι b * z
      let z' := ι c * x + ι d * z
      let shift := evalForm ι r x z
      evalForm ι N.h x' z' = ι u * evalForm ι M.h x z - 2 * shift ∧
      evalForm ι N.f x' z' =
        (ι u) ^ 2 * evalForm ι M.f x z + shift ^ 2 + evalForm ι N.h x' z' * shift := by
    intro x z
    have hAC := hpoly (φ x) (φ z)
    have hx' : φ (ι a * x + ι b * z) =
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a * φ x +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b * φ z := by
      simp [map_add, map_mul, ← hcomp]
    have hz' : φ (ι c * x + ι d * z) =
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c * φ x +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) d * φ z := by
      simp [map_add, map_mul, ← hcomp]
    have heval : ∀ {deg : ℕ} (g : BinaryForm (ZMod p) deg) (s t : L),
        φ (evalForm ι g s t) =
          evalForm (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g (φ s) (φ t) := by
      intro deg g s t
      rw [← hcomp]
      exact map_evalForm ι φ.toRingHom g s t
    constructor
    · apply φ.injective
      change φ _ = φ _
      rw [heval, hx', hz', map_sub, map_mul, map_mul, map_ofNat, heval, heval]
      have hu' : φ (ι u) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u := by
        simpa using congrFun (congrArg DFunLike.coe hcomp) u
      rw [hu']
      exact hAC.1
    · apply φ.injective
      change φ _ = φ _
      rw [heval, hx', hz', map_add, map_add, map_mul, map_pow, map_pow, map_mul,
        heval, heval, heval, hx', hz']
      have hu' : φ (ι u) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u := by
        simpa using congrFun (congrArg DFunLike.coe hcomp) u
      rw [hu']
      exact hAC.2
  -- Equation transfer identity over L
  have heq_transfer : ∀ x z y : L,
      equation ι N (ι a * x + ι b * z) (ι c * x + ι d * z) (ι u * y + evalForm ι r x z) =
        (ι u) ^ 2 * equation ι M x z y := by
    intro x z y
    obtain ⟨hh, hf⟩ := hpolyL x z
    simp only [equation]
    rw [hf, hh]
    ring
  have hdetL : ι a * ι d - ι b * ι c ≠ 0 := by
    have : ι a * ι d - ι b * ι c = ι (a * d - b * c) := by simp
    rw [this]
    exact fun h => hdet (ι.injective (by simpa using h))
  have huL : ι u ≠ 0 := fun h => hu (ι.injective (by simpa using h))
  have hlin_ne : ∀ x z : L, (x ≠ 0 ∨ z ≠ 0) →
      (ι a * x + ι b * z ≠ 0 ∨ ι c * x + ι d * z ≠ 0) := by
    intro x z hxz
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have hx0 : (ι a * ι d - ι b * ι c) * x = 0 := by linear_combination ι d * h1 - ι b * h2
    have hz0 : (ι a * ι d - ι b * ι c) * z = 0 := by linear_combination -ι c * h1 + ι a * h2
    rcases hxz with hx | hz
    · exact hx ((mul_eq_zero.mp hx0).resolve_left hdetL)
    · exact hz ((mul_eq_zero.mp hz0).resolve_left hdetL)
  -- Define bijection Φ : CanonPoint ι M → CanonPoint ι N
  let Φ : CanonPoint ι M → CanonPoint ι N := fun ⟨⟨x, z, y⟩, hcan, heq⟩ =>
    let x' := ι a * x + ι b * z
    let z' := ι c * x + ι d * z
    let y' := ι u * y + evalForm ι r x z
    let t := normScale x' z'
    have hne : x' ≠ 0 ∨ z' ≠ 0 := hlin_ne x z (canon_ne_zero hcan)
    ⟨(t * x', t * z', t ^ 3 * y'),
      ⟨isCanon_normScale hne, by
        rw [equation_scale, heq_transfer, heq, mul_zero, mul_zero]⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨x₁, z₁, y₁⟩, hcan₁, heq₁⟩ ⟨⟨x₂, z₂, y₂⟩, hcan₂, heq₂⟩ hEq
    have hval := congrArg Subtype.val hEq
    simp only [Φ, Prod.mk.injEq] at hval
    rcases hval with ⟨hx_eq, hz_eq, hy_eq⟩
    set x₁' := ι a * x₁ + ι b * z₁
    set z₁' := ι c * x₁ + ι d * z₁
    set x₂' := ι a * x₂ + ι b * z₂
    set z₂' := ι c * x₂ + ι d * z₂
    set t₁ := normScale x₁' z₁'
    set t₂ := normScale x₂' z₂'
    have ht₁ : t₁ ≠ 0 := normScale_ne_zero (hlin_ne x₁ z₁ (canon_ne_zero hcan₁))
    have ht₂ : t₂ ≠ 0 := normScale_ne_zero (hlin_ne x₂ z₂ (canon_ne_zero hcan₂))
    let s := t₁ / t₂
    have hs : s ≠ 0 := div_ne_zero ht₁ ht₂
    have hx' : x₂' = s * x₁' := by
      dsimp [s]; field_simp [ht₂]; linear_combination -hx_eq
    have hz' : z₂' = s * z₁' := by
      dsimp [s]; field_simp [ht₂]; linear_combination -hz_eq
    have hx_prop : x₂ = s * x₁ := by
      have : (ι a * ι d - ι b * ι c) * (x₂ - s * x₁) = 0 := by
        linear_combination ι d * hx' - ι b * hz'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdetL)
    have hz_prop : z₂ = s * z₁ := by
      have : (ι a * ι d - ι b * ι c) * (z₂ - s * z₁) = 0 := by
        linear_combination -ι c * hx' + ι a * hz'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdetL)
    obtain ⟨hs1, hx12, hz12⟩ := canon_proportional_eq hcan₁ hcan₂ hs hx_prop hz_prop
    have ht12 : t₁ = t₂ := by
      have : t₁ / t₂ = 1 := hs1
      exact (div_eq_one_iff_eq ht₂).mp this
    have hy' : ι u * y₁ + evalForm ι r x₁ z₁ = ι u * y₂ + evalForm ι r x₂ z₂ := by
      have hpow : t₁ ^ 3 ≠ 0 := pow_ne_zero 3 ht₁
      rw [← ht12] at hy_eq
      exact mul_left_cancel₀ hpow hy_eq
    dsimp only at hx12 hz12
    rw [hx12, hz12] at hy'
    have hy12 : y₁ = y₂ := mul_left_cancel₀ huL (add_right_cancel hy')
    exact Subtype.ext (by dsimp only; rw [hx12, hz12, hy12])
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨⟨x₀', z₀', y₀'⟩, hcan', heq'⟩
    set Δ := ι a * ι d - ι b * ι c
    let xtilde := (ι d * x₀' - ι b * z₀') / Δ
    let ztilde := (-ι c * x₀' + ι a * z₀') / Δ
    have hmap_x : ι a * xtilde + ι b * ztilde = x₀' := by
      dsimp [xtilde, ztilde]; field_simp [hdetL]; dsimp [Δ]; ring
    have hmap_z : ι c * xtilde + ι d * ztilde = z₀' := by
      dsimp [xtilde, ztilde]; field_simp [hdetL]; dsimp [Δ]; ring
    have htilde_ne : xtilde ≠ 0 ∨ ztilde ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨h1, h2⟩
      rw [h1, h2, mul_zero, mul_zero, add_zero] at hmap_x hmap_z
      rcases canon_ne_zero hcan' with hx | hz
      · exact hx hmap_x.symm
      · exact hz hmap_z.symm
    let μ := normScale xtilde ztilde
    have hμ : μ ≠ 0 := normScale_ne_zero htilde_ne
    let x := μ * xtilde
    let z := μ * ztilde
    have hcan : IsCanon x z := isCanon_normScale htilde_ne
    have hgx : ι a * x + ι b * z = μ * x₀' := by
      dsimp [x, z]; linear_combination μ * hmap_x
    have hgz : ι c * x + ι d * z = μ * z₀' := by
      dsimp [x, z]; linear_combination μ * hmap_z
    let y := (ι u)⁻¹ * (μ ^ 3 * y₀' - evalForm ι r x z)
    have hy_lin : ι u * y + evalForm ι r x z = μ ^ 3 * y₀' := by
      dsimp [y]
      rw [mul_inv_cancel_left₀ huL]
      ring
    have heqM : equation ι M x z y = 0 := by
      have h1 := heq_transfer x z y
      rw [hgx, hgz, hy_lin, equation_scale, heq', mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 huL)
    refine ⟨⟨(x, z, y), hcan, heqM⟩, Subtype.ext ?_⟩
    simp only [Φ, hgx, hgz, hy_lin, normScale_mul_canon hμ hcan', Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
    · rw [← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
    · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, one_mul]
  rw [← card_canonPoint_eq_pointCount ι M, ← card_canonPoint_eq_pointCount ι N]
  exact Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

end OMA.Proof_mo_512692_R1_H2

open OMA.S_mo_512692 OMA.Proof_mo_512692_R1_H2

theorem OMA.solution : OMA.R_mo_512692_R1.H2 := by
  intro p _ L _ _ ι M N hiso
  exact ⟨pointCount_eq_of_isomorphic (RingHom.id (ZMod p)) M N hiso,
    pointCount_eq_of_isomorphic ι M N hiso⟩
