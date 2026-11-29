import RankTwoSha

/-! Count the rational quotient by doubling using the two finite sets of descent
characters of the congruent-number curve of area 34. -/
namespace Congruent34
open WeierstrassCurve WeierstrassCurve.Affine BSDResearch BSDQuarticCharacters
open BSDQuarticCorrection BSDQuarticIsogeny BSDQuarticSupport BSDFiniteSelmer
open NumberField IsDedekindDomain OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

private instance : E.IsElliptic := by
  constructor
  norm_num [isUnit_iff_ne_zero,E,Δ,b₂,b₄,b₆,b₈]

private abbrev Cocycles := localCocycles E 2
private def firstValues : Fin 8 → ℚ := ![1,-1,2,-2,17,-17,34,-34]
private def root (s : ℚ) : Ω := (IsAlgClosed.exists_pow_nat_eq (s:Ω) (n:=2) (by decide)).choose
private theorem root_sq (s : ℚ) : (root s)^2=(s:Ω) :=
  (IsAlgClosed.exists_pow_nat_eq (s:Ω) (n:=2) (by decide)).choose_spec
private def character (s : ℚ) (σ : G) : Ω := σ.toAlgHom (root s) / root s

/-- Dividing a chosen radical by a rational square factor leaves its character unchanged. -/
private theorem normalize {s r d : ℚ} {t : Ω} (hr : r≠0) (ht : t≠0)
    (hds : d=s*r^2) (hd : t^2=algebraMap ℚ Ω d) (σ : G) (k : Ω)
    (hk : σ.toAlgHom t=k*t) : character s σ=k := by
  let u := t/(r:Ω)
  have hr' : (r:Ω)≠0 := Rat.cast_ne_zero.mpr hr
  have hrat (f : ℚ →+* Ω) (a:ℚ) : f a=(a:Ω) := by
    simpa only [Rat.cast_id] using map_ratCast f a
  have hu : u^2=(root s)^2 := by
    dsimp [u]; rw [div_pow,hd,hds,map_mul,map_pow,root_sq]
    simp only [hrat]
    field_simp
  have hσ : σ.toAlgHom u=k*u := by
    dsimp [u]; rw [map_div₀,map_ratCast,hk]; ring
  have h0 : root s ≠ 0 := by
    intro hz
    have uz : u=0 := by simpa [hz,sq_eq_zero_iff] using hu
    exact (div_ne_zero ht hr') uz
  apply (div_eq_iff h0).mpr
  rcases eq_or_eq_neg_of_sq_eq_sq u (root s) hu with he|he
  · simpa only [he] using hσ
  · simpa only [he,map_neg,mul_neg,neg_inj] using hσ

private def κ (c : Cocycles) (σ : G) := descentRoot W (c.val.val σ)

private theorem first_signature (c : Cocycles) :
    ∃ i : Fin 8, ∀ σ:G, κ c σ=character (firstValues i) σ := by
  have S : Short E := ⟨rfl,rfl,rfl,rfl⟩
  have hb : E.a₄≠0 := by norm_num [E]
  obtain ⟨d,t,ht,hd,hc⟩ := complementary_radical E S hb c.val c.property
  have hd0 : d≠0 := by intro h; rw [h,map_zero] at hd; exact pow_ne_zero 2 ht hd
  obtain ⟨s,r,hs,hr,he⟩ := original_classes_34 hd0 (fun v =>
    original_of_local_trivial E S hb ht hd c.val c.property (c.val.property.2.2.2 v) hc)
  have get (i : Fin 8) (h : d=firstValues i*r^2) : ∀ σ:G, κ c σ=character (firstValues i) σ :=
    fun σ => (normalize hr ht h hd σ _ (hc σ)).symm
  rcases hs with rfl|rfl|rfl|rfl <;> rcases he with he|he
  · exact ⟨0,get 0 (by change d=(1:ℚ)*r^2; simpa using he)⟩
  · exact ⟨1,get 1 (by change d=(-1:ℚ)*r^2; simpa using he)⟩
  · exact ⟨2,get 2 (by change d=(2:ℚ)*r^2; exact he)⟩
  · exact ⟨3,get 3 (by change d=(-2:ℚ)*r^2; simpa using he)⟩
  · exact ⟨4,get 4 (by change d=(17:ℚ)*r^2; exact he)⟩
  · exact ⟨5,get 5 (by change d=(-17:ℚ)*r^2; simpa using he)⟩
  · exact ⟨6,get 6 (by change d=(34:ℚ)*r^2; exact he)⟩
  · exact ⟨7,get 7 (by change d=(-34:ℚ)*r^2; simpa using he)⟩

private theorem soluble_sub {V : Type*} [Field V] [Algebra ℚ V]
    {c d : G → Affine.Point (E⁄(AlgebraicClosure ℚ))} (hc : locallyTrivial E c V) (hd : locallyTrivial E d V) :
    locallyTrivial E (fun σ => c σ - d σ) V := by
  intro j
  obtain ⟨P,hP⟩ := hc j
  obtain ⟨Q,hQ⟩ := hd j
  refine ⟨P-Q,fun τ σ h => ?_⟩
  dsimp only
  erw [map_sub (Point.map (W' := E) j),hP τ σ h,hQ τ σ h,map_sub]
  abel

private def difference (c d : Cocycles) : Cocycles := by
  refine ⟨⟨fun σ => c.val.val σ - d.val.val σ,?_,?_,?_,?_⟩,?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.val.property.1).comp₂
      (IsLocallyConstant.iff_isOpen_fiber.mpr d.val.property.1) (· - ·)).isOpen_fiber
  · intro σ τ
    simp only [c.val.property.2.1,d.val.property.2.1,map_sub]
    abel
  · exact fun v => soluble_sub (c.val.property.2.2.1 v) (d.val.property.2.2.1 v)
  · exact fun v => soluble_sub (c.val.property.2.2.2 v) (d.val.property.2.2.2 v)
  · intro σ; change 2 • (c.val.val σ-d.val.val σ)=0
    rw [nsmul_sub,c.property,d.property,sub_zero]

private theorem ns0 : W.toAffine.Nonsingular 0 0 :=
  Affine.equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by simp [WeierstrassCurve.baseChange]))
private abbrev T : Affine.Point (E⁄(AlgebraicClosure ℚ)) := Point.some 0 0 ns0
private theorem twoT : (2:ℕ) • T = 0 := by
  rw [two_nsmul,Point.add_self_of_Y_eq (by simp [Affine.negY,WeierstrassCurve.baseChange])]

private theorem line_of_equal (c d : Cocycles) (h : ∀ σ, κ c σ=κ d σ) (σ : G) :
    (difference c d).val.val σ=0 ∨ (difference c d).val.val σ=T := by
  have S : Short E := ⟨rfl,rfl,rfl,rfl⟩
  apply torsion_line S.bc ((difference c d).property σ)
  let a := d.val.val σ
  have kill : (2:ℕ) • a = 0 := d.property σ
  have negA : -a=a := (eq_neg_of_add_eq_zero_left ((two_nsmul a).symm.trans kill)).symm
  change descentRoot W (c.val.val σ-a) = 1
  rw [sub_eq_add_neg,negA]
  refine (descentRoot_add_torsion S.bc (by norm_num [W,E,WeierstrassCurve.baseChange,WeierstrassCurve.map]) (c.val.val σ) a kill).trans ?_
  change κ c σ * κ d σ = 1
  rw [h]
  rcases torsion_sign S.bc (d.property σ) with hv|hv <;> change κ d σ = _ at hv <;> simp [hv]

private def lineValue (s : ℚ) (σ : G) : Affine.Point (E⁄(AlgebraicClosure ℚ)) :=
  if character s σ=1 then 0 else T

private theorem second_signature (c : Cocycles) (hline : ∀ σ:G, c.val.val σ=0 ∨ c.val.val σ=T) :
    ∃ j : Bool, ∀ σ:G, c.val.val σ=lineValue (if j then 17 else 1) σ := by
  obtain ⟨d,t,ht,hd,hc⟩ := radical_of_line E c.val twoT hline
  have hd0 : d≠0 := by intro h; rw [h,map_zero] at hd; exact pow_ne_zero 2 ht hd
  have adapt (V : Type) [Field V] [Algebra ℚ V] (sol : dualQuarticPoint E.a₄ d V) :
      Soluble (algebraMap ℚ V d) (algebraMap ℚ V (4624:ℚ)) := by
    obtain ⟨a,b,w,hab,h⟩ := sol
    refine ⟨a,b,w,hab,h.trans ?_⟩
    change _ - 4 * algebraMap ℚ V (-1156) * _ = _
    simp only [map_neg,map_ofNat]
    ring
  have hb : E.a₄ ≠ 0 := by norm_num [E]
  obtain ⟨s,r,hs,hr,hds⟩ := dual_classes_34 hd0
    (fun l _ => by simpa using finite_places (b:=4624) (fun v => adapt (v.adicCompletion ℚ)
      (dual_of_local_trivial E _ d rfl rfl rfl rfl rfl hb ht hd c.val (c.val.property.2.2.2 v) hc)) l)
    (by simpa using real_place (b:=4624) (fun v => adapt v.Completion
      (dual_of_local_trivial E _ d rfl rfl rfl rfl rfl hb ht hd c.val (c.val.property.2.2.1 v) hc)))
  have key (σ : G) : c.val.val σ=lineValue s σ := by
    rcases hc σ with ⟨hp,hz⟩|⟨hn,hz⟩
    · have v := normalize hr ht hds hd σ 1 (by simpa using hp)
      unfold lineValue; rw [if_pos v]; exact hz
    · have v := normalize hr ht hds hd σ (-1) (by simpa using hn)
      unfold lineValue; rw [if_neg (by rw [v]; norm_num)]; exact hz
  rcases hs with rfl|rfl
  · exact ⟨false,key⟩
  · exact ⟨true,key⟩

/-- At most eight first characters occur. Within a first-character fiber,
subtracting its chosen representative leaves one of at most two line characters. -/
private def cocycleEmbedding : Cocycles ↪ Fin 8 × Bool := by
  let tag (c : Cocycles) := (first_signature c).choose
  let base (i : Set.range tag) : Cocycles := i.property.choose
  have tagBase (c : Cocycles) : tag (base ⟨tag c,⟨c,rfl⟩⟩)=tag c :=
    (show ∃ d, tag d=tag c from ⟨c,rfl⟩).choose_spec
  let offset (c : Cocycles) := difference c (base ⟨tag c,⟨c,rfl⟩⟩)
  have hl (c : Cocycles) : ∀ σ:G, (offset c).val.val σ=0 ∨ (offset c).val.val σ=T := by
    apply line_of_equal
    intro σ
    rw [(first_signature c).choose_spec σ, (first_signature _).choose_spec σ]
    exact congrArg (fun i => character (firstValues i) σ) (tagBase c).symm
  let mark (c : Cocycles) := (second_signature (offset c) (hl c)).choose
  refine ⟨fun c => (tag c,mark c),?_⟩
  intro c d eq
  have he := Prod.mk.inj eq
  have hb : base ⟨tag c,⟨c,rfl⟩⟩ = base ⟨tag d,⟨d,rfl⟩⟩ := congrArg base (Subtype.ext he.1)
  apply Subtype.ext
  apply Subtype.ext
  funext σ
  have hc := (second_signature (offset c) (hl c)).choose_spec σ
  have hd := (second_signature (offset d) (hl d)).choose_spec σ
  change (offset c).val.val σ = lineValue (if mark c then 17 else 1) σ at hc
  change (offset d).val.val σ = lineValue (if mark d then 17 else 1) σ at hd
  have hh := hc.trans ((congrArg (fun j : Bool => lineValue (if j then 17 else 1) σ) he.2).trans hd.symm)
  change c.val.val σ-(base ⟨tag c,⟨c,rfl⟩⟩).val.val σ = d.val.val σ-(base ⟨tag d,⟨d,rfl⟩⟩).val.val σ at hh
  rw [hb] at hh
  exact sub_left_inj.mp hh

/-- The actual rational Mordell–Weil quotient of E_34 by doubling has order sixteen. -/
theorem rational_quotient_card :
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)=16 := by
  let k : (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range) ↪ selmer E 2 :=
    ⟨_,kummer_injective E 2 (geometric_two E).1⟩
  let i := k.trans
    ((selmer_embeds_local E 2).some.trans cocycleEmbedding)
  let := Finite.of_injective _ i.injective
  have hi := Nat.card_le_card_of_injective _ i.injective
  have lo := Nat.card_le_card_of_injective _ quotientEmbedding.injective
  apply le_antisymm
  · simpa using hi
  · simpa using lo

#print axioms rational_quotient_card
end
end Congruent34
