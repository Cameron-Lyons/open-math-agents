import PositiveDualPoints
import BSDCongruentPrimeFamily

/-! Dyadic vanishing for y²=x³+4p²x with p prime congruent to 3 modulo 8.
This uses the local quartic criteria and the registered cocycle bridge
in @kaleidoKurt's BSDCongruentPrimeFamily (desk note #506804), pinned to
kaleidoKurt/open-math-agents commit de0b83ccad5f2ae223ac490cd12dbac091baa84c,
support/BSDCongruentPrimeFamily.lean. PositiveDualPoints and its dependency
ShaShortNative are in the same certificate directory. -/
namespace BSDPositiveDualFamily
open WeierstrassCurve BSDPositiveDualPoints
open BSDResearch BSDQuarticCharacters BSDQuarticCorrection BSDQuarticIsogeny BSDQuarticSupport
open NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

private theorem ell {p : ℚ} (hp : p ≠ 0) : (D p).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero,BSDIsogenyChord.discr]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)))

private theorem normalize_local (q : ℕ) (d : ℚ) (V : Type*) [Field V] [Algebra ℚ V]
    (h : dualQuarticPoint (4*(q:ℚ)^2) d V) :
    Soluble (algebraMap ℚ V d) (algebraMap ℚ V (-((q:ℚ)^2))) := by
  let : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
  obtain ⟨u,v,w,huv,he⟩ := h
  refine ⟨u,2*v,w,huv.imp_right (mul_ne_zero two_ne_zero),?_⟩
  simp only [map_neg,map_mul,map_ofNat,map_pow] at he ⊢
  linear_combination he

private theorem normalize_radical {p d s r : ℚ} (hp : p ≠ 0) (hr : r ≠ 0)
    (hds : d=s*r^2) (hs : s=1 ∨ s= -1 ∨ s=p ∨ s= -p)
    {t : Ω} (ht : t^2 = algebraMap ℚ Ω d) {c : G → (W p).Point} {hT : (W p).Nonsingular 0 0}
    (hc : ∀ σ:G, (σ.toAlgHom t=t ∧ c σ=0) ∨ (σ.toAlgHom t= -t ∧ c σ=Affine.Point.some 0 0 hT)) :
    ∃ Q : (W p).Point, ∀ σ:G, c σ = Affine.Point.map (W' := D p) σ.toAlgHom Q-Q := by
  have hr' : (r:Ω) ≠ 0 := Rat.cast_ne_zero.mpr hr
  have hrat (a:ℚ) : algebraMap ℚ Ω a = (a:Ω) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Ω) a
  have hu : (t/(r:Ω))^2=(s:Ω) := by
    rw [div_pow,ht,hds,map_mul,map_pow,hrat,hrat]
    field_simp
  apply realize_normalized hp hs hu
  intro σ
  rcases hc σ with ⟨hs',hc'⟩|⟨hs',hc'⟩
  · exact Or.inl ⟨by rw [map_div₀,hs',map_ratCast],hc'⟩
  · exact Or.inr ⟨by rw [map_div₀,hs',map_ratCast,neg_div],hc'⟩

private theorem principal (q : ℕ) (hq : q.Prime) (h8 : q%8=3)
    (c : locallyTrivialCocycles (D (q:ℚ))) (h2 : ∀ σ, 2 • c.val σ = 0) :
    ∃ Q : (W (q:ℚ)).Point, ∀ σ:G, c.val σ = Affine.Point.map (W' := D (q:ℚ)) σ.toAlgHom Q-Q := by
  let E := D (q:ℚ)
  have hq0 : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  let : E.IsElliptic := ell hq0
  have S : Short E := ⟨rfl,rfl,rfl,rfl⟩
  have hb : E.a₄ ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)
  have hT : (E⁄Ω).toAffine.Nonsingular 0 0 :=
    Affine.equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by simp [baseChange,S.a₆]))
  have hT2 : (2:ℕ) • Affine.Point.some 0 0 hT = 0 := by
    rw [two_nsmul,Affine.Point.add_self_of_Y_eq (by simp [Affine.negY,baseChange,S.a₃])]
  obtain ⟨d,t,ht,hd,hc⟩ := complementary_radical E S hb c h2
  have hd0 : d ≠ 0 := fun hz => by rw [hz,map_zero] at hd; exact pow_ne_zero 2 ht hd
  have hsq : IsSquare d := by
    apply dual_square hq h8 hd0
    · intro l hl
      have h := finite_places (b:=4*(q:ℚ)^2) (d:=d)
        (fun v => original_of_local_trivial E S hb ht hd c h2 (c.property.2.2.2 v) hc) l
      simpa using h
    · have h := real_place (b:=4*(q:ℚ)^2) (d:=d)
        (fun v => original_of_local_trivial E S hb ht hd c h2 (c.property.2.2.1 v) hc)
      simpa using h
  obtain ⟨w,hw⟩ := hsq
  have hroot : t^2=(algebraMap ℚ Ω w)^2 := by
    rw [hd,hw,map_mul,pow_two]
    congr 1 <;> exact DFunLike.congr_fun (Subsingleton.elim _ _) w
  have hfix (σ:G) : σ.toAlgHom t=t := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hroot with h|h <;> rw [h] <;> simp
  have hline (σ:G) : c.val σ=0 ∨ c.val σ=Affine.Point.some 0 0 hT := by
    apply torsion_line S.bc (h2 σ)
    apply mul_right_cancel₀ ht
    rw [one_mul,← hc,hfix]
  obtain ⟨d',t',ht',hd',hc'⟩ := radical_of_line E c hT2 hline
  have hd0' : d' ≠ 0 := fun hz => by rw [hz,map_zero] at hd'; exact pow_ne_zero 2 ht' hd'
  have hf (v : HeightOneSpectrum (𝓞 ℚ)) :
      Soluble (algebraMap ℚ (v.adicCompletion ℚ) d') (algebraMap ℚ (v.adicCompletion ℚ) (-((q:ℚ)^2))) :=
    normalize_local q d' _ (dual_of_local_trivial E E.a₄ d' S.a₁ S.a₂ S.a₃ rfl S.a₆ hb ht' hd' c (c.property.2.2.2 v) hc')
  obtain ⟨a,r,ha,hr,he⟩ := original_support hq hd0' (fun l hl => by simpa using finite_places hf l)
  rcases ha with ha | ha <;> subst a <;> rcases he with he | he
  · exact normalize_radical hq0 hr (s:=1) (by simpa using he) (by simp) hd' hc'
  · exact normalize_radical hq0 hr (s:= -1) (by simpa using he) (by simp) hd' hc'
  · exact normalize_radical hq0 hr (s:=(q:ℚ)) he (by simp) hd' hc'
  · exact normalize_radical hq0 hr (s:= -(q:ℚ)) (by simpa using he) (by simp) hd' hc'

/-- Every dyadic torsion class on the positive dual is zero. -/
theorem dyadic_zero (q : ℕ) (hq : q.Prime) (h8 : q%8=3) (n : ℕ)
    (x : (D (q:ℚ)).tateShafarevich) (hx : (2^n : ℕ) • x=0) : x=0 := by
  let : (D (q:ℚ)).IsElliptic := ell (Nat.cast_ne_zero.mpr hq.ne_zero)
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_nsmul] at hx
    exact sha_two_of_principal _ (principal q hq h8) x (ih (2 • x) hx)

theorem layer_card (q : ℕ) (hq : q.Prime) (h8 : q%8=3) (n : ℕ) :
    Nat.card {x : (D (q:ℚ)).tateShafarevich // (2^n:ℕ) • x=0}=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨0,by simp⟩,fun x => Subtype.ext (dyadic_zero q hq h8 n x.val x.property)⟩

end
end BSDPositiveDualFamily
#print axioms BSDPositiveDualFamily.dyadic_zero
#print axioms BSDPositiveDualFamily.layer_card
