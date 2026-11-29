import BSDCongruentPrimeFamily

/-! Direct two-descent on the congruent-number curve of area one. The cohomological
and quartic support lemmas come from @kaleidoKurt's BSDCongruentPrimeFamily.lean
at de0b83ccad5f2ae223ac490cd12dbac091baa84c. -/
namespace CongruentOne
open WeierstrassCurve WeierstrassCurve.Affine BSDResearch BSDQuarticCharacters
open BSDQuarticCorrection BSDQuarticIsogeny BSDQuarticSupport
open NumberField IsDedekindDomain OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
abbrev E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-1,0⟩
abbrev Ω := AlgebraicClosure ℚ
abbrev W := E⁄Ω
abbrev G := Field.absoluteGaloisGroup ℚ

private instance : E.IsElliptic := by
  constructor
  norm_num [isUnit_iff_ne_zero,E,Δ,b₂,b₄,b₆,b₈]

private theorem unitVal (m l : ℕ) (h : ¬ l ∣ m) : padicValRat l (m:ℚ) = 0 := by
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd h]; rfl

private theorem original {d : ℚ} (hd : d ≠ 0)
    (hf : ∀ v : HeightOneSpectrum (𝓞 ℚ), originalQuarticPoint E.a₄ d (v.adicCompletion ℚ)) :
    ∃ (P : E.Point) (r : ℚ), xClass E P = d*r^2 := by
  have loc (l : ℕ) [Fact l.Prime] : Soluble (d:ℚ_[l]) (-1) := by
    simpa using finite_places (b:=(-1:ℚ)) hf l
  obtain ⟨s,t,_,hdiv,ht,h⟩ := quartic_support (b:=(-1:ℚ)) (N:=1) hd (by decide)
    (by decide) (fun l hl hn => by simp [padicValRat.neg]) (fun l _ => by simpa using loc l)
  have hs : s = 1 := Nat.eq_one_of_dvd_one hdiv
  subst s
  rcases h with h|h <;> subst d
  · refine ⟨0,1/t,?_⟩
    norm_num [xClass,E] <;> field_simp
  · have ht0 : E.Nonsingular 0 0 := Affine.equation_iff_nonsingular.mp
      ((Affine.equation_iff _ _).mpr (by simp [E]))
    refine ⟨Point.some 0 0 ht0,1/t,?_⟩
    norm_num [xClass,E] <;> field_simp

theorem dual_classes {d : ℚ} (hd : d ≠ 0)
    (hf : ∀ (l : ℕ) [Fact l.Prime], Soluble (d:ℚ_[l]) 4)
    (hi : Soluble (d:ℝ) 4) : ∃ s t : ℚ, (s=1 ∨ s=2) ∧ t≠0 ∧ d=s*t^2 := by
  have hpos : 0 < (d:ℝ) := by
    obtain ⟨u,v,w,huv,he⟩ := hi
    by_contra! hn
    have pos : 0 < (d:ℝ)^2*u^4+4*v^4 := by
      have hdn : (d:ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd
      rcases huv with hu|hv <;> positivity
    rw [← he] at pos
    exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg w))
  have hdpos : 0 < d := by exact_mod_cast hpos
  obtain ⟨s,t,sfree,hdiv,ht,h⟩ := quartic_support (b:=(4:ℚ)) (N:=2) hd (by norm_num)
    (by decide) (fun l hl hn => by
      have h : ¬ l ∣ 4 := by rw [show 4=2*2 by decide,hl.dvd_mul]; tauto
      exact unitVal 4 l h) (fun l _ => by simpa using hf l)
  have hd' := h.resolve_right (by
    intro hneg
    have nn : 0 ≤ (s:ℚ)*t^2 := by positivity
    linarith)
  have all : ∀ s ∈ (2:ℕ).divisors, s=1 ∨ s=2 := by decide
  rcases all s (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) with rfl|rfl
  · exact ⟨1,t,Or.inl rfl,ht,hd'⟩
  · exact ⟨2,t,Or.inr rfl,ht,hd'⟩

/-- A point on E over Q(√2) which becomes its translate by (0,0)
under the nontrivial automorphism. Its double descends to Q. -/
private theorem realizeTwo {u : Ω} (hu : u^2=2) {c : G → W.toAffine.Point}
    {hT : W.toAffine.Nonsingular 0 0}
    (hc : ∀ σ:G, (σ.toAlgHom u=u ∧ c σ=0) ∨ (σ.toAlgHom u= -u ∧ c σ=Point.some 0 0 hT)) :
    ∃ Q : W.toAffine.Point, ∀ σ:G, c σ=Point.map (W' := E) σ.toAlgHom Q-Q := by
  let x := 1+u
  let y := u*x
  have quad : x^2=2*x+1 := by dsimp [x]; linear_combination hu
  have hx : x ≠ 0 := by intro h; rw [h] at quad; norm_num at quad
  have eqn : y^2 = x^3 - 1*x := by dsimp [y]; linear_combination x^2*hu-x*quad
  have S : Short W.toAffine := (show Short E from ⟨rfl,rfl,rfl,rfl⟩).bc
  have coeff : W.a₄ = -1 := by norm_num [W,E,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hxy : W.toAffine.Nonsingular x y := by
    apply Affine.equation_iff_nonsingular.mp
    apply (Affine.equation_iff _ _).mpr
    simp only [S.a₁,S.a₂,S.a₃,S.a₆,coeff,zero_mul,add_zero]
    linear_combination eqn
  refine ⟨Point.some x y hxy, fun σ => ?_⟩
  rcases hc σ with ⟨hs,hz⟩|⟨hs,hc'⟩
  · rw [hz,eq_sub_iff_add_eq,zero_add,Point.map_some,Point.some.injEq]
    simp only [x,y,map_div₀,map_mul,map_add,map_one,map_ofNat,hs,and_self]
  have normX : σ.toAlgHom x*x= -1 := by
    simp only [x,map_add,map_one,hs]
    linear_combination -hu
  have normY : σ.toAlgHom y*x^2=1*y := by
    dsimp [y]; rw [map_mul,hs]
    linear_combination -u*x*normX
  have slope : W.toAffine.slope x 0 y 0=y/x := by rw [Affine.slope_of_X_ne hx]; simp
  rw [hc',eq_sub_iff_add_eq,add_comm,Point.map_some,Point.add_of_X_ne hx,Point.some.injEq]
  constructor
  · simp [Affine.addX,slope]
    field_simp
    linear_combination eqn-x*normX
  · simp [Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,slope]
    field_simp
    linear_combination -(x*normY + y*eqn)

private theorem principalLine (c : locallyTrivialCocycles E) {hT : W.toAffine.Nonsingular 0 0}
    (hT2 : (2:ℕ) • Point.some 0 0 hT=0)
    (hline : ∀ σ:G, c.val σ=0 ∨ c.val σ=Point.some 0 0 hT) :
    ∃ Q : W.toAffine.Point, ∀ σ:G, c.val σ=Point.map (W' := E) σ.toAlgHom Q-Q := by
  obtain ⟨d,t,ht,hd,hc⟩ := radical_of_line E c hT2 hline
  have hd0 : d≠0 := by intro h; rw [h,map_zero] at hd; exact pow_ne_zero 2 ht hd
  have adapt (V : Type) [Field V] [Algebra ℚ V] (sol : dualQuarticPoint E.a₄ d V) :
      Soluble (algebraMap ℚ V d) (algebraMap ℚ V (4:ℚ)) := by
    obtain ⟨a,b,w,hab,h⟩ := sol
    refine ⟨a,b,w,hab,h.trans ?_⟩
    change _ - 4 * algebraMap ℚ V (-1) * _ = _
    simp only [map_neg,map_ofNat,map_one]
    ring
  have hb : E.a₄ ≠ 0 := by norm_num [E]
  obtain ⟨s,r,hs,hr,hds⟩ := dual_classes hd0
    (fun l _ => by simpa using finite_places (b:=4) (fun v => adapt (v.adicCompletion ℚ)
      (dual_of_local_trivial E _ d rfl rfl rfl rfl rfl hb ht hd c (c.property.2.2.2 v) hc)) l)
    (by simpa using real_place (b:=4) (fun v => adapt v.Completion
      (dual_of_local_trivial E _ d rfl rfl rfl rfl rfl hb ht hd c (c.property.2.2.1 v) hc)))
  let u := t/(r:Ω)
  have hrat (f : ℚ →+* Ω) (a:ℚ) : f a = (a:Ω) := by
    simpa only [Rat.cast_id] using map_ratCast f a
  have hr' : (r:Ω) ≠ 0 := Rat.cast_ne_zero.mpr hr
  have hu : u^2=(s:Ω) := by
    dsimp [u]; rw [div_pow,hd,hds,map_mul,map_pow]
    simp only [hrat]
    field_simp
  have hc' (σ:G) : (σ.toAlgHom u=u ∧ c.val σ=0) ∨
      (σ.toAlgHom u= -u ∧ c.val σ=Point.some 0 0 hT) := by
    rcases hc σ with ⟨h,hz⟩|⟨h,hz⟩
    · exact .inl ⟨by simp only [u,map_div₀,map_ratCast,h],hz⟩
    · exact .inr ⟨by simp only [u,map_div₀,map_ratCast,h,neg_div],hz⟩
  rcases hs with rfl|rfl
  · push_cast at hu
    rw [sq_eq_one_iff] at hu
    refine ⟨0,fun σ => ?_⟩
    rcases hu with h|h <;> have hh := hc' σ <;> norm_num [h] at hh ⊢ <;> exact hh
  · apply realizeTwo (by simpa using hu) hc'

private theorem principal (c : locallyTrivialCocycles E) (h2 : ∀ σ, 2 • c.val σ=0) :
    ∃ Q : W.toAffine.Point, ∀ σ:G, c.val σ=Point.map (W' := E) σ.toAlgHom Q-Q := by
  have S : Short E := ⟨rfl,rfl,rfl,rfl⟩
  have hb : E.a₄ ≠ 0 := by norm_num [E]
  have hT : W.toAffine.Nonsingular 0 0 :=
    Affine.equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr (by simp [WeierstrassCurve.baseChange]))
  have hT2 : (2:ℕ) • Point.some 0 0 hT=0 := by
    rw [two_nsmul,Point.add_self_of_Y_eq (by simp [Affine.negY,WeierstrassCurve.baseChange])]
  obtain ⟨d,t,ht,hd,hc⟩ := complementary_radical E S hb c h2
  have hd0 : d≠0 := by intro h; rw [h,map_zero] at hd; exact pow_ne_zero 2 ht hd
  obtain ⟨P,r,hr⟩ := original hd0 (fun v => original_of_local_trivial E S hb ht hd c h2 (c.property.2.2.2 v) hc)
  obtain ⟨Q,hQ⟩ := correct_to_line E S hb (hT:=hT) hd c h2 hc P hr
  change W.toAffine.Point at Q
  obtain ⟨U,hU⟩ := principalLine (shiftCocycle c Q) hT2 hQ
  refine ⟨Q+U,fun σ => ?_⟩
  let a : W.toAffine.Point := c.val σ
  let f : W.toAffine.Point →+ W.toAffine.Point := Point.map (W' := E) σ.toAlgHom
  have h : a - (f Q - Q) = f U - U := hU σ
  change a = f (Q+U)-(Q+U)
  rw [map_add]
  calc
    a = (a - (f Q-Q)) + (f Q-Q) := by abel
    _ = _ := by rw [h]; abel

/-- Every dyadic torsion layer of the registered Tate–Shafarevich group is trivial. -/
theorem dyadic_zero (n : ℕ) (x : E.tateShafarevich) (hx : (2^n:ℕ) • x=0) : x=0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_nsmul] at hx
    exact sha_two_of_principal E principal x (ih (2 • x) hx)

/-- The desk's infinite-height exclusion on the base curve E₁. -/
theorem no_height : ¬∃ x : E.tateShafarevich, x≠0 ∧ (2:ℕ) • x=0 ∧
    ∀ n : ℕ, ∃ y : E.tateShafarevich, (2^n:ℕ) • y=x := by
  rintro ⟨x,hn,h,_⟩
  exact hn (dyadic_zero 1 x (by simpa using h))

end
end CongruentOne
#print axioms CongruentOne.dyadic_zero
#print axioms CongruentOne.no_height
