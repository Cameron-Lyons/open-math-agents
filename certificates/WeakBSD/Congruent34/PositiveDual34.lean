import ComplementTests

/-! Direct two-descent on the positive dual of the rank-two area-34
curve. The local supports are Congruent34.original_classes_34 and
Congruent34.dual_classes_34. The translation-by-(0,0) calculation and
normalization of radical representatives use the signed PositiveDualPoints
and PositiveDualFamily certificates cited in ComplementTests.
-/
namespace PositiveDual34
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDPositiveDualPoints
open BSDResearch BSDQuarticCharacters BSDQuarticCorrection BSDQuarticIsogeny BSDQuarticSupport
open NumberField IsDedekindDomain OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
private theorem coeffs (p : ℚ) :
    (W p).a₁=0 ∧ (W p).a₂=0 ∧ (W p).a₃=0 ∧ (W p).a₄=4*(p:Ω)^2 ∧ (W p).a₆=0 := by
  simp [W,D,C,WeierstrassCurve.baseChange,WeierstrassCurve.map]

private theorem ns' {p : ℚ} (hp : p ≠ 0) {x y : Ω} (h : y^2=x^3+4*(p:Ω)^2*x) :
    (W p).Nonsingular x y := by
  change ((C (4*p^2))⁄Ω).Nonsingular x y
  rw [BSDIsogenyBaseChange.C_baseChange]
  apply ns ((map_ne_zero _).mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)))
  have hmap : (algebraMap ℚ Ω) p = (p:Ω) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Ω) p
  simp only [map_mul,map_ofNat,map_pow,hmap]
  linear_combination h

private theorem translated {p : ℚ} {x y u v : Ω} (hx : x ≠ 0)
    {h : (W p).Nonsingular x y} {h' : (W p).Nonsingular u v}
    {hT : (W p).Nonsingular 0 0}
    (hX : u*x=4*(p:Ω)^2) (hY : v*x^2= -(4*(p:Ω)^2*y)) :
    Point.some u v h' = Point.some x y h + Point.some 0 0 hT := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := coeffs p
  have he : y^2=x^3+4*(p:Ω)^2*x := by simpa [h1,h2,h3,h4,h6] using (Affine.equation_iff x y).mp h.1
  have hs : (W p).slope x 0 y 0=y/x := by rw [Affine.slope_of_X_ne hx]; simp
  rw [Point.add_of_X_ne hx,Point.some.injEq]
  constructor
  · simp [Affine.addX,hs]
    field_simp
    linear_combination x*hX - he
  · simp [Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,hs]
    field_simp
    linear_combination x*hY + y*he

private theorem realizes {p : ℚ} {c : G → (W p).Point} {hT : (W p).Nonsingular 0 0}
    {u x y : Ω} (hx : x ≠ 0) (hxy : (W p).Nonsingular x y)
    (hc : ∀ σ:G, (σ.toAlgHom u=u ∧ c σ=0) ∨ (σ.toAlgHom u= -u ∧ c σ=Point.some 0 0 hT))
    (hp : ∀ σ:G, σ.toAlgHom u=u → σ.toAlgHom x=x ∧ σ.toAlgHom y=y)
    (hn : ∀ σ:G, σ.toAlgHom u= -u → σ.toAlgHom x*x=4*(p:Ω)^2 ∧
       σ.toAlgHom y*x^2= -(4*(p:Ω)^2*y)) :
    ∃ Q : (W p).Point, ∀ σ:G, c σ = Point.map (W' := D p) σ.toAlgHom Q-Q := by
  refine ⟨Point.some x y hxy, fun σ => ?_⟩
  rcases hc σ with ⟨hs,hz⟩ | ⟨hs,hc'⟩
  · obtain ⟨h1,h2⟩ := hp σ hs
    rw [hz,eq_sub_iff_add_eq,zero_add,Point.map_some,Point.some.injEq]
    exact ⟨h1.symm,h2.symm⟩
  · obtain ⟨h1,h2⟩ := hn σ hs
    rw [hc',eq_sub_iff_add_eq,add_comm,Point.map_some]
    exact (translated hx h1 h2).symm


/-- An abscissa s*r² on the isogenous curve supplies the quadratic point
whose Galois coboundary is the prescribed line character. -/
private theorem from_dual_point {s : ℚ} (r b : ℚ) (hb : b^2*s=(s*r^2)^2-18496)
    {u : Ω} (hu : u^2=(s:Ω))
    {c : G → (W 34).Point} {hT : (W 34).Nonsingular 0 0}
    (hc : ∀ σ:G, (σ.toAlgHom u=u ∧ c σ=0) ∨ (σ.toAlgHom u= -u ∧ c σ=Point.some 0 0 hT)) :
    ∃ Q : (W 34).Point, ∀ σ:G, c σ=Point.map (W' := D 34) σ.toAlgHom Q-Q := by
  have hv : (b:Ω)^2*(s:Ω)=((s:Ω)*(r:Ω)^2)^2-18496 := by exact_mod_cast hb
  let x := ((s:Ω)*(r:Ω)^2+(b:Ω)*u)/2
  let y := (r:Ω)*u*x
  have hxq : x^2+4624=(s:Ω)*(r:Ω)^2*x := by
    dsimp [x]
    linear_combination (b:Ω)^2/4*hu+hv/4
  have hx : x≠0 := by intro h; rw [h] at hxq; norm_num at hxq
  have he : y^2=x^3+4*((34:ℚ):Ω)^2*x := by
    dsimp [y]
    push_cast
    linear_combination (r:Ω)^2*x^2*hu-x*hxq
  apply realizes hx (ns' (by norm_num : (34:ℚ)≠0) he) hc
  · intro σ h
    simp only [x,y,map_mul,map_add,map_div₀,map_pow,map_ratCast,map_ofNat,h,and_self]
  · intro σ h
    have hx' : σ.toAlgHom x*x=4*((34:ℚ):Ω)^2 := by
      simp only [x,map_div₀,map_add,map_mul,map_pow,map_ratCast,map_ofNat,h]
      push_cast
      linear_combination -(b:Ω)^2/4*hu-hv/4
    refine ⟨hx',?_⟩
    simp only [y,map_mul,map_ratCast,h]
    linear_combination -(r:Ω)*u*x*hx'

private theorem all_characters {s : ℚ} {u : Ω}
    (hs : s=1 ∨ s= -1 ∨ s=2 ∨ s= -2 ∨ s=17 ∨ s= -17 ∨ s=34 ∨ s= -34)
    (hu : u^2=(s:Ω)) {c : G → (W 34).Point} {hT : (W 34).Nonsingular 0 0}
    (hc : ∀ σ:G, (σ.toAlgHom u=u ∧ c σ=0) ∨ (σ.toAlgHom u= -u ∧ c σ=Point.some 0 0 hT)) :
    ∃ Q : (W 34).Point, ∀ σ:G, c σ=Point.map (W' := D 34) σ.toAlgHom Q-Q := by
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact realize_normalized (by norm_num) (by simp) hu hc
  · exact realize_normalized (by norm_num) (by simp) hu hc
  · exact from_dual_point 34 1632 (by norm_num) hu hc
  · exact from_dual_point 2 (-96) (by norm_num) hu hc
  · exact from_dual_point 3 (-17) (by norm_num) hu hc
  · exact from_dual_point (8/3) (136/9) (by norm_num) hu hc
  · exact realize_normalized (by norm_num) (by simp) hu hc
  · exact realize_normalized (by norm_num) (by simp) hu hc

private theorem normalize_local (q : ℕ) (d : ℚ) (V : Type*) [Field V] [Algebra ℚ V]
    (h : dualQuarticPoint (4*(q:ℚ)^2) d V) :
    Soluble (algebraMap ℚ V d) (algebraMap ℚ V (-((q:ℚ)^2))) := by
  let : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
  obtain ⟨u,v,w,huv,he⟩ := h
  refine ⟨u,2*v,w,huv.imp_right (mul_ne_zero two_ne_zero),?_⟩
  simp only [map_neg,map_mul,map_ofNat,map_pow] at he ⊢
  linear_combination he

private theorem normalize_radical {d s r : ℚ} (hr : r ≠ 0)
    (hds : d=s*r^2) (hs : s=1 ∨ s= -1 ∨ s=2 ∨ s= -2 ∨ s=17 ∨ s= -17 ∨ s=34 ∨ s= -34)
    {t : Ω} (ht : t^2 = algebraMap ℚ Ω d) {c : G → (W 34).Point} {hT : (W 34).Nonsingular 0 0}
    (hc : ∀ σ:G, (σ.toAlgHom t=t ∧ c σ=0) ∨ (σ.toAlgHom t= -t ∧ c σ=Affine.Point.some 0 0 hT)) :
    ∃ Q : (W 34).Point, ∀ σ:G, c σ = Affine.Point.map (W' := D 34) σ.toAlgHom Q-Q := by
  have hr' : (r:Ω) ≠ 0 := Rat.cast_ne_zero.mpr hr
  have hrat (a:ℚ) : algebraMap ℚ Ω a = (a:Ω) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Ω) a
  have hu : (t/(r:Ω))^2=(s:Ω) := by
    rw [div_pow,ht,hds,map_mul,map_pow,hrat,hrat]
    field_simp
  apply all_characters hs hu
  intro σ
  rcases hc σ with ⟨hs',hc'⟩|⟨hs',hc'⟩
  · exact Or.inl ⟨by rw [map_div₀,hs',map_ratCast],hc'⟩
  · exact Or.inr ⟨by rw [map_div₀,hs',map_ratCast,neg_div],hc'⟩


private abbrev E := D 34
private instance : E.IsElliptic := by
  constructor
  norm_num [E,D,C,isUnit_iff_ne_zero,Δ,b₂,b₄,b₆,b₈]

private theorem line (c : locallyTrivialCocycles E) {hT : (W 34).Nonsingular 0 0}
    (hT2 : 2 • Point.some 0 0 hT=0) (hc : ∀ σ:G, c.val σ=0 ∨ c.val σ=Point.some 0 0 hT) :
    ∃ Q : (W 34).Point, ∀ σ:G, c.val σ=Point.map (W' := E) σ.toAlgHom Q-Q := by
  have S : Short E := ⟨rfl,rfl,rfl,rfl⟩
  have hb : E.a₄≠0 := by norm_num [E,D,C]
  obtain ⟨d,t,ht,hd,htc⟩ := radical_of_line E c hT2 hc
  have hd0 : d≠0 := fun h => by rw [h,map_zero] at hd; exact pow_ne_zero 2 ht hd
  have hf (v : HeightOneSpectrum (𝓞 ℚ)) : originalQuarticPoint Congruent34.E.a₄ d (v.adicCompletion ℚ) := by
    exact normalize_local 34 d _ (dual_of_local_trivial E E.a₄ d S.a₁ S.a₂ S.a₃ rfl S.a₆ hb ht hd c (c.property.2.2.2 v) htc)
  obtain ⟨a,r,ha,hr,he⟩ := Congruent34.original_classes_34 hd0 hf
  rcases he with he|he
  · refine normalize_radical hr he ?_ hd htc
    rcases ha with rfl|rfl|rfl|rfl <;> norm_num
  · refine normalize_radical (s:= -(a:ℚ)) hr (by simpa using he) ?_ hd htc
    rcases ha with rfl|rfl|rfl|rfl <;> norm_num

private theorem principal (c : locallyTrivialCocycles E) (h2 : ∀ σ, 2 • c.val σ=0) :
    ∃ Q : (W 34).Point, ∀ σ:G, c.val σ=Point.map (W' := E) σ.toAlgHom Q-Q := by
  have S : Short E := ⟨rfl,rfl,rfl,rfl⟩
  have hb : E.a₄≠0 := by norm_num [E,D,C]
  have hT : (W 34).Nonsingular 0 0 := ns' (by norm_num) (by simp)
  have hT2 : (2:ℕ) • Point.some 0 0 hT = 0 := by
    rw [two_nsmul,Point.add_self_of_Y_eq (by simp [Affine.negY,W,D,C,WeierstrassCurve.baseChange])]
  obtain ⟨d,t,ht,hd,hc⟩ := complementary_radical E S hb c h2
  have hd0 : d≠0 := fun h => by rw [h,map_zero] at hd; exact pow_ne_zero 2 ht hd
  have hf (v : HeightOneSpectrum (𝓞 ℚ)) := original_of_local_trivial E S hb ht hd c h2 (c.property.2.2.2 v) hc
  have hi (v : InfinitePlace ℚ) := original_of_local_trivial E S hb ht hd c h2 (c.property.2.2.1 v) hc
  obtain ⟨a,r,ha,hr,he⟩ := Congruent34.dual_classes_34 hd0
    (fun l _ => by
      have hh := finite_places (b:=E.a₄) (d:=d) hf l
      norm_num [E,D,C] at hh
      exact hh)
    (by
      have hh := real_place (b:=E.a₄) (d:=d) hi
      norm_num [E,D,C] at hh
      exact hh)
  have rep : ∃ (P:E.Point) (z:ℚ), xClass E P=d*z^2 := by
    rcases ha with rfl|rfl <;> subst d
    · refine ⟨0,1/r,?_⟩
      simp [xClass]; field_simp
    · have hpt : E.Nonsingular 17 289 := by
        apply Affine.equation_iff_nonsingular.mp
        rw [Affine.equation_iff]
        norm_num [E,D,C]
      refine ⟨Point.some _ _ hpt,1/r,?_⟩
      norm_num [xClass]; field_simp
  obtain ⟨P,r',hr'⟩ := rep
  obtain ⟨Q,hQ⟩ := correct_to_line E S hb (hT:=hT) hd c h2 hc P hr'
  change (W 34).Point at Q
  obtain ⟨U,hU⟩ := line (shiftCocycle c Q) hT2 hQ
  refine ⟨Q+U,fun σ => ?_⟩
  let a : (W 34).Point := c.val σ
  let f : (W 34).Point →+ (W 34).Point := Point.map (W' := E) σ.toAlgHom
  have h : a - (f Q - Q) = f U - U := hU σ
  change a = f (Q+U)-(Q+U)
  rw [map_add]
  calc
    a = (a - (f Q-Q)) + (f Q-Q) := by abel
    _ = _ := by rw [h]; abel

theorem dyadic_zero (n : ℕ) (x : (D 34).tateShafarevich) (hx : (2^n:ℕ) • x=0) : x=0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',mul_nsmul] at hx
    exact sha_two_of_principal E principal x (ih (2 • x) hx)

#print axioms dyadic_zero
end
end PositiveDual34
