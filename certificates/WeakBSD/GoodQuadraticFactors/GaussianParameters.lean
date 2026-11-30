import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import GaussianFamilyOrder
import Mathlib.Algebra.Polynomial.Splits

/-! Changes of Weierstrass coordinates preserve the registered L-function. The two lemmas below are due to @theopavlove (desk #609316) and use the merged R1 reduction by @strickvl. -/
namespace GaussianParameterTransport
open WeierstrassCurve IsDedekindDomain NumberField
open scoped nonZeroDivisors

lemma localPolynomial_smul {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  classical
  let D := ((C • W).exists_isMinimal R).choose * C * (W.exists_isMinimal R).choose⁻¹
  have hD : (C • W).minimal R = D • W.minimal R := by
    simp [D, minimal, mul_smul]
  have : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  unfold localPolynomial
  exact (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.localPolynomial_eq_of_isMinimal_eq
    (R := R) (W.minimal R) ((C • W).minimal R) D hD).symm

theorem LFunction_smul {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold LFunction
  congr 1
  funext v
  rw [WeierstrassCurve.baseChange, ← map_variableChange]
  unfold localEulerFactor localPowerSeries
  exact congrArg (fun p : Polynomial ℤ ↦ ArithmeticFunction.ofPowerSeries _
    (PowerSeries.invOfUnit (p : PowerSeries ℤ) 1))
    (localPolynomial_smul (W.map (algebraMap K (v.adicCompletion K)))
      (C.map (algebraMap K (v.adicCompletion K))))


open BSDTwistPointTrace
abbrev K := GaussianFamily.K
def Continues {k : Type*} [Field k] [NumberField k] (E : WeierstrassCurve k) := ∃ L, HasseWeil.HasMeromorphicContinuation E L

theorem change_iff {k : Type*} [Field k] [NumberField k] (E : WeierstrassCurve k) [E.IsElliptic]
    (u : VariableChange k) : Continues (u • E) ↔ Continues E := by
  have h : (u • E).LSeries = E.LSeries := by funext s; simp only [WeierstrassCurve.LSeries,LFunction_smul]
  simp only [Continues,HasseWeil.HasMeromorphicContinuation,h]

private abbrev model {k : Type*} [CommRing k] (A : k) : WeierstrassCurve k := ⟨0,0,0,A,0⟩

private def dilation {k : Type*} [Field k] (r : k) (hr : r≠0) : VariableChange k :=
  ⟨(Units.mk0 r hr)⁻¹,0,0,0⟩

private theorem scaled_model {k : Type*} [Field k] (A r : k) (hr : r≠0) :
    dilation r hr • model A = model (A * r^4) := by
  ext <;> simp [dilation,model,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,variableChange_a₆]
  ring

theorem square_scale {k : Type*} [Field k] [NumberField k] (q r : k) (hq : q≠0) (hr : r≠0) :
    Continues (curve (q*r^2)) ↔ Continues (curve q) := by
  let _ : (curve q).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [delta_curve]; exact pow_ne_zero _ (mul_ne_zero (by norm_num) hq))⟩
  have eq : dilation r hr • curve q = curve (q*r^2) := by
    change dilation r hr • model (-q^2) = model (-(q*r^2)^2)
    rw [scaled_model]; congr 1; ring
  rw [← eq]; exact change_iff _ _

theorem natural (n : ℕ) (hn : n≠0) : Continues (curve (n:K)) := by
  obtain ⟨a,b,ha,hb,hab,hfree⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  have h : (n:K) = (a:K)*(b:K)^2 := by exact_mod_cast (hab.symm.trans (Nat.mul_comm _ _))
  rw [h]
  apply (square_scale _ _ (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')).mpr
  exact GaussianFamily.squarefree_continuation a hfree

theorem integral (n : ℤ) (hn : n≠0) : Continues (curve (n:K)) := by
  cases n with
  | ofNat n => exact natural n (by intro h; subst n; exact hn rfl)
  | negSucc n =>
    have eq : curve (Int.negSucc n : K) = curve ((n+1:ℕ):K) := by
      change model _ = model _
      congr 1
      push_cast; ring
    exact eq ▸ natural (n+1) (by omega)

theorem rational (q : ℚ) (hq : q≠0) : Continues (curve (q:K)) := by
  have d : (q.den:K)≠0 := by exact_mod_cast q.den_ne_zero
  have eq : (q:K)*(q.den:K)^2 = ((q.num*q.den:ℤ):K) := by
    rw [Rat.cast_def]; push_cast; field_simp
  apply (square_scale (q:K) (q.den:K) (by exact_mod_cast hq) d).mp
  rw [eq]
  exact integral _ (mul_ne_zero (Rat.num_ne_zero.mpr hq) (by exact_mod_cast q.den_ne_zero))

/-- Over the Gaussian rationals, (1+i)^4=-4 transfers the positive sign
to the congruent curve with rational parameter q/2. -/
theorem positive_square (q : ℚ) (hq : q≠0) :
    Continues (⟨0,0,0,(q:K)^2,0⟩ : WeierstrassCurve K) := by
  let r : K := ⟨1,1⟩
  have hr : r≠0 := by intro h; have := congrArg QuadraticAlgebra.re h; norm_num [r] at this
  have fourth : r^4 = -4 := by ext <;> norm_num [r,pow_succ] <;> rfl
  let t := q/2
  have ht : t≠0 := div_ne_zero hq (by norm_num)
  have htk : (t:K)≠0 := by exact_mod_cast ht
  let _ : (curve (t:K)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by rw [delta_curve]; exact pow_ne_zero _ (mul_ne_zero (by norm_num) htk))⟩
  have eq : dilation r hr • curve (t:K) = model ((q:K)^2) := by
    change dilation r hr • model _ = model _
    rw [scaled_model,fourth]
    congr 1; dsimp [t]; push_cast; ring
  change Continues (model ((q:K)^2))
  rw [← eq]
  exact (change_iff _ _).mpr (rational t ht)

/-- The entire rational j=1728 short-model family for which the 2-torsion
cubic splits over the Gaussian rationals. -/
theorem split_cubic (A : ℚ) (hA : A ≠ 0)
    (split : (Polynomial.X * (Polynomial.X^2 + Polynomial.C (A:K))).Splits) :
    Continues (⟨0,0,0,(A:K),0⟩ : WeierstrassCurve K) := by
  have h : (Polynomial.X^2 + Polynomial.C (A:K)).Splits := Polynomial.splits_X_sub_C_mul_iff.mp
    (show ((Polynomial.X-Polynomial.C (0:K))*(Polynomial.X^2+Polynomial.C (A:K))).Splits by simpa using split)
  obtain ⟨w,hw⟩ := h.exists_eval_eq_zero (by rw [Polynomial.degree_X_pow_add_C (by decide)]; decide)
  have root : w^2 = -(algebraMap ℚ K A) := by
    apply eq_neg_of_add_eq_zero_left
    simpa using hw
  have re := congrArg QuadraticAlgebra.re root
  have im := congrArg QuadraticAlgebra.im root
  simp [pow_two] at re im
  have pair : w.re*w.im=0 := by linarith
  rcases mul_eq_zero.mp pair with r|i
  · have eq : A = w.im^2 := by rw [r] at re; nlinarith
    have nz : w.im ≠ 0 := by intro h; simp [h] at eq; exact hA eq
    have ek : (A:K) = (w.im:K)^2 := by exact_mod_cast eq
    change Continues (model (A:K)); rw [ek]; exact positive_square _ nz
  · have eq : A = -w.re^2 := by rw [i] at re; nlinarith
    have nz : w.re ≠ 0 := by intro h; simp [h] at eq; exact hA eq
    have ek : (A:K) = -(w.re:K)^2 := by exact_mod_cast eq
    change Continues (model (A:K)); rw [ek]; exact rational _ nz

#print axioms split_cubic
#print axioms rational
#print axioms positive_square
end GaussianParameterTransport
