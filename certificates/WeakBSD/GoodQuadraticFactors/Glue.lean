import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.Tactic

/-! Clear finitely many exceptional factors in a formal Euler product. The
places upstairs can have arbitrary finite fibers. All convergence is
coefficientwise in the arithmetic-function ring. -/
namespace EulerGlue
open Filter ArithmeticFunction
open scoped BigOperators
variable {I J : Type*} {R : Type*} [CommSemiring R]

private theorem mul_limit [Preorder I]
    {u v : I → ArithmeticFunction R} {g h : ArithmeticFunction R}
    (hu : ∀ n, ∀ᶠ i in (atTop : Filter I), u i n = g n)
    (hv : ∀ n, ∀ᶠ i in (atTop : Filter I), v i n = h n) :
    ∀ n, ∀ᶠ i in (atTop : Filter I), (u i * v i) n = (g*h) n := by
  intro n
  have hboth : ∀ᶠ i in (atTop : Filter I), ∀ p ∈ n.divisorsAntidiagonal,
      u i p.1 = g p.1 ∧ v i p.2 = h p.2 :=
    (eventually_all_finset _).2 (fun p _ => (hu p.1).and (hv p.2))
  filter_upwards [hboth] with i hi
  rw [mul_apply,mul_apply]
  exact Finset.sum_congr rfl (fun p hp => congrArg₂ (· * ·) (hi p hp).1 (hi p hp).2)

variable (B : I → Type*) [∀ i, Fintype (B i)]

def above (s : Finset I) : Finset (Σ i, B i) := s.sigma fun _ => Finset.univ

theorem above_tends : Tendsto (above B) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (t.image Sigma.fst)] with s hs
  intro y hy
  exact Finset.mem_sigma.mpr ⟨hs (Finset.mem_image_of_mem _ hy),Finset.mem_univ _⟩

private theorem clear_finite [DecidableEq I]
    (f g : I → ArithmeticFunction R) (u : (Σ i, B i) → ArithmeticFunction R)
    (bad s : Finset I) (hs : bad ⊆ s)
    (good : ∀ i ∉ bad, (∏ j : B i, u ⟨i,j⟩) = f i*g i) :
    (∏ w ∈ above B s, u w) * (∏ i ∈ bad, f i * g i) =
      ((∏ i ∈ s, f i)*(∏ i ∈ s,g i)) * (∏ w ∈ above B bad, u w) := by
  classical
  let v (i : I) := ∏ j : B i, u ⟨i,j⟩
  have decomp (a : I → ArithmeticFunction R) :
      (∏ i ∈ s, a i) = (∏ i ∈ s \ bad, a i) * (∏ i ∈ bad, a i) :=
    (Finset.prod_sdiff hs).symm
  have hg : (∏ i ∈ s \ bad, v i) = ∏ i ∈ s \ bad, f i * g i :=
    Finset.prod_congr rfl (fun i hi => good i (Finset.mem_sdiff.mp hi).2)
  simp only [above,Finset.prod_sigma]
  change (∏ i ∈ s, v i) * _ = _ * ∏ i ∈ bad, v i
  rw [← Finset.prod_mul_distrib, decomp v,decomp (fun i => f i*g i),hg]
  ac_rfl

/-- Equality of grouped factors off a finite set gives an exact identity
with the two finite exceptional products on opposite sides. -/
theorem clear (f g : I → ArithmeticFunction R) (u : (Σ i, B i) → ArithmeticFunction R)
    {upperLimit : ArithmeticFunction R} (bad : Finset I)
    (good : ∀ i ∉ bad, (∏ j : B i, u ⟨i,j⟩) = f i*g i)
    (hf : ∀ n, ∀ᶠ s : Finset I in atTop, (∏ i ∈ s,f i) n = eulerProduct f n)
    (hg : ∀ n, ∀ᶠ s : Finset I in atTop, (∏ i ∈ s,g i) n = eulerProduct g n)
    (hu : ∀ n, ∀ᶠ t : Finset (Σ i,B i) in atTop, (∏ w ∈ t,u w) n = upperLimit n) :
    upperLimit * (∏ i ∈ bad, f i * g i) =
      (eulerProduct f * eulerProduct g) * (∏ w ∈ above B bad, u w) := by
  classical
  have hup (n : ℕ) : ∀ᶠ s : Finset I in atTop, (∏ w ∈ above B s,u w) n = upperLimit n :=
    (above_tends B).eventually (hu n)
  have constLim (a : ArithmeticFunction R) (n : ℕ) :
      ∀ᶠ _s : Finset I in atTop, a n = a n := Eventually.of_forall fun _ => rfl
  ext n
  have lhs := mul_limit hup (constLim (∏ i ∈ bad, f i*g i)) n
  have rhs := mul_limit (mul_limit hf hg) (constLim (∏ w ∈ above B bad,u w)) n
  obtain ⟨s,hs,h₁,h₂⟩ := ((eventually_ge_atTop bad).and (lhs.and rhs)).exists
  exact h₁.symm.trans ((congrArg (fun a : ArithmeticFunction R => a n)
    (clear_finite B f g u bad s hs good)).trans h₂)

/-- Coefficientwise Artin-factor comparison with a finite exceptional set.
Only finite fibers and the usual Northcott norm condition enter the gluing. -/
theorem places (π : J → I) [∀ i, Fintype {j // π j = i}]
    (q : I → ℕ) (Q : J → ℕ) [Northcott q] [Northcott Q]
    (F G : I → PowerSeries R) (U : J → PowerSeries R)
    (hF : ∀ i, (F i).constantCoeff = 1) (hG : ∀ i, (G i).constantCoeff = 1)
    (hU : ∀ j, (U j).constantCoeff = 1) (bad : Finset I)
    (good : ∀ i ∉ bad, (∏ j : {j // π j = i}, ofPowerSeries (Q j) (U j)) =
      ofPowerSeries (q i) (F i) * ofPowerSeries (q i) (G i)) :
    let f := fun i => ofPowerSeries (q i) (F i)
    let g := fun i => ofPowerSeries (q i) (G i)
    let u := fun j => ofPowerSeries (Q j) (U j)
    eulerProduct u * (∏ i ∈ bad, f i*g i) =
      (eulerProduct f * eulerProduct g) * (∏ i ∈ bad, ∏ j : {j // π j = i},u j) := by
  classical
  dsimp only
  let β := fun i => {j // π j = i}
  let e := Equiv.sigmaFiberEquiv π
  let u := fun j => ofPowerSeries (Q j) (U j)
  have hm : Tendsto (fun s : Finset (Σ i,β i) => s.map e.toEmbedding) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [eventually_ge_atTop (t.map e.symm.toEmbedding)] with s hs
    intro j hj
    exact Finset.mem_map.mpr ⟨e.symm j,hs (Finset.mem_map.mpr ⟨j,hj,rfl⟩),e.apply_symm_apply j⟩
  have hu (n : ℕ) : ∀ᶠ s : Finset (Σ i, β i) in atTop, (∏ w ∈ s, u (e w)) n = eulerProduct u n := by
    filter_upwards [hm.eventually (tendsTo_eulerProduct_ofPowerSeries Q U hU n)] with s hs
    simpa only [Finset.prod_map,Function.Embedding.coeFn_mk,Equiv.coe_toEmbedding] using hs
  have result := clear β (fun i => ofPowerSeries (q i) (F i)) (fun i => ofPowerSeries (q i) (G i))
    (fun w => u (e w)) bad good (tendsTo_eulerProduct_ofPowerSeries q F hF)
    (tendsTo_eulerProduct_ofPowerSeries q G hG) hu
  simpa only [above,Finset.prod_sigma,e,u,β,Equiv.sigmaFiberEquiv_apply] using result

#print axioms places
#print axioms clear
end EulerGlue
