import research.KotzigMatchingLayers
import research.KotzigUniformPerfectFinite
import research.KotzigMatchingScale

/-! # A finite simultaneous matching-layer bound
The layer count and reserve density can vary with n. -/
namespace KotzigMatchingLayersFinite
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigPerfectMatching KotzigCategoricalReservoir KotzigThinning
  KotzigMatchingLayers KotzigNibblePolynomialMargin

theorem simultaneous (l : ℕ) (l0 : 0 < l) (q η : ℝ) (q0 : 0 < q) (q1 : q ≤ 1)
    (η0 : 0 < η) (η1 : η ≤ 1/8)
    (ηγ : η ≤ tolerance (((q/l)^2/16)^2/5) (((q/l)^2/16)/20)/20)
    (ηδ : η ≤ ((q/l)^2/16)/10)
    {n : ℕ} (hn : 0 < n) (room : 10 ≤ η*n) (cubic : 18 ≤ η^3*n)
    (large : 72*(6:ℝ)^4 ≤ (tolerance (((q/l)^2/16)^2/5) (((q/l)^2/16)/20))^3*(5*n+2))
    (p : ℝ) (s : Fin l → ℝ) (p1 : p ≤ 1) (s0 : ∀ i, 0 ≤ s i) (budget : ∑ i, s i ≤ p)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n)
    (vl : HasLaw ρ V (fun _ => p/2)) (dl : HasLaw ρ D (fun _ => p)) (wl : HasLaw ρ W (rates q q))
    (dv : ∀ w, Disjoint (bitSet (V w)) (verts (W w)))
    (dc : ∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) :
    prob ρ (fun w => ¬Ready hn (bitSet (V w) ∪ verts (W w)) (bitSet (D w) ∪ rainbowPool (W w))
      (fun i => ⌊s i*n⌋₊)) ≤ (l:ℝ)*
        ((2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))+
          (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8))) := by
  classical
  let γ := q/l
  let err := (2*n+1:ℕ)*(4*Real.exp ((η^3/54)/96-(η^3/54)^2*(2*n+1:ℕ)/576))+
    (2*(n:ℝ)+1)*(2*Real.exp (-(γ*γ*n)/8))
  have lp : (0:ℝ) < l := by exact_mod_cast l0
  have lo : (1:ℝ) ≤ l := by exact_mod_cast l0
  have γ0 : 0 < γ := div_pos q0 lp
  have γ1 : γ ≤ 1 := (div_le_one lp).mpr (q1.trans lo)
  obtain ⟨a,A,an,al,ap,asub,adis⟩ := split ρ nn V (fun _ => p/2) (fun j _ => s j/2)
    (fun _ => by linarith) (fun j _ => div_nonneg (s0 j) (by norm_num)) (fun _ => by simp_rw [div_eq_mul_inv,← sum_mul]; exact mul_le_mul_of_nonneg_right budget (by norm_num)) vl
  obtain ⟨b,B,bn,bl,bp,bsub,bdis⟩ := split a an (fun w => D w.1) (fun _ => p) (fun j _ => s j)
    (fun _ => p1) (fun j _ => s0 j) (fun _ => budget) (fun E => (al _).trans (dl E))
  obtain ⟨c,C,cn,cl,cp,csub,cdis⟩ := split b bn (fun w => W w.1.1) (rates q q)
    (fun _ : Fin l => rates γ γ) (fun i => by cases i <;> exact q1)
    (fun _ i => by cases i <;> exact γ0.le) (fun i => by cases i <;> simp [rates,γ,mul_div_cancel₀,lp.ne'])
    (fun E => (bl _).trans ((al _).trans (wl E)))
  let T j w := bitSet (A j w.1.1) ∪ verts (C j w)
  let G j w := bitSet (B j w.1) ∪ rainbowPool (C j w)
  let E j w := ¬Perfect hn (T j w) (G j w) ⌊s j*n⌋₊
  have sv (j) (w) : verts (C j w) ⊆ verts (W w.1.1.1) := by
    intro x h; exact (in_v _ _).mp (csub j w ((in_v _ _).mpr h))
  have sc (j) (w) : rainbowPool (C j w) ⊆ rainbowPool (W w.1.1.1) := by
    intro x h; exact (in_c _ _).mp (csub j w ((in_c _ _).mpr h))
  have per (j) : prob c (E j) ≤ err :=
    KotzigUniformPerfectFinite.perfect γ η γ0 γ1 η0 η1 ηγ ηδ hn room cubic large (s j) (s0 j) ((single_le_sum (fun i _ => s0 i) (mem_univ j)).trans (budget.trans p1)) c cn
      (fun w => A j w.1.1) (fun w => B j w.1) (C j)
      (fun e => (cl _).trans ((bl _).trans (ap j e))) (fun e => (cl _).trans (bp j e)) (cp j)
      (fun w => (dv _).mono (asub j w.1.1) (sv j w)) (fun w => (dc _).mono (bsub j w.1) (sc j w))
  have bound := any_bound c cn E
  have total : (∑ j, prob c (E j)) ≤ (l:ℝ)*err := by
    simpa using sum_le_sum (s:=univ) (fun j _ => per j)
  apply le_trans _ total
  apply le_trans _ bound
  rw [← al,← bl,← cl]
  apply prob_mono c cn
  intro w fail
  by_contra! all
  apply fail
  refine ⟨fun j => T j w,fun j => G j w,fun j => union_subset_union (asub j w.1.1) (sv j w),
    fun j => union_subset_union (bsub j w.1) (sc j w),?_,?_,fun j => not_not.mp (all j)⟩
  · apply collect _ _ (dv _) _ _ (fun j => asub j w.1.1) (fun j => sv j w) (adis w.1.1)
    intro i j ne; apply disjoint_left.mpr; intro x h k
    exact disjoint_left.mp (cdis w ne) ((in_v _ _).mpr h) ((in_v _ _).mpr k)
  · apply collect _ _ (dc _) _ _ (fun j => bsub j w.1) (fun j => sc j w) (bdis w.1)
    intro i j ne; apply disjoint_left.mpr; intro x h k
    exact disjoint_left.mp (cdis w ne) ((in_c _ _).mpr h) ((in_c _ _).mpr k)

/-- An explicit polynomial scale leaves one host-size condition. -/
theorem polynomial (l : ℕ) (l0 : 0 < l) (q : ℝ) (q0 : 0 < q) (q1 : q ≤ 1)
    {n : ℕ} (hn : 0 < n) (cubic : 18 ≤ (KotzigMatchingScale.scale (q/l))^3*n)
    (p : ℝ) (s : Fin l → ℝ) (p1 : p ≤ 1) (s0 : ∀ i, 0 ≤ s i) (budget : ∑ i, s i ≤ p)
    {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n)
    (vl : HasLaw ρ V (fun _ => p/2)) (dl : HasLaw ρ D (fun _ => p)) (wl : HasLaw ρ W (rates q q))
    (dv : ∀ w, Disjoint (bitSet (V w)) (verts (W w)))
    (dc : ∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) :
    prob ρ (fun w => ¬Ready hn (bitSet (V w) ∪ verts (W w)) (bitSet (D w) ∪ rainbowPool (W w))
      (fun i => ⌊s i*n⌋₊)) ≤ (l:ℝ)*
        ((2*n+1:ℕ)*(4*Real.exp (((KotzigMatchingScale.scale (q/l))^3/54)/96-((KotzigMatchingScale.scale (q/l))^3/54)^2*(2*n+1:ℕ)/576))+
          (2*(n:ℝ)+1)*(2*Real.exp (-((q/l)*(q/l)*n)/8))) := by
  have lp : (0:ℝ) < l := by exact_mod_cast l0
  have lo : (1:ℝ) ≤ l := by exact_mod_cast l0
  have γ0 : 0 < q/(l:ℝ) := div_pos q0 lp
  have γ1 : q/(l:ℝ) ≤ 1 := (div_le_one lp).mpr (q1.trans lo)
  obtain ⟨η0,η1,ηδ⟩ := KotzigMatchingScale.bounds (q/l) γ0 γ1
  obtain ⟨room,large⟩ := KotzigMatchingScale.gates (q/l) γ0 γ1 n cubic
  exact simultaneous l l0 q (KotzigMatchingScale.scale (q/l)) q0 q1 η0 η1
    (le_refl _) ηδ hn room cubic large p s p1 s0 budget ρ nn V D W vl dl wl dv dc

end KotzigMatchingLayersFinite
