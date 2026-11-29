import research.KotzigSmallTreeStart

/-! # Small forests with a replete designated set, cyclic MPS Lemma 6.6
A joint finite law realizes both independent parent fields and independent
leftover fields. With high probability a rainbow embedding in their
difference has linearly many edges of every colour from its designated
vertices to the unused vertex pool. -/
namespace KotzigSmallTreeLaw
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigThinning KotzigCyclicPrescribed
  KotzigExactRequest KotzigSmallCore KotzigConditionalRepletion KotzigReservoirEnlargement

abbrev Space (n : ℕ) := ((Field n × Field n) × Field n) × Field n
def minus {n : ℕ} (w z : Field n) (i) := w i && !(z i)

structure Success {n : ℕ} (hn : 0 < n) {I : Type*} [Fintype I] [DecidableEq I]
    (T : SimpleGraph I) (label : I → Bool) (U W : Field n) (s : ℝ) : Prop where
  exists_copy : ∃ X, Copy hn T label (minus U W) X ∧ Replete hn X (verts W) s

/-- Fixed-density form on the independent initial vertex and colour pools
used by Theorem 2.5. The law is constructed for the given forest. Both
inclusion rates are exact, and containment holds even on failure outcomes. -/
theorem lemma_6_6 (q ν ε : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ν0 : 0 < ν) (νq : ν ≤ q^2/65536) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (T : SimpleGraph I), T.IsAcyclic → ∀ label : I → Bool,
      (Fintype.card I:ℝ) ≤ (q^2/65536)*n →
      ν*n/2 ≤ ((designated label).card:ℝ) → ((designated label).card:ℝ) ≤ ν*n →
      ∃ (ρ : Space n → ℝ) (U W : Space n → Field n), (∀ w, 0 ≤ ρ w) ∧ (∑ w, ρ w) = 1 ∧
        HasLaw ρ U (rates q q) ∧ HasLaw ρ W (rates (q/2) (q/2)) ∧
        (∀ w, bitSet (W w) ⊆ bitSet (U w)) ∧
        prob ρ (fun w => ¬Success hn T label (U w) (W w) ((q*ν/8)*n)) < ε := by
  let p := q/512
  let b := 16*ν/(p*q)
  let k := (q/2)/(1-q/2)
  let l := (q/2)/(1-p)
  let h := (q/2-p)/(1-(p+q/2))
  have p0 : 0 < p := by dsimp [p]; positivity
  have p1 : p < 1 := by dsimp [p]; linarith
  have b0 : 0 < b := by dsimp [b]; positivity
  have b8 : b ≤ 1/8 := by apply (div_le_iff₀ (mul_pos p0 q0)).mpr; dsimp [p]; nlinarith
  have b1 : b < 1 := by linarith
  have bp : b*(p*q) = 16*ν := by dsimp [b]; field_simp
  have kden : 0 < 1-q/2 := by linarith
  have lden : 0 < 1-p := by linarith
  have hden : 0 < 1-(p+q/2) := by dsimp [p]; linarith
  have k0 : 0 ≤ k := div_nonneg (by positivity) kden.le
  have k1 : k ≤ 1 := (div_le_one kden).mpr (by linarith)
  have l0 : 0 < l := div_pos (by positivity) lden
  have l1 : l ≤ 1 := (div_le_one lden).mpr (by dsimp [p]; linarith)
  have h0 : 0 ≤ h := div_nonneg (by dsimp [p]; linarith) hden.le
  have h1 : h ≤ 1 := (div_le_one hden).mpr (by linarith)
  have kk : (1-q/2)*k = q/2 := by rw [mul_comm]; exact (eq_div_iff kden.ne').mp rfl
  have ll : (1-p)*l = q/2 := by dsimp [l]; field_simp [lden.ne']
  have hh : (1-(p+q/2))*h = q/2-p := by rw [mul_comm]; exact (eq_div_iff hden.ne').mp rfl
  have lq : q/2 ≤ l := by nlinarith [mul_nonneg p0.le l0.le]
  have room : 6*b*p^2 ≤ ν/4 := by
    have eq : 512*(b*p^2)=16*ν := by rw [← bp]; dsimp [p]; ring
    linarith
  filter_upwards [KotzigSmallTreeStart.start q p b ν k l ε q0 q1 p0 p1.le b0 b1 ν0 k0 k1 l0 l1 ε0 room] with n start
  intro hn I _ _ T forest label small lo hi
  classical
  let A := Field n
  let r₀ : Fin n ⊕ Host n → ℝ := rates (q/2) p
  let r₁ : Fin n ⊕ Host n → ℝ := rates (1/2) b
  let r₂ : Fin n ⊕ Host n → ℝ := rates k l
  let r₃ : Fin n ⊕ Host n → ℝ := rates 0 h
  let ρ₀ := weight r₀
  let ρ₁ := extend ρ₀ r₁
  let ρ₂ := extend ρ₁ r₂
  let ρ₃ := extend ρ₂ r₃
  let W (w : (A × A) × A) := masked true (KotzigReservoirEnlargement.flip w.1.1) w.2
  let U₂ (w : (A × A) × A) := addField w.1.1 w.2
  let U (w : Space n) := addField (U₂ w.1) w.2
  have nn₀ (w) : 0 ≤ ρ₀ w := weight_nonneg r₀ (fun i => by cases i <;> first | exact p0.le | dsimp [r₀,rates]; positivity)
    (fun i => by cases i <;> first | exact p1.le | dsimp [r₀,rates]; linarith) w
  have nn₁ (w : A × A) : 0 ≤ ρ₁ w := mul_nonneg (nn₀ _) (weight_nonneg r₁
    (fun i => by cases i <;> first | exact b0.le | norm_num [r₁,rates])
    (fun i => by cases i <;> first | exact b1.le | norm_num [r₁,rates]) _)
  have nn₂ (w : (A × A) × A) : 0 ≤ ρ₂ w := mul_nonneg (nn₁ _) (weight_nonneg r₂
    (fun i => by cases i <;> first | exact k0 | exact l0.le) (fun i => by cases i <;> first | exact k1 | exact l1) _)
  have nn₃ (w : Space n) : 0 ≤ ρ₃ w := mul_nonneg (nn₂ _) (weight_nonneg r₃
    (fun i => by cases i <;> first | exact h0 | exact le_rfl) (fun i => by cases i <;> first | exact h1 | exact zero_le_one) _)
  have law₀ : HasLaw ρ₀ id r₀ := fun _ => rfl
  have law₁ := lift_law ρ₀ r₁ id r₀ law₀
  have eqW : (fun i => (1-r₀ i)*r₂ i) = rates (q/2) (q/2) := by
    funext i; cases i <;> first | exact kk | exact ll
  have eqU : (fun i => r₀ i+(1-r₀ i)*r₂ i) = rates q (p+q/2) := by
    funext i; cases i <;> dsimp [rates,r₀,r₂] <;> first | linarith only [kk] | rw [ll]
  obtain ⟨wl,ul⟩ := supplement ρ₁ _ r₀ r₂ law₁
  rw [eqW] at wl
  rw [eqU] at ul
  change HasLaw ρ₂ W _ at wl
  change HasLaw ρ₂ U₂ _ at ul
  have lawU := (supplement ρ₂ U₂ (rates q (p+q/2)) r₃ ul).2
  have eqU' : (fun i => rates q (p+q/2) i+(1-rates q (p+q/2) i)*r₃ i) = rates q q := by
    funext i; cases i with
    | inl _ => simp [rates,r₃]
    | inr _ => change (p+q/2)+(1-(p+q/2))*h = q; linarith
  rw [eqU'] at lawU
  change HasLaw ρ₃ U _ at lawU
  refine ⟨ρ₃,U,fun w => W w.1,nn₃,norm _ _ _ lawU,lawU,lift_law ρ₂ r₃ W _ wl,?_,?_⟩
  · intro w i wi
    have hm := (Bool.and_eq_true_iff.mp (mem_filter.mp wi).2).2
    apply mem_filter.mpr
    simp [U,U₂,addField,show w.1.2 i = true by simpa using hm]
  · have ordinary : 3*((univ.filter (fun i => label i=false)).card:ℝ) ≤ (q/4)*(p*(1-b))*n := by
      have cnt : ((univ.filter (fun i => label i=false)).card:ℝ) ≤ Fintype.card I := by
        exact_mod_cast (card_le_univ _)
      have rate : 3*(q^2/65536) ≤ (q/4)*(p*(1-b)) := by
        dsimp [p]; nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr b8)]
      linarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (α:=ℝ) n)]
    have special : 3*((designated label).card:ℝ) ≤ (q/4)*(p*b)*n := by
      have rr : (q/4)*(p*b) = 4*ν := by linarith only [show (q/4)*(p*b) = (b*(p*q))/4 by ring,bp]
      rw [rr]; linarith [mul_nonneg ν0.le (Nat.cast_nonneg (α:=ℝ) n)]
    let Fail (w : (A × A) × A) := ¬∃ X, Copy hn T label w.1.1 X ∧ Replete hn X (verts (W w)) ((l*ν/4)*n)
    have bound : prob ρ₂ Fail < ε := start hn T forest label ordinary special lo ρ₀ nn₀ id law₀
    have top : prob ρ₃ (fun w => Fail w.1) < ε := (marginal ρ₂ r₃ Fail).trans_lt bound
    apply lt_of_le_of_lt (prob_mono ρ₃ nn₃ ?_) top
    intro w failure yes
    apply failure
    obtain ⟨X,⟨f,im,ys,rainbow,cs⟩,rep⟩ := yes
    have sub (i : Fin n ⊕ Host n) (active : w.1.1.1 i = true) : minus (U w) (W w.1) i = true := by
      simp [minus,U,U₂,W,addField,masked,KotzigReservoirEnlargement.flip,active]
    refine ⟨X,⟨f,im,fun i => mem_filter.mpr ⟨mem_univ _,sub _ (mem_filter.mp (ys i)).2⟩,rainbow,
      fun i j e => mem_filter.mpr ⟨mem_univ _,sub _ (mem_filter.mp (cs i j e)).2⟩⟩,?_⟩
    intro d
    apply le_trans _ (rep d)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr lq) ν0.le) (Nat.cast_nonneg (α:=ℝ) n)]

end KotzigSmallTreeLaw
