import Mathlib

/-!
# A colimit for domination of continuous functions at infinity

Source: https://mathoverflow.net/questions/215798 (Dmitry V, CC BY-SA).
Credit: @Cameron-Lyons

The question asks for a description, for example as a colimit, of the order
obtained by identifying mutually dominating functions. Eric Wofsey pointed
out in the comments that positive continuous functions can oscillate between
incomparable growth rates. We therefore use the category of partial orders.

At a nonzero denominator we use the ordinary signed ratio. For the source's
absolute boundedness test at zeros we set a common-zero ratio to zero and a
nonzero-over-zero ratio to infinity. Functions on arbitrary open rays are
represented by globally continuous functions agreeing on a smaller ray.

The diagram consists of the orders for uniform domination on [n,∞). Its arrows
forget the initial interval. The comparison at infinity, failure of totality,
and universal property below specify a concrete answer to the question.
-/

-- uses note #508795
-- uses note #508798
-- Positive incomparable functions, by @saphitv.


namespace OMA.EventualGrowth

open Filter Asymptotics

/-- Integer points where the function should have value 1, with a fixed
extra point to make the distance well-defined for all subsets. -/
def excluded (A : Set ℕ) : Set ℝ :=
  insert (-1) ((fun n : ℕ => (n : ℝ)) '' Aᶜ)

noncomputable def height (A : Set ℕ) (x : ℝ) : ℝ :=
  min 1 (Metric.infDist x (excluded A))

noncomputable def growth (A : Set ℕ) (x : ℝ) : ℝ :=
  1 + max x 0 * height A x

lemma continuous_growth (A : Set ℕ) : Continuous (growth A) :=
  continuous_const.add ((continuous_id.max continuous_const).mul
    (continuous_const.min (Metric.continuous_infDist_pt _)))

lemma growth_pos (A : Set ℕ) (x : ℝ) : 0 < growth A x := by
  have hh : 0 ≤ height A x := le_min zero_le_one Metric.infDist_nonneg
  unfold growth
  linarith [mul_nonneg (le_max_right x 0) hh]

lemma growth_at_nat_mem (A : Set ℕ) (n : ℕ) (hn : n ∈ A) :
    growth A n = 1 + (n : ℝ) := by
  have hh : 1 ≤ Metric.infDist (n : ℝ) (excluded A) := by
    apply (Metric.le_infDist (Set.insert_nonempty _ _)).2
    intro y hy
    rcases hy with rfl | ⟨m, hm, rfl⟩
    · rw [Real.dist_eq]
      exact le_abs.2 (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · have hnm : m ≠ n := fun e => hm (e.symm ▸ hn)
      rw [Real.dist_eq]
      rcases lt_or_gt_of_ne hnm with h | h
      · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact le_abs.2 (Or.inl (by linarith))
      · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact le_abs.2 (Or.inr (by linarith))
  simp [growth, height, min_eq_left hh]

lemma growth_at_nat_not_mem (A : Set ℕ) (n : ℕ) (hn : n ∉ A) :
    growth A n = 1 := by
  have hm : (n : ℝ) ∈ excluded A := Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩
  simp [growth, height, Metric.infDist_zero_of_mem hm]

lemma growth_eventually_mono {A B : Set ℕ} (N : ℕ)
    (h : ∀ n ≥ N, n ∈ A → n ∈ B) :
    ∀ᶠ x : ℝ in atTop, growth A x ≤ growth B x := by
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with x hx
  suffices height A x ≤ height B x from
    add_le_add_right (mul_le_mul_of_nonneg_left this (le_max_right x 0)) _
  apply le_min (min_le_left _ _)
  apply (Metric.le_infDist (Set.insert_nonempty _ _)).2
  intro y hy
  have le_of_excluded (hy' : y ∈ excluded A) : height A x ≤ dist x y :=
    (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hy')
  rcases hy with rfl | ⟨n, hn, rfl⟩
  · exact le_of_excluded (Set.mem_insert _ _)
  · by_cases hN : N ≤ n
    · exact le_of_excluded (Set.mem_insert_of_mem _ ⟨n, fun ha => hn (h n hN ha), rfl⟩)
    · have hn' : (n : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
      rw [Real.dist_eq]
      exact (min_le_left _ _).trans (le_abs.2 (Or.inl (by linarith)))

/-- Domination of these everywhere-positive continuous functions is exactly
almost inclusion of their encoded sets. -/
theorem growth_bigO_iff (A B : Set ℕ) :
    (growth A =O[atTop] growth B) ↔ ∃ N : ℕ, ∀ n ≥ N, n ∈ A → n ∈ B := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨K, hK⟩ := eventually_atTop.1 hc
    obtain ⟨N, hN⟩ := exists_nat_gt (max K c)
    refine ⟨N, fun n hn ha => ?_⟩
    by_contra hb
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hKN := (le_max_left K c).trans (hN.le.trans hn')
    have hcn := (le_max_right K c).trans_lt (hN.trans_le hn')
    specialize hK (n : ℝ) hKN
    rw [Real.norm_of_nonneg (growth_pos _ _).le, Real.norm_of_nonneg (growth_pos _ _).le,
      growth_at_nat_mem _ _ ha, growth_at_nat_not_mem _ _ hb, mul_one] at hK
    linarith
  · rintro ⟨N, hN⟩
    apply isBigO_iff.2
    refine ⟨1, (growth_eventually_mono N hN).mono fun x hx => ?_⟩
    simpa [Real.norm_of_nonneg (growth_pos A x).le,
      Real.norm_of_nonneg (growth_pos B x).le] using hx

theorem not_total : ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
    (∀ x, 0 < f x ∧ 0 < g x) ∧ ¬ (f =O[atTop] g) ∧ ¬ (g =O[atTop] f) := by
  let A : Set ℕ := {n | n % 2 = 0}
  let B : Set ℕ := {n | n % 2 = 1}
  refine ⟨growth A, growth B, continuous_growth A, continuous_growth B,
    fun x => ⟨growth_pos A x, growth_pos B x⟩, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := (growth_bigO_iff A B).mp h
    have hn := hN (2*N) (by omega) (show 2*N % 2 = 0 by omega)
    change 2*N % 2 = 1 at hn
    omega
  · intro h
    obtain ⟨N, hN⟩ := (growth_bigO_iff B A).mp h
    have hn := hN (2*N+1) (by omega) (show (2*N+1) % 2 = 1 by omega)
    change (2*N+1) % 2 = 0 at hn
    omega

end OMA.EventualGrowth

namespace OMA.S_mo_215798
open Filter Asymptotics
open scoped Filter
universe u
abbrev FunctionRep := C(ℝ, ℝ)

noncomputable def ratio (a b : ℝ) : EReal := if b = 0 ∧ a ≠ 0 then ⊤ else ↑(a / b)

def finiteLimits (f g : FunctionRep) : Prop :=
  ⊥ < liminf (fun x => ratio (f x) (g x)) atTop ∧
    limsup (fun x => ratio (f x) (g x)) atTop < ⊤

def tailFilter : Option ℕ → Filter ℝ
  | some n => 𝓟 (Set.Ici (n : ℝ))
  | none => atTop

structure Representative (i : Option ℕ) where
  val : FunctionRep

instance (i : Option ℕ) : Preorder (Representative i) where
  le f g := (f.val : ℝ → ℝ) =O[tailFilter i] (g.val : ℝ → ℝ)
  le_refl f := Asymptotics.isBigO_refl _ _
  le_trans _ _ _ h h' := h.trans h'

abbrev Stage (i : Option ℕ) := Antisymmetrization (Representative i) (· ≤ ·)

def ofFunction (i : Option ℕ) (f : FunctionRep) : Stage i := toAntisymmetrization _ ⟨f⟩

def restrictTail {i j : Option ℕ} (h : tailFilter j ≤ tailFilter i) : Stage i →o Stage j :=
  (show Representative i →o Representative j from
    ⟨fun f => ⟨f.val⟩, fun _ _ hfg => hfg.mono h⟩).antisymmetrization

def transition (n m : ℕ) (h : n ≤ m) : Stage (some n) →o Stage (some m) :=
  restrictTail (Filter.principal_mono.mpr (Set.Ici_subset_Ici.mpr (by exact_mod_cast h)))

def inclusion (n : ℕ) : Stage (some n) →o Stage none :=
  restrictTail (Filter.le_principal_iff.mpr (Ici_mem_atTop (n : ℝ)))

private theorem pointwise {a b c : ℝ} (hc : 0≤c) :
    ((-c:ℝ):EReal)≤ratio a b ∧ ratio a b≤(c:EReal) ↔ |a|≤c*|b| := by
  by_cases hb : b=0
  · subst b
    by_cases ha : a=0
    · subst a; simp [ratio,hc]
    · simp [ratio,ha]
  · simp only [ratio,hb,false_and,if_false,EReal.coe_le_coe_iff]
    rw [←abs_le,abs_div,div_le_iff₀ (abs_pos.mpr hb)]

private theorem comparison (f g : FunctionRep) : finiteLimits f g ↔ (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) := by
  let r := fun x => ratio (f x) (g x)
  change (⊥ < liminf r atTop ∧ limsup r atTop < ⊤) ↔ _
  rw [isBigO_iff]
  constructor
  · rintro ⟨lo,hi⟩
    obtain ⟨a,_,ha⟩ := EReal.exists_between_coe_real lo
    obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real hi
    let c := max |a| |b|
    have hc : 0≤c := (abs_nonneg a).trans (le_max_left _ _)
    have l : -c≤a := (neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a)
    have u : b≤c := (le_abs_self b).trans (le_max_right _ _)
    refine ⟨c,?_⟩
    filter_upwards [eventually_lt_of_lt_liminf ha,eventually_lt_of_limsup_lt hb] with x hx hy
    exact (pointwise hc).mp ⟨(EReal.coe_le_coe_iff.mpr l).trans hx.le,hy.le.trans (EReal.coe_le_coe_iff.mpr u)⟩
  · rintro ⟨c,h⟩
    let C := max c 0
    have hC : 0≤C := le_max_right _ _
    have both : ∀ᶠ x in atTop, ((-C:ℝ):EReal)≤r x ∧ r x≤(C:EReal) := by
      filter_upwards [h] with x hx
      exact (pointwise hC).mpr (hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    exact ⟨(EReal.bot_lt_coe _).trans_le (le_liminf_of_le (h:=both.mono (fun _ hb => hb.1))),
      (limsup_le_of_le (h:=both.mono (fun _ hb => hb.2))).trans_lt (EReal.coe_lt_top _)⟩


private theorem global_representative {f : ℝ → ℝ} {s : ℝ} (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n:ℝ)≤x → g x=f x := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  refine ⟨⟨fun x => f (max (n:ℝ) x), hf.comp_continuous (continuous_const.max continuous_id)
    (fun x => hn.trans_le (le_max_left _ _))⟩, n, ?_⟩
  intro x hx
  exact congrArg f (max_eq_right hx)


private theorem colimit {P : Type*} [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P)
    (compatible : ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x)=F n x) :
    ∃! v : Stage none →o P, ∀ n x, v (inclusion n x)=F n x := by
  let e (f : FunctionRep) := F 0 (ofFunction (some 0) f)
  have atStage (k : ℕ) (f : FunctionRep) : e f=F k (ofFunction (some k) f) :=
    (compatible 0 k (Nat.zero_le _) (ofFunction (some 0) f)).symm
  have mon {f g : FunctionRep} (h : (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ)) : e f≤e g := by
    obtain ⟨c,hc⟩ := isBigO_iff.mp h
    obtain ⟨r,hr⟩ := eventually_atTop.1 hc
    obtain ⟨k,hk'⟩ := exists_nat_ge r
    have hk : (f : ℝ → ℝ) =O[tailFilter (some k)] (g : ℝ → ℝ) :=
      isBigO_iff.mpr ⟨c, Filter.eventually_principal.mpr (fun x hx => hr x (hk'.trans hx))⟩
    rw [atStage k f,atStage k g]
    exact (F k).monotone (show ofFunction (some k) f≤ofFunction (some k) g from hk)
  let ufun : Stage none → P := Quotient.lift (fun x : Representative none => e x.val)
    (fun _ _ h => le_antisymm (mon h.1) (mon h.2))
  let u : Stage none →o P := ⟨ufun,by
    intro x y
    induction x using Antisymmetrization.ind with
    | _ a =>
      induction y using Antisymmetrization.ind with
      | _ b => intro h; exact mon (show (a.val : ℝ → ℝ) =O[atTop] (b.val : ℝ → ℝ) from h)⟩
  refine ⟨u,?_,?_⟩
  · intro n x
    induction x using Antisymmetrization.ind with
    | _ a => exact atStage n a.val
  · intro v hv
    apply OrderHom.ext
    funext x
    induction x using Antisymmetrization.ind with
    | _ a => exact hv 0 (ofFunction (some 0) a.val)


theorem main :
    (∀ (f : ℝ → ℝ) (s : ℝ), ContinuousOn f (Set.Ioi s) →
      ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x) ∧
    (∀ f g : FunctionRep, ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g) ∧
    (∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f) ∧
    (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      inclusion m (transition n m h x) = inclusion n x) ∧
    (∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
      (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
      ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x) := by
  refine ⟨fun _ _ hf => global_representative hf, fun f g => (comparison f g).symm, ?_, ?_, ?_⟩
  · obtain ⟨f,g,hf,hg,hpos,hfg,hgf⟩ := OMA.EventualGrowth.not_total
    exact ⟨⟨f,hf⟩,⟨g,hg⟩,hpos,hfg,hgf⟩
  · intro n m h x
    induction x using Antisymmetrization.ind
    rfl
  · intro P _ F hc
    exact colimit F hc

#print axioms main

end OMA.S_mo_215798
