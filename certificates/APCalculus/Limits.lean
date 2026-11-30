import TailColimit
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Relate the extended-real liminf/limsup in the question to the colimit
order. At a zero denominator use 0 for 0/0 and infinity for nonzero/0.
Only the magnitude of the latter value matters for boundedness. -/
namespace TailLimits
open Filter Asymptotics TailColimit

noncomputable def ratio (a b : ℝ) : EReal := if b=0 ∧ a≠0 then ⊤ else ↑(a/b)

theorem pointwise {a b c : ℝ} (hc : 0≤c) :
    ((-c:ℝ):EReal)≤ratio a b ∧ ratio a b≤(c:EReal) ↔ |a|≤c*|b| := by
  by_cases hb : b=0
  · subst b
    by_cases ha : a=0
    · subst a; simp [ratio,hc]
    · simp [ratio,ha]
  · simp only [ratio,hb,false_and,if_false,EReal.coe_le_coe_iff]
    rw [←abs_le,abs_div,div_le_iff₀ (abs_pos.mpr hb)]

def finiteLimits (f g : ℝ → ℝ) : Prop :=
  ⊥ < liminf (fun x => ratio (f x) (g x)) atTop ∧
    limsup (fun x => ratio (f x) (g x)) atTop < ⊤

theorem comparison (f g : ℝ → ℝ) : finiteLimits f g ↔ f =O[atTop] g := by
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

theorem quotient_order (f g : Fun) : finiteLimits f g ↔ cls none f≤cls none g :=
  (comparison f g).trans (bigO_iff f g)

#print axioms pointwise
#print axioms comparison
#print axioms quotient_order
end TailLimits
