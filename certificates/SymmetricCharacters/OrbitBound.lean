import SupportObstruction

/-! A sufficient condition for the trivial character to exceed the strict threshold:
few permutation cycles, counting fixed points as cycles. -/
namespace CharacterSupport
open Equiv Real

noncomputable def cycleCount {n : ℕ} (g : Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid g))

theorem centralizer_le_orbit_power {n : ℕ} (g : Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {g}) ≤ n ^ cycleCount g := by
  classical
  let C := Quotient (Perm.SameCycle.setoid g)
  let eval : Subgroup.centralizer {g} → (C → Fin n) := fun k c => k.val c.out
  have hInjective : Function.Injective eval := by
    intro k l h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let c : C := Quotient.mk _ x
    have hsame : g.SameCycle c.out x := Quotient.exact (Quotient.out_eq c)
    obtain ⟨m,hm⟩ := hsame
    have comm (z : Subgroup.centralizer {g}) : Commute z.val (g ^ m) :=
      (show Commute z.val g from Subgroup.mem_centralizer_singleton_iff.mp z.property).zpow_right m
    have hrep : k.val c.out = l.val c.out := congrFun h c
    calc k.val x = (k.val * g ^ m) c.out := by rw [Perm.mul_apply,hm]
         _ = (g ^ m) (l.val c.out) := by rw [(comm k).eq,Perm.mul_apply,hrep]
         _ = l.val x := by rw [← Perm.mul_apply,← (comm l).eq,Perm.mul_apply,hm]
  simpa only [Nat.card_fun,Nat.card_fin,cycleCount,C] using Nat.card_le_card_of_injective eval hInjective

theorem exceeds_by_one {n : ℕ} (hn : 0 < n) (g : Perm (Fin n)) {δ : ℝ}
    (hc : (cycleCount g : ℝ) * log n < 2*δ*sqrt n) :
    sqrt (Nat.card (Subgroup.centralizer {g})) * exp (-δ*sqrt n) < 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hz : (0:ℝ) < Nat.card (Subgroup.centralizer {g}) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (Subgroup.centralizer {g}))
  have hzbound : (Nat.card (Subgroup.centralizer {g}) : ℝ) ≤ (n : ℝ) ^ cycleCount g := by
    exact_mod_cast centralizer_le_orbit_power g
  have hlog := log_le_log hz hzbound
  rw [log_pow] at hlog
  apply (log_lt_log_iff (mul_pos (sqrt_pos.2 hz) (exp_pos _)) zero_lt_one).mp
  rw [log_one,log_mul (sqrt_pos.2 hz).ne' (exp_pos _).ne',log_sqrt hz.le,log_exp]
  linarith

#print axioms centralizer_le_orbit_power
#print axioms exceeds_by_one
end CharacterSupport
