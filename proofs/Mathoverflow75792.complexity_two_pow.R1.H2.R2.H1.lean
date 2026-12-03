import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

/-! Factor the next predecessor as (x - 1)(x + 1), where x is the previous
power of two. The second factor needs just one additional 1 beyond the
usual expression for x. -/

open Mathoverflow75792

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  induction j with
  | zero => exact ⟨1, by simpa using Reachable.one, by decide⟩
  | succ j ih =>
    obtain ⟨b, hb, bound⟩ := ih
    let x := 2^(2^j)
    have hx : 0 < x := by dsimp [x]; positivity
    have next : 2^(2^(j+1))-1 = (x-1)*(x+1) := by
      rw [pow_succ 2 j, pow_mul]
      change x^2-1 = (x-1)*(x+1)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      rw [hm]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring_nf
      omega
    have upper := (Reachable.pow 2 (2^j) (by decide) (by positivity)).add Reachable.one
    refine ⟨b+(2*2^j+1), next ▸ hb.mul upper, ?_⟩
    rw [pow_succ 2 j]
    omega
