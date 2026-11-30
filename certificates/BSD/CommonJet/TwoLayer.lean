-- @theopavlove, desk notes #640135, #640150, #640174.
import FormalConjectures.Millennium.BSD
import Mathlib

/-! A certificate for summability using a single observed dyadic growth ratio. -/

namespace Worker7TwoLayerConvergence

open Filter

variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

abbrev R (n : ℕ) := (nsmulAddMonoidHom (α := A) (2^n)).range
abbrev T (n : ℕ) := (nsmulAddMonoidHom (α := B) (2^n)).ker
abbrev Q (n : ℕ) := (R A (n+1)).comap (nsmulAddMonoidHom (2^n))
abbrev V (n : ℕ) := T B 1 ⊓ R B n
noncomputable abbrev X (n : ℕ) := (R A n).index * Nat.card (T B n)
noncomputable abbrev F (n : ℕ) := (Q A n).index * Nat.card (V B n)

lemma quotient_step (n : ℕ) : (R A (n+1)).index = (Q A n).index * (R A n).index := by
  rw [Q, AddSubgroup.index_comap]
  apply (AddSubgroup.relIndex_mul_index _).symm
  rintro _ ⟨y, rfl⟩
  exact ⟨2 • y, by change (2^n : ℕ) • ((2 : ℕ) • y) = (2^(n+1) : ℕ) • y;
                     rw [← mul_smul, ← pow_succ]⟩

lemma torsion_step (n : ℕ) : Nat.card (T B (n+1)) = Nat.card (V B n) * Nat.card (T B n) := by
  let f := (nsmulAddMonoidHom (α := B) (2^n)).comp (T B (n+1)).subtype
  have hR : f.range = V B n := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ⟨y.1, rfl⟩⟩
      change (2 : ℕ) • ((2^n : ℕ) • y.val) = 0
      rw [← mul_smul, ← pow_succ']
      exact y.property
    · rintro ⟨hx, y, rfl⟩
      refine ⟨⟨y, ?_⟩, rfl⟩
      change (2^(n+1) : ℕ) • y = 0
      rw [pow_succ', mul_smul]
      exact hx
  let e : f.ker ≃ T B n :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, by
        change (2^(n+1) : ℕ) • x.val = 0
        rw [pow_succ', mul_smul, show (2^n : ℕ) • x.val = 0 from x.property, smul_zero]⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← hR, ← Nat.card_congr e, ← AddSubgroup.index_ker]
  exact f.ker.index_mul_card.symm

lemma step (n : ℕ) : X A B (n+1) = F A B n * X A B n := by
  unfold X F
  rw [quotient_step, torsion_step]
  ring

lemma q_mono : Monotone (Q A) := by
  apply monotone_nat_of_le_succ
  rintro n x ⟨y, hy⟩
  refine ⟨y, ?_⟩
  change (2^(n+1) : ℕ) • y = (2^n : ℕ) • x at hy
  change (2^(n+1+1) : ℕ) • y = (2^(n+1) : ℕ) • x
  simpa only [← mul_smul, ← pow_succ'] using congrArg (fun z : A ↦ (2 : ℕ) • z) hy

lemma v_anti : Antitone (V B) := by
  apply antitone_nat_of_succ_le
  rintro n x ⟨hx, y, hy⟩
  refine ⟨hx, ⟨(2 : ℕ) • y, ?_⟩⟩
  change (2^n : ℕ) • ((2 : ℕ) • y) = x
  rw [← mul_smul, ← pow_succ]
  exact hy

lemma f_anti (hA : Finite (A ⧸ R A 1)) (hB : Finite (T B 1)) : Antitone (F A B) := by
  let := hA
  let := hB
  intro m n hmn
  apply Nat.mul_le_mul
  · apply Nat.le_of_dvd _ (AddSubgroup.index_dvd_of_le (q_mono A hmn))
    refine Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le (show R A 1 ≤ Q A m from ?_)) ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨y, by change (2^(m+1) : ℕ) • y = (2^m : ℕ) • ((2 : ℕ) • y);
                   rw [pow_succ, mul_smul]⟩
    · exact Nat.card_pos (α := A ⧸ R A 1)
  · let : Finite (V B m) := Finite.of_injective _ (AddSubgroup.inclusion_injective
      (show V B m ≤ T B 1 from inf_le_left))
    exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (v_anti B hmn))

lemma sum_of_two_layers (hA : Finite (A ⧸ R A 1)) (hB : Finite (T B 1))
    (m b : ℕ) (hb : 0 < b) (h : X A B (m+1) < b * X A B m) :
    Summable (fun n : ℕ ↦ (X A B n : ℝ) / (b : ℝ)^n) := by
  rw [step] at h
  have hf : F A B m < b := lt_of_not_ge fun hg ↦ (not_le_of_gt h) (Nat.mul_le_mul_right _ hg)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply summable_of_ratio_norm_eventually_le (r := (F A B m : ℝ) / b)
    ((div_lt_one hb').2 (by exact_mod_cast hf))
  filter_upwards [eventually_ge_atTop m] with n hn
  have hstep : X A B (n+1) ≤ F A B m * X A B n := by
    rw [step]
    exact Nat.mul_le_mul_right _ (f_anti A B hA hB hn)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
  calc
    (X A B (n+1) : ℝ) / ((b : ℝ)^n * b) ≤
        ((F A B m : ℝ) * X A B n) / ((b : ℝ)^n * b) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hstep) (by positivity)
    _ = (F A B m : ℝ) / b * ((X A B n : ℝ) / (b : ℝ)^n) := by
      field_simp

lemma finite_first_of_positive (n : ℕ) (hx : X A B (n+1) ≠ 0) :
    Finite (A ⧸ R A 1) ∧ Finite (T B 1) := by
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hx
  let : Finite (A ⧸ R A (n+1)) := Nat.finite_of_card_ne_zero hA
  let : Finite (T B (n+1)) := Nat.finite_of_card_ne_zero hB
  constructor
  · have hc : R A (n+1) ≤ (R A 1).comap (AddMonoidHom.id A) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(2^n : ℕ) • x, by change (2 : ℕ) • ((2^n : ℕ) • x) = (2^(n+1) : ℕ) • x;
                                rw [← mul_smul, ← pow_succ']⟩
    apply Finite.of_surjective (QuotientAddGroup.map _ _ _ hc)
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (R A 1) y
    exact ⟨QuotientAddGroup.mk' (R A (n+1)) x, rfl⟩
  · have hc : T B 1 ≤ T B (n+1) := by
      intro x hx
      change (2^(n+1) : ℕ) • x = 0
      rw [pow_succ, mul_smul, show (2 : ℕ) • x = 0 from hx, smul_zero]
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective hc)

lemma certificate_iff (b : ℕ) (hb : 0 < b) :
    Summable (fun n : ℕ ↦ (X A B n : ℝ) / (b : ℝ)^n) ↔
      ∃ m : ℕ, X A B (m+1) < b * X A B m := by
  constructor
  swap
  · rintro ⟨m, hm⟩
    by_cases hfin : Finite (A ⧸ R A 1) ∧ Finite (T B 1)
    · exact sum_of_two_layers A B hfin.1 hfin.2 m b hb hm
    · have hz (n : ℕ) : X A B (n+1) = 0 :=
        not_not.mp fun h ↦ hfin (finite_first_of_positive A B n h)
      apply (summable_nat_add_iff 1).mp
      simp [hz]
  intro hs
  by_contra! h
  have hr : (0 : ℝ) < b := by exact_mod_cast hb
  have hmono : Monotone (fun n : ℕ ↦ (X A B n : ℝ) / (b : ℝ)^n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [pow_succ, le_div_iff₀ (by positivity)]
    calc
      (X A B n : ℝ) / (b : ℝ)^n * ((b : ℝ)^n * b) = (b : ℝ) * X A B n := by field_simp
      _ ≤ (X A B (n+1) : ℝ) := by exact_mod_cast h n
  have hone : X A B 0 = 1 := by
    have hR : R A 0 = ⊤ := by ext x; simp [R]
    have hT : T B 0 = ⊥ := by ext x; simp [T, AddMonoidHom.mem_ker]
    simp [X, hR, hT]
  have hlo (n : ℕ) : (1 : ℝ) ≤ (X A B n : ℝ) / (b : ℝ)^n := by
    simpa only [hone, Nat.cast_one, pow_zero, div_one] using hmono (Nat.zero_le n)
  have hh := ge_of_tendsto hs.tendsto_atTop_zero (Eventually.of_forall hlo)
  norm_num at hh

lemma curve_certificate_iff (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (k : ℕ) :
    let Y := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    Summable (fun n ↦ (Y n : ℝ) / ((2 : ℝ)^(k+1))^n) ↔
      ∃ m : ℕ, Y (m+1) < 2^(k+1) * Y m := by
  have hc := certificate_iff E.Point E.tateShafarevich (2^(k+1)) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hc
  exact hc

end Worker7TwoLayerConvergence

#print axioms Worker7TwoLayerConvergence.curve_certificate_iff
