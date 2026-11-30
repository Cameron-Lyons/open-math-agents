import ContinuationTransfer

/-! Coprime-power descent for Hasse–Weil continuation. Independent induction
identities may determine different powers of the same L-series; their gcd is
sufficient. Cleared identities may include denominators with isolated zeros. -/
namespace PowerContinuation
open Filter
open scoped Topology
noncomputable section

def Continues (f : ℂ → ℂ) (d : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ z : ℂ, 3/2 < z.re → F z = f z ^ d

theorem of_cleared (f : ℂ → ℂ) (d : ℕ) (A B : ℂ → ℂ)
    (a : Meromorphic A) (b : Meromorphic B) (nontrivial : ∃ w, meromorphicOrderAt B w ≠ ⊤)
    (id : ∀ z : ℂ, 3/2 < z.re → f z ^ d * B z = A z) : Continues f d := by
  classical
  let g := A/B
  let F (z : ℂ) := if 3/2 < z.re then f z ^ d else g z
  refine ⟨F,fun z => ?_,fun z h => if_pos h⟩
  have nz := b.exists_meromorphicOrderAt_ne_top_iff_forall.mp nontrivial z
  have same : F =ᶠ[𝓝[≠] z] g := by
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (b z)).mp nz] with w hw
    dsimp only [F]
    split_ifs with h
    · exact (eq_div_iff hw).mpr (id w h)
    · rfl
  exact (MeromorphicAt.meromorphicAt_congr same).mpr ((a z).div (b z))

private theorem zero_power (f : ℂ → ℂ) : Continues f 0 :=
  ⟨fun _ => 1, fun _ => analyticAt_const.meromorphicAt, by simp⟩

theorem gcd {f : ℂ → ℂ} {a b : ℕ} (ha : Continues f a) (hb : Continues f b) : Continues f (a.gcd b) := by
  by_cases zero : a.gcd b = 0
  · rw [zero]; exact zero_power _
  obtain ⟨A,ma,ea⟩ := ha
  obtain ⟨B,mb,eb⟩ := hb
  let u := a.gcdA b
  let v := a.gcdB b
  refine ⟨A^u * B^v,ma.zpow.mul mb.zpow,?_⟩
  intro z hz
  have h : (a:ℤ)*u + (b:ℤ)*v = (a.gcd b:ℕ) := (Nat.gcd_eq_gcd_ab a b).symm
  have nonzero : (a:ℤ)*u + (b:ℤ)*v ≠ 0 := h.trans_ne (by exact_mod_cast zero)
  simp only [Pi.mul_apply,Pi.pow_apply,ea z hz,eb z hz]
  rw [← zpow_natCast (f z) a,← zpow_natCast (f z) b,← zpow_mul,← zpow_mul,
    ← zpow_add' (Or.inr (Or.inl nonzero)),h,zpow_natCast]

theorem family {I : Type*} (s : Finset I) (f : ℂ → ℂ) (degree : I → ℕ)
    (data : ∀ i ∈ s, Continues f (degree i)) : Continues f (s.gcd degree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_power f
  | @insert i s hi ih =>
    rw [Finset.gcd_insert]
    exact gcd (data i (Finset.mem_insert_self _ _)) (ih (fun j hj => data j (Finset.mem_insert_of_mem hj)))

theorem elliptic {K I : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (s : Finset I) (d : I → ℕ) (coprime : s.gcd d = 1) (A B : I → ℂ → ℂ)
    (num : ∀ i ∈ s, Meromorphic (A i)) (den : ∀ i ∈ s, Meromorphic (B i))
    (nz : ∀ i ∈ s, ∃ w, meromorphicOrderAt (B i) w ≠ ⊤)
    (id : ∀ i ∈ s, ∀ z : ℂ, 3/2 < z.re → E.LSeries z ^ d i * B i z = A i z) :
    ∃ L, HasseWeil.HasMeromorphicContinuation E L := by
  have h := family s E.LSeries d (fun i hi => of_cleared _ _ _ _ (num i hi) (den i hi) (nz i hi) (id i hi))
  rw [coprime] at h
  obtain ⟨L,m,ok⟩ := h
  exact ⟨L,m,fun z hz => by simpa using ok z hz⟩

#print axioms gcd
#print axioms elliptic
end
end PowerContinuation
