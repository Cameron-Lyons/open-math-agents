import research.KotzigExactProbability
import research.KotzigTripleSplit

/-! # The fixed-density cyclic Case A finishing lemma

Montgomery–Pokrovskiy–Sudakov, Lemma 2.6, on the near-distance colouring.
Only the small vertex and colour fields have a joint product marginal.
Every admissible pair and exact palette can be chosen after seeing all four
fields. A single enlarged probability space supplies the auxiliary masks. -/
namespace KotzigCaseAFinishing
open Finset Filter KotzigCoupling KotzigFinishingLaw KotzigReservoir KotzigCyclicPrescribed
  KotzigExactParameters KotzigExactRequest KotzigTripleSplit

private theorem parts {J : Type*} [DecidableEq J] (M R F B D : Finset J)
    (apart : Disjoint M R) (all : F ∪ B ∪ D = R) (fb : Disjoint F B) (fd : Disjoint (F ∪ B) D) :
    Disjoint M F ∧ Disjoint (M ∪ F) B ∧ Disjoint (M ∪ F ∪ B) D ∧
      Disjoint (M ∪ F) (B ∪ D) ∧ Disjoint B D ∧ M ∪ F ∪ B ∪ D = M ∪ R := by
  rw [← all] at apart ⊢
  simp only [disjoint_union_left,disjoint_union_right] at apart fd ⊢
  simp only [union_assoc]
  tauto

/-- For fixed rates P, r, e with r/2 < P and e within the surplus-matching
capacity, the exact-palette conclusion holds with probability tending to one.
The source size may take any integer value between en/2 and en. -/
theorem cyclic_finishing (P r e μ ξ ε : ℝ) (p1 : P ≤ 1) (r0 : 0 < r) (r1 : r < 1)
    (capacity : r/2 < P) (cap : e ≤ r+(P-r/2)*r/256) (e0 : 0 < e) (e1 : e ≤ 1)
    (μ0 : 0 < μ) (μ1 : μ ≤ 1) (ξ0 : 0 < ξ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => P) → HasLaw ρ C (fun _ => r) → HasLaw ρ W (rates μ μ) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
      prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ) < ε := by
  let u := μ/3
  have u0 : 0 < u := by dsimp [u]; positivity
  have u1 : u ≤ 1 := by dsimp [u]; linarith
  obtain ⟨a,v,room⟩ := choose μ u ξ e μ0 u0 u1 ξ0 e0
  let g := μ-a.absorber-a.middle
  have g0 : 0 < g := by dsimp [g]; linarith [v.free]
  have g1 : g ≤ 1 := by dsimp [g]; linarith [v.apos,v.bpos]
  filter_upwards [KotzigExactProbability.partitioned a P r e ξ μ u g ε p1 r0 r1 capacity cap ξ0 e1
    μ1 u0 u1 g0 g1 ε0 v room] with n finish
  intro hn Ω _ ρ nn V C W vl cl wl vd cd
  let J := Fin n ⊕ Host n
  let Ω' := World Ω J
  obtain ⟨ρ',f,b,d,nn',marg,fl,bl,dl,ps⟩ :=
    KotzigTripleSplit.split ρ nn W (rates μ μ) (rates g u) (rates a.middle u) (rates a.absorber u)
    (fun i => by cases i <;> first | exact g0 | exact u0)
    (fun i => by cases i <;> first | exact v.bpos.le | exact u0.le)
    (fun i => by cases i <;> first | exact v.apos.le | exact u0.le)
    (fun i => by
      cases i with
      | inl _ => change (μ-a.absorber-a.middle)+a.middle+a.absorber = μ; ring
      | inr _ => change μ/3+μ/3+μ/3 = μ; ring) wl
  let V' (w : Ω') := V w.1.1
  let C' (w : Ω') := C w.1.1
  have v' : HasLaw ρ' V' (fun _ => P) := fun E => (marg (fun w => E (V w))).trans (vl E)
  have c' : HasLaw ρ' C' (fun _ => r) := fun E => (marg (fun w => E (C w))).trans (cl E)
  have pv (w : Ω') := project (ps w) (Sum.inr : Host n → J)
  have pc (w : Ω') := project (ps w) (Sum.inl : Fin n → J)
  have vv (w : Ω') := parts (bitSet (V' w)) (verts (W w.1.1)) (verts (f w)) (verts (b w)) (verts (d w))
    (vd _) (pv w).1 (pv w).2.1 (pv w).2.2
  have cc (w : Ω') := parts (bitSet (C' w)) (rainbowPool (W w.1.1))
    (rainbowPool (f w)) (rainbowPool (b w)) (rainbowPool (d w))
    (cd _) (pc w).1 (pc w).2.1 (pc w).2.2
  have h := finish hn ρ' nn' V' C' f b d v' c' fl bl dl (fun w => (vv w).1) (fun w => (cc w).1)
    (fun w => (vv w).2.1) (fun w => (vv w).2.2.1) (fun w => (cc w).2.2.2.1) (fun w => (cc w).2.2.2.2.1)
  let fail (w : Ω) := ¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ
  change prob ρ fail < ε
  rw [← marg fail]
  apply lt_of_le_of_lt (prob_mono ρ' nn' ?_) h
  intro w bad good
  apply bad
  rw [(vv w).2.2.2.2.2,(cc w).2.2.2.2.2] at good
  exact good

/-- In the notation of Lemma 2.6, take e ≤ P/2 and 0 < η ≤ P/4096.
Then r=(1-η)e has sufficient capacity. The exact-size en case is included
in the stronger interval of source sizes in Exact. -/
theorem lemma_2_6 (P e η μ ξ ε : ℝ) (p1 : P ≤ 1) (e0 : 0 < e) (ep : e ≤ P/2)
    (η0 : 0 < η) (ηp : η ≤ P/4096) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (ξ0 : 0 < ξ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => P) → HasLaw ρ C (fun _ => (1-η)*e) → HasLaw ρ W (rates μ μ) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
      prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w)) (bitSet (C w) ∪ rainbowPool (W w)) e ξ) < ε := by
  let r := (1-η)*e
  have pos : 0 < P := by linarith
  have half : e/2 ≤ r := by dsimp [r]; nlinarith [mul_nonneg (show 0 ≤ 1/2-η by linarith) e0.le]
  have re : r ≤ e := by dsimp [r]; nlinarith [mul_nonneg η0.le e0.le]
  have gap : P/2 ≤ P-r/2 := by linarith
  have prod := mul_le_mul gap half (show 0 ≤ e/2 by positivity) (by linarith : 0 ≤ P-r/2)
  have cap : e ≤ r+(P-r/2)*r/256 := by
    have z := mul_le_mul_of_nonneg_right ηp e0.le
    have eq : e-r = η*e := by dsimp [r]; ring
    nlinarith [mul_nonneg pos.le e0.le]
  exact cyclic_finishing P r e μ ξ ε p1 (by linarith) (by linarith) (by linarith) cap e0 (by linarith)
    μ0 μ1 ξ0 ε0

end KotzigCaseAFinishing
