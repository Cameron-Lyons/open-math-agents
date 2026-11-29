import research.KotzigRegularization

/-! # Producing the regularized pair from cyclic shift regularity -/
namespace KotzigRegularizedPair
open Finset KotzigLeaf KotzigCyclicPrescribed KotzigDistributive KotzigRandomSwitcher KotzigReservoir
open KotzigReservoirCounts KotzigShiftEnergy KotzigCyclicRegularity KotzigRegularizedMatching

noncomputable def exceptions {n m : ℕ} (A : Finset (Host n)) (lab : Host n → Fin m) (w : Fin m → Bool) (p τ : ℝ) :
    Finset (Host n) := univ.filter (fun d => τ ≤ |∑ a ∈ A, centred p (w (lab (a+d)))|)

theorem exc_small {n m : ℕ} (A : Finset (Host n)) (lab : Host n → Fin m) (w : Fin m → Bool)
    (p κ τ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (κ0 : 0 ≤ κ) (τ0 : 0 < τ)
    (good : Regular lab p κ w) (h : ℕ)
    (bound : ((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2) ≤ h*τ^2) :
    (exceptions A lab w p τ).card ≤ h := by
  have e := exceptional lab p κ τ p0 p1 κ0 τ0.le w good A
  have a : (A.card:ℝ) ≤ (2*n+1:ℕ) := by exact_mod_cast (by simpa [Host] using A.card_le_univ : A.card ≤ 2*n+1)
  have ee : ((exceptions A lab w p τ).card:ℝ)*τ^2 ≤ A.card*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2) := by
    simpa only [exceptions,Host,Fintype.card_fin] using e
  have end' := ee.trans ((mul_le_mul_of_nonneg_right a (by positivity)).trans bound)
  exact_mod_cast le_of_mul_le_mul_right end' (sq_pos_of_pos τ0)

private theorem preimage_small {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (S : Finset B) (f : A → B) (inj : Function.Injective f) :
    (univ.filter (fun x => f x ∈ S)).card ≤ S.card :=
  card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ _ eq => inj eq)

/-- Deterministic regularization simultaneously for all q-element source
sets. Both regularity properties are marginal properties of the samples. -/
theorem of_regular {n : ℕ} (hn : 0 < n) (w : Host n → Bool) (v : Fin n → Bool)
    (r μ κ τ p γ : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1)
    (κ0 : 0 ≤ κ) (τ0 : 0 < τ) (q h : ℕ)
    (colour : Regular (offset hn) r κ v) (vertices : Regular id μ κ w)
    (bound : ((2*n+1:ℕ):ℝ)*((2*n+1:ℕ)+κ*((2*n+1:ℕ):ℝ)^2) ≤ h*τ^2)
    (upper₁ : r*(bitSet w).card+τ ≤ ⌈(p+γ)*(5*n+2)⌉₊)
    (upper₂ : r*q+τ ≤ ⌈(p+γ)*(5*n+2)⌉₊)
    (upper₃ : 2*μ*q+2*τ ≤ ⌈(p+γ)*(5*n+2)⌉₊)
    (lower : (⌊(p-γ)*(5*n+2)⌋₊:ℝ)+8*h+τ ≤ r*(bitSet w).card) :
    Regularized hn (bitSet w) (bitSet v) p γ q h := by
  classical
  let Z := bitSet w
  let T := bitSet v
  let c := nd n hn
  let cap := ⌈(p+γ)*(5*n+2)⌉₊
  let lo := ⌊(p-γ)*(5*n+2)⌋₊
  intro U qs sep
  let E := raw hn U Z T
  let A₀ := exceptions Z (offset hn) v r τ
  let B₀ := exceptions U (offset hn) v r τ
  let C₀ := exceptions U id w μ τ
  let A := univ.filter (fun x => -x ∈ A₀)
  let B := univ.filter (fun x => -x ∈ B₀)
  let C := univ.filter (fun d : Fin n => step d ∈ C₀ ∨ -step d ∈ C₀)
  have aS : A.card ≤ h := (preimage_small A₀ Neg.neg neg_injective).trans (exc_small Z _ v r κ τ r0 r1 κ0 τ0 colour h bound)
  have bS : B.card ≤ h := (preimage_small B₀ Neg.neg neg_injective).trans (exc_small U _ v r κ τ r0 r1 κ0 τ0 colour h bound)
  have cS : C.card ≤ 2*h := by
    have inj : Function.Injective (step (n:=n)) := fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    have count := exc_small U id w μ κ τ μ0 μ1 κ0 τ0 vertices h bound
    have plus := (preimage_small C₀ step inj).trans count
    have minus := (preimage_small C₀ (fun d => -step d) (neg_injective.comp inj)).trans count
    dsimp only [C]; rw [filter_or]
    exact (card_union_le _ _).trans (by omega)
  have ls (x : Host n) (hx : x ∈ U) (out : x ∉ A) :
      |(((E.filter (fun e => x = e.1)).card:ℝ)-r*Z.card)| < τ := by
    rw [show (((E.filter (fun e => x = e.1)).card:ℝ)-r*Z.card) = _ from left_count hn U Z v sep r x hx]
    exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,far⟩⟩))
  have rs (y : Host n) (hy : y ∈ Z) (out : y ∉ B) :
      |(((E.filter (fun e => y = e.2)).card:ℝ)-r*q)| < τ := by
    rw [← qs,show (((E.filter (fun e => y = e.2)).card:ℝ)-r*U.card) = _ from right_count hn U Z v sep r y hy]
    exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,far⟩⟩))
  have cu (d : Fin n) (out : d ∉ C) : (E.filter (fun e => d = c e.1 e.2)).card ≤ cap := by
    have clean : step d ∉ C₀ ∧ -step d ∉ C₀ := by simpa [C,not_or] using out
    have high (j) (ok : j ∉ C₀) : (∑ a ∈ U, centred μ (w (a+j))) < τ :=
      (le_abs_self _).trans_lt (lt_of_not_ge (fun big => ok (mem_filter.mpr ⟨mem_univ _,big⟩)))
    have edge := colour_upper hn U w T sep μ d
    rw [qs] at edge
    change ((E.filter (fun e => d = c e.1 e.2)).card:ℝ) ≤ _ at edge
    apply (Nat.cast_le (α:=ℝ)).mp
    change _ ≤ (⌈(p+γ)*(5*n+2)⌉₊:ℝ)
    linarith [high _ clean.1,high _ clean.2]
  have rect : E ⊆ U ×ˢ Z := filter_subset _ _
  have upperL (x : Host n) (out : x ∉ A) : (E.filter (fun e => x = e.1)).card ≤ cap := by
    by_cases hx : x ∈ U
    · have up := (abs_lt.mp (ls x hx out)).2
      change r*Z.card+τ ≤ (cap:ℝ) at upper₁
      exact_mod_cast (show ((E.filter (fun e => x = e.1)).card:ℝ) ≤ cap by linarith)
    · have empty : E.filter (fun e => x = e.1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ei,eq⟩ := mem_filter.mp he
        exact hx (eq ▸ (mem_product.mp (rect ei)).1)
      simp [empty]
  have upperR (y : Host n) (out : y ∉ B) : (E.filter (fun e => y = e.2)).card ≤ cap := by
    by_cases hy : y ∈ Z
    · have up := (abs_lt.mp (rs y hy out)).2
      change r*q+τ ≤ (cap:ℝ) at upper₂
      exact_mod_cast (show ((E.filter (fun e => y = e.2)).card:ℝ) ≤ cap by linarith)
    · have empty : E.filter (fun e => y = e.2) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ei,eq⟩ := mem_filter.mp he
        exact hy (eq ▸ (mem_product.mp (rect ei)).2)
      simp [empty]
  obtain ⟨F,sub,pal,src,tgt,clr,low⟩ := KotzigRegularization.trim hn U Z T E rect sep (fun _ he => (mem_filter.mp he).2)
    A B C lo cap upperL upperR cu (by
      intro x hx
      obtain ⟨xu,xa⟩ := mem_sdiff.mp hx
      have low := (abs_lt.mp (ls x xu xa)).1
      change (lo:ℝ)+8*h+τ ≤ r*Z.card at lower
      have deg : (lo:ℝ)+8*h ≤ (E.filter (fun e => x = e.1)).card := by linarith
      have degN : lo+8*h ≤ (E.filter (fun e => x = e.1)).card := by exact_mod_cast deg
      omega)
  have miss := card_le_card_sdiff_add_card (s:=U) (t:=A)
  have N : 2*Fintype.card (Host n)+Fintype.card (Fin n) = 5*n+2 := by simp [Host]; omega
  simpa only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,lo,cap] using
    (show ∃ (S : Finset (Host n)) (F : Finset (Host n × Host n)), S ⊆ U ∧ U.card ≤ S.card+h ∧ F ⊆ U ×ˢ Z ∧
      (∀ e ∈ F, c e.1 e.2 ∈ T) ∧ (∀ x, (F.filter (fun e => x=e.1)).card ≤ cap) ∧
      (∀ y, (F.filter (fun e => y=e.2)).card ≤ cap) ∧ (∀ d, (F.filter (fun e => d=c e.1 e.2)).card ≤ cap) ∧
      (∀ x ∈ S, lo ≤ (F.filter (fun e => x=e.1)).card) from ⟨U \ A,F,sdiff_subset,by omega,sub,pal,src,tgt,clr,low⟩)

end KotzigRegularizedPair
