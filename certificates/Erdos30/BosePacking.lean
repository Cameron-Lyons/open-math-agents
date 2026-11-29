import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! Bose–Chowla over a finite base field, followed by cyclic interval averaging.
The construction is from Bose and Chowla, Theorems in the additive theory of
numbers, Comment. Math. Helv. 37 (1962), 141–147. -/
namespace BosePacking

private theorem pair_recovery {F L : Type*} [Field F] [Field L] (i : F →+* L)
    (θ : L) (hθ : θ ∉ Set.range i) (a b c d : F)
    (h : (θ+i a)*(θ+i c) = (θ+i b)*(θ+i d)) :
    (a=b ∧ c=d) ∨ (a=d ∧ c=b) := by
  have hc : θ*i (a+c-b-d) = i (b*d-a*c) := by
    simp only [map_add,map_sub,map_mul]
    linear_combination h
  have hsum : a+c = b+d := by
    by_contra hne
    have hz : a+c-b-d ≠ 0 := by intro hz; apply hne; linear_combination hz
    have hnz : i (a+c-b-d) ≠ 0 := (map_ne_zero i).mpr hz
    apply hθ
    refine ⟨(b*d-a*c)/(a+c-b-d), ?_⟩
    rw [map_div₀, div_eq_iff hnz, hc]
  have hz : a+c-b-d = 0 := by linear_combination hsum
  rw [hz, map_zero, mul_zero] at hc
  have hprod : b*d-a*c = 0 := i.injective (by simpa using hc.symm)
  have roots : (a-b)*(a-d) = 0 := by linear_combination a*hsum+hprod
  rcases mul_eq_zero.mp roots with hab | had
  · have ha := sub_eq_zero.mp hab
    exact Or.inl ⟨ha, by linear_combination hsum - (sub_eq_zero.mpr ha)⟩
  · have ha := sub_eq_zero.mp had
    exact Or.inr ⟨ha, by linear_combination hsum - (sub_eq_zero.mpr ha)⟩

private theorem cyclic_set {F L : Type*} [Field F] [Field L] [Finite F] [Finite L]
    (i : F →+* L) (q : ℕ) (hq : 2 ≤ q) (hF : Nat.card F = q) (hL : Nat.card L = q^2) :
    ∃ B : Finset (ZMod (q^2-1)), B.card = q ∧ IsSidon (B : Set (ZMod (q^2-1))) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hns : ¬ Function.Surjective i := by
    intro onto
    have := Nat.card_le_card_of_surjective i onto
    rw [hF,hL] at this
    nlinarith
  obtain ⟨θ,hθ⟩ : ∃ θ : L, θ ∉ Set.range i := by simpa [Function.Surjective] using hns
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have ho : orderOf g = q^2-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hL]
  have hrep (x : F) : ∃ t : ℕ, (g : L)^t = θ + i x := by
    have hn : θ+i x ≠ 0 := by
      intro hz; apply hθ; exact ⟨-x,by rw [map_neg]; linear_combination -hz⟩
    obtain ⟨n,hn'⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hn))
    exact ⟨n, by simpa using congrArg Units.val hn'⟩
  choose e he using hrep
  let f (x : F) : ZMod (q^2-1) := (e x : ℕ)
  have lift {u v : ℕ} (h : (u : ZMod (q^2-1)) = (v : ZMod (q^2-1))) :
      (g : L)^u = (g : L)^v := by
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    rw [←ho] at hmod
    exact_mod_cast (congrArg Units.val (pow_eq_pow_iff_modEq.mpr hmod : g^u=g^v))
  have inj : Function.Injective f := by
    intro a b hab
    have h := lift hab
    rw [he,he] at h
    exact i.injective (add_left_cancel h)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ← Nat.card_eq_fintype_card, hF]
  · intro A hA B hB C hC D hD heq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hD
    have h := lift (u := e a+e c) (v := e b+e d) (by simpa [f] using heq)
    simp only [pow_add, he] at h
    rcases pair_recovery i θ hθ a b c d h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- Every prime power q admits a cyclic Sidon set of size q modulo q²−1. -/
theorem prime_power (p r : ℕ) (hp : p.Prime) (hr : r ≠ 0) :
    ∃ B : Finset (ZMod ((p^r)^2-1)), B.card = p^r ∧ IsSidon (B : Set (ZMod ((p^r)^2-1))) := by
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  let L := GaloisField p (r*2)
  have hr2 : r*2 ≠ 0 := by omega
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := L)
    (by dsimp [F,L]; rw [GaloisField.finrank p hr,GaloisField.finrank p hr2]; exact dvd_mul_right _ _)
  exact cyclic_set i.toRingHom (p^r) (by
    have := Nat.pow_le_pow_right hp.pos (show 1 ≤ r by omega)
    simpa using hp.two_le.trans (by simpa using this : p ≤ p^r))
    (GaloisField.card p r hr) (by rw [←pow_mul]; exact GaloisField.card p (r*2) hr2)

/-- Translate a finite set of residues across an interval. Strictly more
than (m−1) points on average forces a translate containing at least m. -/
theorem window {N L m : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : IsSidon (B : Set (ZMod N))) (hL : L ≤ N) (hm : 0 < m)
    (density : N*(m-1) < L*B.card) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 L ∧ IsSidon (A : Set ℕ) ∧ A.card = m := by
  classical
  let W (t : ZMod N) : Finset ℕ := (Finset.range L).filter fun a : ℕ => (a : ZMod N)+t ∈ B
  have column (a : ℕ) :
      (∑ t : ZMod N, if (a : ZMod N)+t ∈ B then 1 else 0 : ℕ) = B.card := by
    calc
      _ = ∑ t : ZMod N, if t ∈ B then 1 else 0 :=
        Equiv.sum_comp (Equiv.addLeft (a : ZMod N)) (fun t => if t ∈ B then (1:ℕ) else 0)
      _ = B.card := by simp
  have count : ∑ t, (W t).card = L*B.card := by
    simp only [W, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [column]
    simp
  obtain ⟨t, ht⟩ : ∃ t, m ≤ (W t).card := by
    by_contra! bad
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod N)))
      (fun t _ => show (W t).card ≤ m-1 by have := bad t; omega)
    rw [count] at hh
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hh
    exact (not_lt_of_ge (by simpa using hh : L*B.card ≤ N*(m-1))) density
  obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq ht
  let plusOne : ℕ ↪ ℕ := ⟨fun a => a+1,fun a b h => by simpa using h⟩
  have hmem {a : ℕ} (ha : a ∈ S) : a < L ∧ (a : ZMod N)+t ∈ B := by
    have h := Finset.mem_filter.mp (hsub ha)
    exact ⟨Finset.mem_range.mp h.1,h.2⟩
  refine ⟨S.map plusOne,?_,?_,by simpa using hcard⟩
  · intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _,(hmem ha).1⟩
  · intro a0 ha0 b0 hb0 c0 hc0 d0 hd0 h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ha0
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hb0
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hc0
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hd0
    change a+1+(c+1)=b+1+(d+1) at h
    have hsum : a+c=b+d := by omega
    have hm' : (a : ZMod N)+t+(c+t) = (b : ZMod N)+t+(d+t) := by
      have hh := congrArg (fun n : ℕ => (n : ZMod N)) hsum
      push_cast at hh
      linear_combination hh
    have back {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (eq : (u : ZMod N)+t=v+t) :
        plusOne u = plusOne v := by
      have eq' := add_right_cancel eq
      have huv := (ZMod.natCast_eq_natCast_iff u v N).mp eq'
      exact congrArg plusOne (huv.eq_of_lt_of_lt ((hmem hu).1.trans_le hL) ((hmem hv).1.trans_le hL))
    rcases hB _ (hmem ha).2 _ (hmem hb).2 _ (hmem hc).2 _ (hmem hd).2 hm' with h | h
    · exact Or.inl ⟨back ha hb h.1, back hc hd h.2⟩
    · exact Or.inr ⟨back ha hd h.1, back hc hb h.2⟩

/-- For every prime power q≥m≥2, an interval of length q(m−1) suffices. -/
theorem pack (p r m : ℕ) (hp : p.Prime) (hr : r ≠ 0) (hm : 2 ≤ m) (hmq : m ≤ p^r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p^r*(m-1)) ∧ IsSidon (A : Set ℕ) ∧ A.card=m := by
  let q := p^r
  have hq : m ≤ q := hmq
  have hq2 : 2 ≤ q := hm.trans hq
  have hN : 0 < q^2-1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ q^2 by nlinarith)]
  let : NeZero (q^2-1) := ⟨hN.ne'⟩
  obtain ⟨B,hcard,hB⟩ := prime_power p r hp hr
  apply window B hB (m := m) (L := q*(m-1)) _ (by omega)
  · rw [hcard]
    change (q^2-1)*(m-1)<q*(m-1)*q
    have hlt : q^2-1 < q^2 := by omega
    have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < m-1 by omega)
    nlinarith only [this]
  · have hsub : m-1 < q := by omega
    have hh := Nat.mul_lt_mul_of_pos_left hsub (show 0 < q by omega)
    change q*(m-1) ≤ q^2-1
    rw [sq]; omega

/-- Uniformly below a prime power with additive distance at most D, the
coefficient of m in the packing bound can be taken to be D−1 (truncated at zero). -/
theorem near_prime_power (p r m D : ℕ) (hp : p.Prime) (hr : r ≠ 0)
    (hm : 2 ≤ m) (hmq : m ≤ p^r) (hnear : p^r ≤ m+D) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (m^2+(D-1)*m) ∧ IsSidon (A : Set ℕ) ∧ A.card=m := by
  obtain ⟨A,hA,hS,hcard⟩ := pack p r m hp hr hm hmq
  refine ⟨A,hA.trans (Finset.Icc_subset_Icc_right ?_),hS,hcard⟩
  calc
    p^r*(m-1) ≤ (m+D)*(m-1) := Nat.mul_le_mul_right _ hnear
    _ ≤ m^2+(D-1)*m := by
      cases m with
      | zero => omega
      | succ m => cases D <;> simp <;> nlinarith

end BosePacking
#print axioms BosePacking.prime_power
#print axioms BosePacking.pack
#print axioms BosePacking.near_prime_power
