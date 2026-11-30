import PrimePowerTail
import Mathlib.Analysis.Meromorphic.Order

/-! The first two layers of the von Mangoldt series give an explicit
meromorphic expression for the prime logarithm series on Re(s)>1/3. -/
namespace PrimeLayerFormula
open ArithmeticFunction PrimePowerTail Complex
open scoped LSeries.notation Classical Topology
noncomputable section

def single (J : ℕ) (p : Nat.Primes) := index J (p,0)
def layer (J : ℕ) (n : ℕ) : ℂ := if n ∈ Set.range (single J) then (vonMangoldt n : ℂ) else 0
def phi (s : ℂ) := LSeries (layer 0) s
def D (s : ℂ) := -deriv riemannZeta s / riemannZeta s

private theorem shift (J : ℕ) (p : Nat.Primes) (k : ℕ) :
    index J (p,k+1) = index (J+1) (p,k) := by unfold index; dsimp only; congr 1; omega

theorem partition (J : ℕ) : tail J = layer J + tail (J+1) := by
  funext n
  by_cases cur : n ∈ Set.range (index J)
  · obtain ⟨⟨p,k⟩,rfl⟩ := cur
    have same := Set.mem_range_self (f:=index J) (p,k)
    cases k with
    | zero =>
      have ne : index J (p,0) ∉ Set.range (index (J+1)) := by
        rintro ⟨⟨q,k⟩,h⟩
        rw [←shift] at h
        exact Nat.succ_ne_zero _ (congrArg Prod.snd (index_injective J h))
      have here : index J (p,0) ∈ Set.range (single J) := ⟨p,rfl⟩
      simp only [tail,layer,if_pos same,if_neg ne,if_pos here,Pi.add_apply,add_zero]
    | succ k =>
      have ne : index J (p,k+1) ∉ Set.range (single J) := by
        rintro ⟨q,h⟩
        exact Nat.succ_ne_zero _ (congrArg Prod.snd (index_injective J h.symm))
      have there : index J (p,k+1) ∈ Set.range (index (J+1)) := ⟨(p,k),(shift J p k).symm⟩
      simp only [tail,layer,if_pos same,if_pos there,if_neg ne,Pi.add_apply,zero_add]
  · have a : n ∉ Set.range (single J) := fun ⟨p,h⟩ => cur ⟨(p,0),h⟩
    have b : n ∉ Set.range (index (J+1)) := fun ⟨⟨p,k⟩,h⟩ => cur ⟨(p,k+1),(shift _ _ _).trans h⟩
    simp only [tail,layer,if_neg cur,if_neg a,if_neg b,Pi.add_apply,add_zero]

theorem tail_zero : tail 0 = ↗vonMangoldt := by
  funext n
  by_cases h : IsPrimePow n
  · obtain ⟨⟨p,k⟩,eq⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n,h⟩
    have mem : n ∈ Set.range (index 0) := ⟨(p,k),congrArg Subtype.val eq⟩
    exact if_pos mem
  · have z := vonMangoldt_eq_zero_iff.mpr h
    simp only [tail,z,Complex.ofReal_zero,ite_self]

private theorem as_prime_sum (J : ℕ) (s : ℂ) :
    LSeries (layer J) s = ∑' p : Nat.Primes, (Real.log (p:ℝ):ℂ) / (p.val:ℂ)^(((J+1:ℕ):ℂ)*s) := by
  let f := LSeries.term (layer J) s
  have inj : Function.Injective (single J) := fun a b h => congrArg Prod.fst (index_injective J h)
  have sup : Function.support f ⊆ Set.range (single J) := by
    intro n hn
    by_contra no
    have h : layer J n = 0 := if_neg no
    exact hn (by simp [f,LSeries.term,h])
  change ∑' n, f n = _
  rw [← inj.tsum_eq sup]
  apply tsum_congr
  intro p
  have mem : single J p ∈ Set.range (single J) := Set.mem_range_self _
  have nz : single J p ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  simp only [f,LSeries.term,if_neg nz,layer,if_pos mem]
  simp only [single,index,zero_add,
    vonMangoldt_apply_pow (Nat.succ_ne_zero _),vonMangoldt_apply_prime p.prop,Nat.cast_pow,
    Complex.natCast_cpow_natCast_mul]

theorem reindex (J : ℕ) (s : ℂ) : LSeries (layer J) s = phi (((J+1:ℕ):ℂ)*s) := by
  rw [as_prime_sum,phi,as_prime_sum]
  simp

private theorem splitSum (J : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (tail J) s = phi (((J+1:ℕ):ℂ)*s) + LSeries (tail (J+1)) s := by
  have bound (k : ℕ) : 1 < ((k+1:ℕ):ℝ)*s.re :=
    hs.trans_le (le_mul_of_one_le_left (by linarith) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
  have x := summable J s (bound J)
  have y := summable (J+1) s (bound _)
  have eq : layer J = tail J - tail (J+1) := eq_sub_of_add_eq (partition J).symm
  have l : LSeriesSummable (layer J) s := eq ▸ x.sub y
  calc
    LSeries (tail J) s = LSeries (layer J + tail (J+1)) s := congrArg (fun a => LSeries a s) (partition J)
    _ = _ := by rw [LSeries_add l y,reindex]

def continued (s : ℂ) := D s - D (2*s) + LSeries (tail 1) (2*s) - LSeries (tail 2) s

theorem agrees (s : ℂ) (hs : 1<s.re) : phi s = continued s := by
  have twice : 1 < (2*s).re := by rw [Complex.mul_re]; norm_num; linarith
  have eq (z : ℂ) (hz : 1<z.re) : LSeries (tail 0) z = D z := by
    rw [tail_zero]; exact LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
  have a := splitSum 0 hs
  have b := splitSum 1 hs
  have c := splitSum 0 twice
  rw [eq _ hs] at a
  rw [eq _ twice] at c
  norm_num only [Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat,one_mul] at a b c
  unfold continued
  linear_combination -a - b + c

theorem zeta_meromorphic : Meromorphic riemannZeta := by
  intro s
  by_cases h : s=0
  · subst s; exact (analyticOn_riemannZeta _ (by simp)).meromorphicAt
  have eq : riemannZeta =ᶠ[𝓝[≠] s] fun z => (completedRiemannZeta₀ z - 1/z - 1/(1-z)) * (Gammaℝ z)⁻¹ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (show s ∈ ({0}:Set ℂ)ᶜ from h))] with z hz
    rw [riemannZeta_def_of_ne_zero hz,completedRiemannZeta_eq,div_eq_mul_inv]
  apply (MeromorphicAt.meromorphicAt_congr eq).mpr
  have a := (differentiable_completedZeta₀.analyticAt s).meromorphicAt
  have b := (differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt
  exact (((a.sub (show MeromorphicAt (fun z : ℂ => 1/z) s by fun_prop)).sub
    (show MeromorphicAt (fun z : ℂ => 1/(1-z)) s by fun_prop)).mul b)

theorem meromorphic {s : ℂ} (h : 1/3<s.re) : MeromorphicAt continued s := by
  have d (w : ℂ) : MeromorphicAt D w := (zeta_meromorphic.deriv w).neg.div (zeta_meromorphic w)
  have doubling : AnalyticAt ℂ (fun z : ℂ => 2*z) s := by fun_prop
  have two : (2*s).re = 2*s.re := by simp
  have a := (holomorphic 1 (2*s) (by push_cast; rw [two]; linarith)).meromorphicAt
  have b := (holomorphic 2 s (by norm_num; exact h)).meromorphicAt
  exact (((d s).sub ((d (2*s)).comp_analyticAt doubling)).add (a.comp_analyticAt doubling)).sub b

#print axioms meromorphic
#print axioms partition
#print axioms agrees
end
end PrimeLayerFormula
