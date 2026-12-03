import OMAReductions.R_oeis_a101406_R1

/-! For x=k^n and N=x(x−1)−1, a Gaussian norm-one element of exact order x modulo every prime factor p of N forces x ≤ p+1. The borderline p=x−1 cannot divide N. The Frobenius lemmas are adapted from the merged proof of A304916.R1.H2. -/

namespace P156Gaussian

abbrev Quad (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

theorem omega_sq (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 2 = -1 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem omega_four (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 4 = 1 := by
  calc
    (QuadraticAlgebra.omega : Quad p) ^ 4 =
        ((QuadraticAlgebra.omega : Quad p) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [omega_sq]; simp

theorem omega_pow_of_mod_four_one (p : ℕ) (hp : p % 4 = 1) :
    (QuadraticAlgebra.omega : Quad p) ^ p = QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 1 := by omega
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 1) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = QuadraticAlgebra.omega := by rw [pow_add, pow_mul, omega_four]; simp

theorem omega_pow_of_mod_four_three (p : ℕ) (hp : p % 4 = 3) :
    (QuadraticAlgebra.omega : Quad p) ^ p = -QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 3 := by omega
  have hthree : (QuadraticAlgebra.omega : Quad p) ^ 3 = -QuadraticAlgebra.omega := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_sq]
    simp
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 3) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = -QuadraticAlgebra.omega := by
      rw [pow_add, pow_mul, omega_four, hthree]
      simp

theorem decompose {p : ℕ} (z : Quad p) :
    z = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega := by
  ext <;> simp

theorem pow_prime {p : ℕ} (hp : p.Prime) (z : Quad p) :
    z ^ p = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * (QuadraticAlgebra.omega : Quad p) ^ p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (Quad p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  calc
    z ^ p = (algebraMap (ZMod p) (Quad p) z.re +
        algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega) ^ p :=
      congrArg (fun w : Quad p => w ^ p) (decompose z)
    _ = _ := by
      rw [add_pow_char, mul_pow]
      simp only [← map_pow, ZMod.pow_card]

theorem pow_prime_of_mod_four_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) : z ^ p = z := by
  rw [pow_prime hp, omega_pow_of_mod_four_one p hmod]
  exact (decompose z).symm

theorem pow_prime_of_mod_four_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) : z ^ p = star z := by
  rw [pow_prime hp, omega_pow_of_mod_four_three p hmod]
  ext <;> simp

theorem mul_star_eq_one {p : ℕ} (z : Quad p) (hz : z.norm = 1) :
    z * star z = 1 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]

theorem norm_one_pow_pred {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 := by
  have hnorm := mul_star_eq_one z hz
  calc
    z ^ (p - 1) = z ^ (p - 1) * (z * star z) := by rw [hnorm, mul_one]
    _ = (z ^ (p - 1) * z) * star z := by rw [mul_assoc]
    _ = z ^ p * star z := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    _ = 1 := by rw [pow_prime_of_mod_four_one hp hmod, hnorm]

theorem norm_one_pow_succ {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p + 1) = 1 := by
  rw [pow_succ, pow_prime_of_mod_four_three hp hmod, mul_comm]
  exact mul_star_eq_one z hz

theorem norm_one_pow_pred_or_pow_succ {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · exact Or.inl (norm_one_pow_pred hp hmod z hz)
  · exact Or.inr (norm_one_pow_succ hp hmod z hz)

theorem norm_one_pow_pred_or_pow_succ_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 :=
  norm_one_pow_pred_or_pow_succ hp (hp.odd_of_ne_two hp2) z hz

end P156Gaussian

namespace SunPrime
open P156Gaussian

private abbrev Pair := ℕ × ℕ
private def value (p : ℕ) (z : Pair) : Quad p := ⟨(z.1 : ZMod p),(z.2 : ZMod p)⟩
private theorem value_one (p : ℕ) : value p (1,0)=1 := by
  ext <;> simp [value,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

private def times (N : ℕ) (z w : Pair) : Pair :=
  ((z.1*w.1 + N - (z.2*w.2)%N)%N, (z.1*w.2 + z.2*w.1)%N)

private theorem cast_mod {p N : ℕ} (h : p ∣ N) (v : ℕ) :
    ((v%N : ℕ) : ZMod p) = (v : ZMod p) := by
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd v h)

private theorem times_spec {p N : ℕ} (h : p ∣ N) (pos : 0 < N) (z w : Pair) :
    value p (times N z w) = value p z * value p w := by
  have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr h
  have fit : (z.2*w.2)%N ≤ z.1*w.1 + N := by
    have := Nat.mod_lt (z.2*w.2) pos
    omega
  ext <;> simp [times,value,cast_mod h,Nat.cast_sub fit,hN] <;> ring

private def power (N : ℕ) (z : Pair) : ℕ → ℕ → Pair
  | 0, _ => (1,0)
  | bits+1, e =>
    if e=0 then (1,0) else
    let h := power N z bits (e/2)
    let s := times N h h
    if e%2=0 then s else times N s z

private theorem power_spec {p N : ℕ} (h : p ∣ N) (pos : 0 < N) (z : Pair) (bits e : ℕ)
    (fit : e < 2^bits) : value p (power N z bits e) = (value p z)^e := by
  induction bits generalizing e with
  | zero =>
    have he : e=0 := by simpa using fit
    subst e
    simp [power,value_one]
  | succ bits ih =>
    by_cases zero : e=0
    · subst e; simp [power,value_one]
    have fit' : e/2 < 2^bits := by rw [Nat.pow_succ] at fit; omega
    rw [power,if_neg zero]
    dsimp only
    split
    · rename_i even
      rw [times_spec h pos,ih _ fit',←pow_add]
      congr 1
      omega
    · rename_i odd
      rw [times_spec h pos,times_spec h pos,ih _ fit',←pow_add,←pow_succ]
      congr 1
      omega

private def verify (k n : ℕ) (z : Pair) : Bool :=
  let x := k^n
  let N := x*(x-1)-1
  let pow := power N z (x.log2+1)
  decide (1 < k ∧ 0 < x ∧ 1 < N ∧ N%2=1 ∧ N<x^2 ∧ N+1=x*(x-1) ∧
    (z.1^2+z.2^2)%N = 1 ∧ pow x = (1,0)) &&
      k.primeFactorsList.all (fun q => ((pow (x/q)).1+N-1).gcd N == 1)

private theorem verified {k n : ℕ} {z : Pair} (ok : verify k n z = true) :
    (k^n*(k^n-1)-1).Prime := by
  let x := k^n
  let N := x*(x-1)-1
  let powerN := power N z (x.log2+1)
  have cert : (decide (1 < k ∧ 0 < x ∧ 1 < N ∧ N%2=1 ∧ N<x^2 ∧ N+1=x*(x-1) ∧
        (z.1^2+z.2^2)%N=1 ∧ powerN x=(1,0)) &&
      k.primeFactorsList.all (fun q => ((powerN (x/q)).1+N-1).gcd N == 1)) = true := ok
  obtain ⟨check,subpowers⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨hk,hx,hN,odd,size,shape,norm,large⟩ := of_decide_eq_true check
  change N.Prime
  by_contra composite
  let p := N.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ N := Nat.minFac_dvd N
  have p2 : p ≠ 2 := by intro he; rw [he] at pd; have := Nat.mod_eq_zero_of_dvd pd; omega
  let w := value p z
  have normal : w.norm=1 := by
    have vv := congrArg (fun i : ℕ => (i : ZMod p)) norm
    rw [cast_mod pd] at vv
    simpa [w,value,QuadraticAlgebra.norm_def,pow_two] using vv
  have powers (a : ℕ) (ha : a ≤ x) : value p (powerN a) = w^a :=
    power_spec pd (by omega) z _ a (ha.trans_lt (Nat.lt_log2_self (n:=x)))
  have top : w^x=1 := by rw [←powers x le_rfl,large,value_one]
  have order : orderOf w = x := by
    apply orderOf_eq_of_pow_and_pow_div_prime hx top
    intro q hq divq bad
    have mem := (Nat.mem_primeFactorsList (by omega : k ≠ 0)).mpr ⟨hq,hq.dvd_of_dvd_pow divq⟩
    have hg : (((powerN (x/q)).1+N-1).gcd N)=1 := by
      exact beq_iff_eq.mp (List.all_eq_true.mp subpowers q mem)
    have h := powers (x/q) (Nat.div_le_self _ _)
    rw [bad] at h
    have one : (((powerN (x/q)).1 : ℕ) : ZMod p) = 1 :=
      congrArg QuadraticAlgebra.re h
    have hdiv : p ∣ ((powerN (x/q)).1+N-1) := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,one,(ZMod.natCast_eq_zero_iff ..).mpr pd]
      simp
    have := Nat.dvd_gcd hdiv pd
    rw [hg] at this
    exact pp.ne_one (Nat.dvd_one.mp this)
  have lower : x ≤ p+1 := by
    rcases norm_one_pow_pred_or_pow_succ_of_ne_two pp p2 w normal with a|a
    · have h := orderOf_dvd_of_pow_eq_one a
      rw [order] at h
      have := Nat.le_of_dvd (by have := pp.two_le; omega : 0 < p-1) h
      omega
    · have h := orderOf_dvd_of_pow_eq_one a
      rw [order] at h
      exact Nat.le_of_dvd (by omega) h
  have sq : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) composite
  have lt : p < x := by
    by_contra! rev
    exact (not_lt_of_ge (Nat.pow_le_pow_left rev 2)) (sq.trans_lt size)
  have baseEq : x-1=p := by omega
  have suc : p ∣ N+1 := by rw [shape,baseEq]; exact dvd_mul_left _ _
  have := Nat.dvd_sub suc pd
  simp at this
  exact pp.ne_one this

end SunPrime

namespace SunPrime
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case1 : ∃ k : ℕ, (k^1*(k^1-1)-1).Prime := ⟨4,verified (z:=(0x0,0xa)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case2 : ∃ k : ℕ, (k^2*(k^2-1)-1).Prime := ⟨2,verified (z:=(0x0,0xa)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case3 : ∃ k : ℕ, (k^3*(k^3-1)-1).Prime := ⟨6,verified (z:=(0x2a1f,0x243)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case4 : ∃ k : ℕ, (k^4*(k^4-1)-1).Prime := ⟨2,verified (z:=(0x94,0x12)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case5 : ∃ k : ℕ, (k^5*(k^5-1)-1).Prime := ⟨2,verified (z:=(0x43,0x228)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case6 : ∃ k : ℕ, (k^6*(k^6-1)-1).Prime := ⟨3,verified (z:=(0x862a,0x39d9)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case7 : ∃ k : ℕ, (k^7*(k^7-1)-1).Prime := ⟨49,verified (z:=(0x429b7b83e132c6f84aa,0x4acf5c98daac38ba3917)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case8 : ∃ k : ℕ, (k^8*(k^8-1)-1).Prime := ⟨19,verified (z:=(0xdb4f827d84fdcd84,0x1cd55e9206a0244c4)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case9 : ∃ k : ℕ, (k^9*(k^9-1)-1).Prime := ⟨2,verified (z:=(0x3023c,0x12402)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case10 : ∃ k : ℕ, (k^10*(k^10-1)-1).Prime := ⟨2,verified (z:=(0x3b025,0x58009)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case11 : ∃ k : ℕ, (k^11*(k^11-1)-1).Prime := ⟨45,verified (z:=(0xa29baf754460795a6c4810a1c59da1,0xa88403000369b7ae24c1d132d96686)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case12 : ∃ k : ℕ, (k^12*(k^12-1)-1).Prime := ⟨7,verified (z:=(0x74972d76cb6ac815,0xdac3da2ba45ab90f)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case13 : ∃ k : ℕ, (k^13*(k^13-1)-1).Prime := ⟨41,verified (z:=(0x3055203e28f0689cff703cadfee6f4fdc59,0x20f10d79ee9691ffcee398148c3deabfa44)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case14 : ∃ k : ℕ, (k^14*(k^14-1)-1).Prime := ⟨7,verified (z:=(0x429b7b83e132c6f84aa,0x4acf5c98daac38ba3917)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case15 : ∃ k : ℕ, (k^15*(k^15-1)-1).Prime := ⟨5,verified (z:=(0x6ded628cd14d98a31,0x293c90ceddce52714d)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case16 : ∃ k : ℕ, (k^16*(k^16-1)-1).Prime := ⟨5,verified (z:=(0x1577c317e4b97e58131,0x4d255675e2c572bda49)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case17 : ∃ k : ℕ, (k^17*(k^17-1)-1).Prime := ⟨44,verified (z:=(0x141df52b6b78f304dec10c80dd269dcc2347a88ef84a4eb,0xf2830c6303ebd532977cc5ec20c9eae548234739485d31)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case18 : ∃ k : ℕ, (k^18*(k^18-1)-1).Prime := ⟨2,verified (z:=(0x34a872ce3,0xb83a0652)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case19 : ∃ k : ℕ, (k^19*(k^19-1)-1).Prime := ⟨4,verified (z:=(0x34cf4692988e8f5e709,0x82052e1225748e2b264)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case20 : ∃ k : ℕ, (k^20*(k^20-1)-1).Prime := ⟨3,verified (z:=(0xdbd5eb3cad01c4a,0xa50b46061923cd5a)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case21 : ∃ k : ℕ, (k^21*(k^21-1)-1).Prime := ⟨84,verified (z:=(0x55fc1f209a53352903d65dc30c04f1de8c549d54b71cf24037ff78aadbc11f319f1,0x8d61392afe0ba0311da8061c27ff9f78ebd5731bfd20f61290fb0ef2fc8595cddad)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case22 : ∃ k : ℕ, (k^22*(k^22-1)-1).Prime := ⟨62,verified (z:=(0x137acea87ef3ac24b3f131a241eabc9a23ff32e6c0c299bb43aa98156b1e2501b1,0x38c74d8c2256457b6171deb79cf570325a5d5e5f31caf7c9e3c0f08c9725f46f4b)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case23 : ∃ k : ℕ, (k^23*(k^23-1)-1).Prime := ⟨128,verified (z:=(0x3a8a39fe0a5ef3cdb3ee7861d58ec272dcc288d79d42624eac74228b9cd3769e923be41e2e6ce356,0x9b055a5f6f1dd0e1bed8ea665a8e33f0d7ec827f6063d83cf44b2d239fd9404e990a6562b72a1f3c)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case24 : ∃ k : ℕ, (k^24*(k^24-1)-1).Prime := ⟨5,verified (z:=(0x7ac5e4c7ce57d061699ed09c37d8,0x2c9c10fa1056565233cdbb5d6b94)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case25 : ∃ k : ℕ, (k^25*(k^25-1)-1).Prime := ⟨4,verified (z:=(0x4ec8dbccf2d7992691c729745,0x6934c87c3bebdd9659789fc52)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case26 : ∃ k : ℕ, (k^26*(k^26-1)-1).Prime := ⟨90,verified (z:=(0x249c83f0f3d17c1c704d4c548eabe6da5424bed08708260beba3ed6868367d457b04a10f6457be6b76882,0xff9a213089f9f23c39ecb48b779650310ee7abfe05cfd02019dd8f12cbdcf67ab847fb0fcbedb6bf3edd)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case27 : ∃ k : ℕ, (k^27*(k^27-1)-1).Prime := ⟨16,verified (z:=(0x676eb79ec8b950ac58605ab6d0be5c8fc3b85068e433ce0567095e,0xce66680a04eb1553c413ba0cfbe83034d8e039bdc9af5c4fc76a51)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case28 : ∃ k : ℕ, (k^28*(k^28-1)-1).Prime := ⟨37,verified (z:=(0x4fed7ab310399651cb8beaa5b4eda5e973d2e08124d880cb510d32dcc695a6e5f82c57c18,0x9992f6357ad595dfa64e75763ca19629ad8b8254b14bcc0c5300045c916addb6c6b56734)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case29 : ∃ k : ℕ, (k^29*(k^29-1)-1).Prime := ⟨244,verified (z:=(0xdf736e63340f7d1752a97f6b8f70114f092162d56a20f626a713298833d51b6f82d0860d0c8ae71d2a68d180c0400c61807407e75b40eb7306a,0x69b134c4d56db95f1c9382c548e87b4d3428aa1f4e6846932bdcabf9a79d55391859e05a8688d3fc9616382c8c27c045322abe49cfdce5eb5ad)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case30 : ∃ k : ℕ, (k^30*(k^30-1)-1).Prime := ⟨11,verified (z:=(0x746f21467303a69fd253b34e81c19d5cf7c3a540b7077570fcd6,0x6bfa6f1b2e877cbd4867c00817cdf1e4e2337b847d9b84c07043)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case31 : ∃ k : ℕ, (k^31*(k^31-1)-1).Prime := ⟨544,verified (z:=(0x8f9c6fdab674173c21bbc72cf3bcf76adc3b74b2a23ca9d541e6bb735c7d93c9c58a6d56ade4d701d9e93e623ff8dfed8b0036f67d76c31b33fb16a1597e58a97abd8bf2a6b46,0x74d4f51e9d034680b4223a23770fb175123934706bdcc552f5d02594ed254a5abe9aa14321de485f1fbc8aff11745364e2acf2754dd781b2d45d3f2404ed90dfe307c596a64f5)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case32 : ∃ k : ℕ, (k^32*(k^32-1)-1).Prime := ⟨15,verified (z:=(0x170b20bb17613a5b66177f3f2bb0d745ec80cfe108632422308ab9e4c77a692,0x365537e0a13231c15ae1fd79028aa470e5bf8965289f1724e2cc748c8b93705)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case33 : ∃ k : ℕ, (k^33*(k^33-1)-1).Prime := ⟨322,verified (z:=(0x3903969113732f75add324bc64924b0520aeb1c476cfacf61fca8c467765eeeabb0d69f62258edb7c0f30a41e5bd5e06ba781e6b117527528f4be903b26da2f4fcc0cf61b0,0x2f4f3ac75ac1b1917f234e486622688d37bd7d2ecd5cd5ac9deae193f2a30328368a6bd50d2f59da209075cba364ec7d62e26372ee0992399a3e0b528a67b62da4fd60c430)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case34 : ∃ k : ℕ, (k^34*(k^34-1)-1).Prime := ⟨72,verified (z:=(0x261384aac8a756eaa11d3ac62eb6fa05654b0f5dd6ee0db55739cc5f458fd1e33c2c388492f1af876700e1e6c6a294ffb06d6f236,0x9abd18ac4ca1882c590134e126fe09e8a3ca85828239b024954645d42b77dec118954e773ad3a8af969d5c99f8fb2b2e49ae21927)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case35 : ∃ k : ℕ, (k^35*(k^35-1)-1).Prime := ⟨81,verified (z:=(0xa2aa2de3199a0deb199ae1126d96cebf170d2d8774bd859fd3cbbe6150ee74e7e5c5b192200e77ff0fd96e65c8438fe312b580f792238e2,0x4fe2506c79c1c3eeaa32838f73b78ae836e2404b3590051e595444963686b0f25776da76710e4562690e495082e94a68143d370b8c0224a)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case36 : ∃ k : ℕ, (k^36*(k^36-1)-1).Prime := ⟨3,verified (z:=(0x414e22146df50e891f75ab8f9b712,0x1391e67d0bf6efe5c892e04c7c619)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case37 : ∃ k : ℕ, (k^37*(k^37-1)-1).Prime := ⟨242,verified (z:=(0xf8c156545490bee61927a6ffd730f8e1eda3751596993248116a1ff310961be17491562a7afeef3ee202c0273618fc69d977f4321f6b6a1a611d02969c5f3f7290499e66b79bbd03ef,0x29759a574c75e63bb688fa31126856166f54a7d39f9bc344de5ccaafd25dfbdac2e0cb9b2250859900204ccee47bc3d6a0b1e59d502c73d4fa3094a232f98e912699b975161d55fc638)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case38 : ∃ k : ℕ, (k^38*(k^38-1)-1).Prime := ⟨2,verified (z:=(0x34cf4692988e8f5e709,0x82052e1225748e2b264)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case39 : ∃ k : ℕ, (k^39*(k^39-1)-1).Prime := ⟨126,verified (z:=(0xbeb471bffaec2bc5af420636609c4f82e50a72b91e8bc869932be89506c46283c9678dd9252d6e35169deacf338ea99dc3aa1595e027ceb6c86f6551700b093726ebe368,0x3abba55c6c25e5789672141d522c17f45d293620cc62f4b3268565a7410d5d7bc3da54616566f1bd48b663d12cc402791359c91a7a3c78b341155daa084e52d32623de53)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case40 : ∃ k : ℕ, (k^40*(k^40-1)-1).Prime := ⟨64,verified (z:=(0xc42d359306d506355a52de0dfab130ecca7d3559a7eafd26699c19fb0cadddff6fa046290afaa1b5694d37ebc107eb246122ba680214b76d16416177,0x7dd11ed9ac0e56ca65a02ab9e8c6832be6df07704039f22b333e70ad29e1ecfdcb60ac4bcda16b66f89cb17f80ebe4f54f7950ff108c5729a06f2b9b)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case41 : ∃ k : ℕ, (k^41*(k^41-1)-1).Prime := ⟨152,verified (z:=(0x3dce1563ee31329e6a74d5b39e36578afeb4f0d34fedfd468a1f54a00c83d61acd7a1556faeca69d3799d018a0826057971a91993b90f8db0d195fbf7c5b08a62c9d74aa4d51dec173020,0x3bc7268c61b93bbe2d3a973b194bb4fadc348803345d6d277b9d839192814634163ca353525c703594dd777d7389595bac25a0388f5a4ed98b81b12396a5a0ea53be649bf858a6814a426)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case42 : ∃ k : ℕ, (k^42*(k^42-1)-1).Prime := ⟨11,verified (z:=(0x1291998996e0c5223d5e439f7f5e31a2606f259f74138cabc23324dae321085e89b10fff0,0x1ef48bad8721c0b48d5900d16214241d799da393cfd18c7d7d555cf9cd3646ef7cf74be26)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case43 : ∃ k : ℕ, (k^43*(k^43-1)-1).Prime := ⟨78,verified (z:=(0x70fb53c79daabb856b0d87c7fbaf0e995ac1b08391c26bea82c3335584150a996aa8b4cdf0d6a7c85e08721efda536f6272de373ed6b6024af5a482be6a31fff22259ae,0x1431e7ac2e6dd8c2ae56d30ddaf99bd281ca5cc8e37a6e284ba16280faf1028108282dce51a0f58cf9a98c3c2c970e9cbadc2bb8790430d78b9bebc12c69cad9d7411143)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case44 : ∃ k : ℕ, (k^44*(k^44-1)-1).Prime := ⟨26,verified (z:=(0x1deba3b2e00e065a40fb4c3b88ab1d50bdc1ca502f5df6c6a8a48539e38862efac1f673983646c09c7b01973d110c2a62c600795,0x1d299355311ea67f71e83aa7ec2ad018457342a3fffc27cae889bb5a397924bfd8710c66b891d3f561ba7944ef7fc3162797a12a)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case45 : ∃ k : ℕ, (k^45*(k^45-1)-1).Prime := ⟨2,verified (z:=(0x39ebb0e4d92a5f90790a6e5,0x28dc3bf44df13a0f65c28a9)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case46 : ∃ k : ℕ, (k^46*(k^46-1)-1).Prime := ⟨13,verified (z:=(0x11364912ec504646d2ed92c5ce8c12a1264584bba2ba4710e6add864bb1573f9899c7ea11077c766c088d1,0x24d248eb82e9884ee904636023c3cf90ffbb357cf42faf452ae680b7a470d5e22d96bbdb5c9b5eb0c6637)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case47 : ∃ k : ℕ, (k^47*(k^47-1)-1).Prime := ⟨14,verified (z:=(0xc294facc29a6480bba32bb0bf4e501dcf1f5e09d83261c103b2cac527ecc12a5f03b038b1d43f2a9fcfc4cb3b,0x79443c35581d0d6ed406e4fbbebe1926f99636920f24011bbbb224840d30879a3152de4924384dcd92d4fd3c1)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case48 : ∃ k : ℕ, (k^48*(k^48-1)-1).Prime := ⟨26,verified (z:=(0x57235d499001813ad31b324509e49e19e3b37933afd331632f0ecba21c386d0dfaf973f4db5153febfdf813828c87c9485cba0b482b68bd0f,0x45cf1f3ca9b04fea620bc6718ac9f4d4068069690b83886bd5160c8daa3e307ba31a9a751053168d71539109c2fb9988a4e72fb1d4edafb96)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case49 : ∃ k : ℕ, (k^49*(k^49-1)-1).Prime := ⟨140,verified (z:=(0x549b96610a2b8e90ad95672c3b88cc01c3e071aea73e5c33bb19872641007e5de06328d3ca9a5893adbd04339a2ad90ac3087d6ed278976c90ce336a6c86fe19a09f89f70ba04a80034c1b494a81e9c217e24618135019b,0x1d000819d0f36dc7118aa4c3534c964de92128bba8e4fd760d8cf59a0edeb527cbc1d15422730b58d36e36e4e846987a10a27345371fbf0709aa4978fa1312505607ef7300da1fe6b98c4f6767e55443c99abaf1709ccab)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case50 : ∃ k : ℕ, (k^50*(k^50-1)-1).Prime := ⟨2,verified (z:=(0x4ec8dbccf2d7992691c729745,0x6934c87c3bebdd9659789fc52)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case51 : ∃ k : ℕ, (k^51*(k^51-1)-1).Prime := ⟨24,verified (z:=(0x8c0f0ff483ac37d059e4d3e8a9cb7d5da240d2378a35fc832d3c38c178e078296c2d3fe5bfed94efcb40374a73e9bcee8a4028c384ff783f58367,0x64b14a548af4333d91a231710d2b370da9e498aeb7a219a1b7c8a6020586a9ea562a259cecef4de0749b1f625ee09d63c3aa115c5491247d540ae)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case52 : ∃ k : ℕ, (k^52*(k^52-1)-1).Prime := ⟨16,verified (z:=(0x61d7cab22409a97b09917908184128649e2538b0879f2080cd20bee35fff3086e606612ad9241cc77d344f0acac35a55a1606c89,0x490ec0570cb1f2c2fe128ed8a90f3e87d624e0dd066914fc415fd6f8560d723cec39bd7779a8d07fb7abf0f76e402d0309ada512)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case53 : ∃ k : ℕ, (k^53*(k^53-1)-1).Prime := ⟨157,verified (z:=(0x121d9d10818e282d0535bd002cb1ad175675f6c07927d74055b949372167da0e06e956d9192df3c57b66101b526ef9dd2dfec23e28e191c9db836328fb95dfbdf0996b50a788b9172508ab71f5dac1aba601702d5ac0354ab298f1a77dd697388d,0x254dda0761951c2786681d7ebd09850ce2956073b9053f289a8befeba8f5116c609757d14028d7398fe01f8d93529c35f3adfb4f0d08f9f9deb53de5f22a9bdb877ce986c4be506a2a49cbf7c61e2954d2c7f5ea0c70371e9259bc2ca38ec926fa)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case54 : ∃ k : ℕ, (k^54*(k^54-1)-1).Prime := ⟨4,verified (z:=(0x676eb79ec8b950ac58605ab6d0be5c8fc3b85068e433ce0567095e,0xce66680a04eb1553c413ba0cfbe83034d8e039bdc9af5c4fc76a51)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case55 : ∃ k : ℕ, (k^55*(k^55-1)-1).Prime := ⟨49,verified (z:=(0x19b77ff23e2a1ce8f80108d10128791649d0b8ca10c5400113faa9f6bbc52b235f3d9d1e155ceac4827ce79f6c2a0d1d38128b263587225442272fb6c1a8388a7b0d7b3416958ca96126e606e17,0x1f54f2a28a3f58f476dd399c7694c03020a9cbf4400d4582be34d5c1c8d309d97a43787b97e67f020a222f9601188498ac2abf1984398e777b0d47b2203308a29db20f9b77444d87794d895c354)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case56 : ∃ k : ℕ, (k^56*(k^56-1)-1).Prime := ⟨13,verified (z:=(0x31ab525c8cfefe49e51fee04fa00f311e43bf8ea52c337356f93a95576581b6cd32bbae429c840d1e9d8d14bbc218799313a68f,0x2931933fb4bef527c2ac7175c859a8fecfa5ed826646f615e0a15b4274ee6673ca6eb5a69d73a928fda43e9b34f5144eba9a38a5)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case57 : ∃ k : ℕ, (k^57*(k^57-1)-1).Prime := ⟨2,verified (z:=(0x1394b83647f5ea7ccb23edd57a7ce,0xb9af0bd53f80dd7b767f6c3b8f84)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case58 : ∃ k : ℕ, (k^58*(k^58-1)-1).Prime := ⟨123,verified (z:=(0x155f8a71672d4d8dd29679ecd8f2afaf797c587e105bf881103fbc5d5f8f0b6413e93c94837fc28025d7f007b5b7d05bf32b373b151428251cb7816b3e5d299696cbfdca55e519c075050030c012c42a71bc6ee9a38297793f315ea77c49c1bed4e9820344,0x20904c62a4545d13e8605fe8cdd8818362118fc484e4e9b33a1ed4095b68e2d5301d4b3003d62be9a9bf5b39b69f9037439767896718efa7a7883022fd9862518669003c00b9b986d9fe522d99914b48cedc569ce2ed42c6ad325486c8e9df60bdad66218c)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case59 : ∃ k : ℕ, (k^59*(k^59-1)-1).Prime := ⟨64,verified (z:=(0x8450e253674bf4980011bfb6cb3f37e028c51e2727526fc43f054936db407ca2198cd08a4ce7952045599f0066119eac7d0efed2ed232e7161535ee94ebc153a8403f7405945408a46873a5071762b62dfebb3152db67e5c5,0x53c0f900b1e32164366694ef612bfd568a1c7f379b73b05ed358ffa0bc856b805fa3a0ca316dfa2e7c7d20c112610f6361bedd52817b0a2b2888440d592ed739219ee3ecb1c7e42933bef7c7eeee1531af74ad1649d6d2b4)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case60 : ∃ k : ℕ, (k^60*(k^60-1)-1).Prime := ⟨16,verified (z:=(0xc42d359306d506355a52de0dfab130ecca7d3559a7eafd26699c19fb0cadddff6fa046290afaa1b5694d37ebc107eb246122ba680214b76d16416177,0x7dd11ed9ac0e56ca65a02ab9e8c6832be6df07704039f22b333e70ad29e1ecfdcb60ac4bcda16b66f89cb17f80ebe4f54f7950ff108c5729a06f2b9b)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case61 : ∃ k : ℕ, (k^61*(k^61-1)-1).Prime := ⟨61,verified (z:=(0x16650f4653b077a7efdec048147e9372ae571f8df553ecbbfa19f44b6ed7d4a952a930a06901c472f4c331c126db8faa568418bff02c34de315d9f4725d569d51d89d561be1a02680a5696ecdf6b0cbb87df069dba61bec19b655,0xabb530f7ca251c3c92d584bd02660220f50eb8151f4d8ffe80f5a9165e37161554014d27962f5a0c93c66ff2c9e67590fc8cd9e0432bc01e96278c69bf9db0f19d506480ea95f913f1136bb59f27d77678055c14bd5fd906caf27)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case62 : ∃ k : ℕ, (k^62*(k^62-1)-1).Prime := ⟨206,verified (z:=(0x1a5ded62582d38d414b6af06fa04b8d078ea28fa52292c6a18ca5fe7addb6c1c3c51f2e55a528f6af05fecb8b9e4aed43184a4cf8002855fef673e618ec8ec0af347535c3d483e1060c8be3ed6d5cbb9ffdbdd5f446fa889ae941f78814af2ff25124bc3c98e71aa20a839e2aa4daa246ffca6973d0ca6c,0x141b620cd609cee548a9996b4334223a468b580e2fd3ea4f0865dead41de21c284980003f3bf7e7e42999129f7fa7a6c80ea76f20e1352cac26eaa5bc1fefe3ffa022ab9a681d31351cea387fe4e9c6254c07bfe40b3ad6ac7a294f6e1b4ed0b5363c20c379b772b86546f6375d43428926a4cdfc1883d0)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case63 : ∃ k : ℕ, (k^63*(k^63-1)-1).Prime := ⟨6,verified (z:=(0x212411621dc6165fd7bd4efaae58efb3dae813cd6bdb91ca817e20d1393ca12214a70344607970126c,0x2c4b05d61daf71406b7017a4c83ad5dc79d987acaa93988c00d578b93c9035967195e05bae523d3074)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case64 : ∃ k : ℕ, (k^64*(k^64-1)-1).Prime := ⟨76,verified (z:=(0x9e6af2e1e75e170e12e95a5c88630c4fd92063039e249f50b0f318bcfe821ee35ff510f8211260787edd9d2a942cf2a65feadff1c8c574b304ce730ea42761d1f8d1764c54287a58454176f437fd1073dfd603fc4fa8ce9f669e62131878846f7db202a8,0x751397364be5161f767f5fd6695ce51c55e487819e5940fe817ec41c4f660093b4b1290e621c068f38a76c39425ee4d003727c745fe5db2d6c3793ec7290566631df6538d06cc70664fd01702846d6a1ce8405f2788695df274f9c597279e9661f482aa8)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case65 : ∃ k : ℕ, (k^65*(k^65-1)-1).Prime := ⟨412,verified (z:=(0x45b449ef804e4e870854131d1f9d765ef01a311a9f8aa81f016be803f6279b535af5df6faa944256917b2cdc19462ce36b280e4a1f6b7c30925f319d33da74974d94bd6e3f563243b22d997a03ce64f0fdd2d2d58dab0d5ea68f2ad4159a2599ff2cab9d19f8aaf2637f2553803f4a009eea4f95e0051114e25d24f364c0a110716c6b1a2bd3630c8a518b33f8,0x7dfe902d71bb0df437ac778d38249767b00e0777129140b2d836ce9a43d74646fbaa5f0e1cdc01d0509527c4ca5db3a202c0a4a0157d8547768a47850ebd0a291d4e295f1bf80c22e867124833ae561c76a73ee7fadb8983771774b626eb6f0242bfc9ed0c7a612c23398d89e8544a51408b52de2d1c02079a29ecedb84fa1b475c8152117ef1d51872e8ee789)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case66 : ∃ k : ℕ, (k^66*(k^66-1)-1).Prime := ⟨31,verified (z:=(0x2ce444c79490bc865653782d60ddd567e963f4b72761d1225b7f60d7446c03421f3dd3eb7360faef42e04e08ecd3020f6339922a715bee512f21f6fcc9fce60ce2fdec21adc8a8b7a93e44fcd40803923c45,0x865d74afd60fb6f4683980d2b283b0a32142b5157c96562f11cf9981498f664024e715012a3c6b3406389035cac84651d4c5520351e87e7cc993e22fb7a9b031ca70b2b3e593909b6b0ca0be6eaf2f071c2)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case67 : ∃ k : ℕ, (k^67*(k^67-1)-1).Prime := ⟨84,verified (z:=(0x15cad69bd07f287281ee7773fc5ba38a2cf203f48a54d9f3940c6e60913ed09331a2e4f8f06254467e688571e59bffbff648c9dcfc2e6a073dd084deb6c3e5dadbce5b5b80bacdd43d6433daedb28cf6ff51577397748a5f8f126a0b47e55fd02a5a8cb45585c46f8538d9a,0x84bad04fa41f317a1fc12aadf804dfad4e42d867920ae99e663ae13017d5ebeb1fedeb7bc2ebd897bc6fa6bb4510d769ad4846b4cee38018213c4403daabc00485b0aa12e7cfeafaf2f1f422152c43254cc9710d3d386ac84ab228658a5212f153967e88a220942aadc75b)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case68 : ∃ k : ℕ, (k^68*(k^68-1)-1).Prime := ⟨23,verified (z:=(0x904b98eeaa2e2316b86b290f8e158fc0806829a614258cd5884653adf5b283003a558251cd395d51f181a75ecc2cc11816f8af82da710f6f6c13b02068168763b5c7d849a8b44e63eda0e7f025,0x3f65a51206f0ebd6e35fd4a5860f3e9aecb72d58b782d70aa2a586e9dc1b6419f380903f30e47b1acbb690ace8e1687157b5641879930698ce20339e10c27ca0b72e2f5cbf29f1baceb2f72b38)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case69 : ∃ k : ℕ, (k^69*(k^69-1)-1).Prime := ⟨24,verified (z:=(0x52278d01662446e8a7753ed7b5c3dabf9a51f251a04d9baaddacd7e30245b41010c599e96bbed6de6faa946a72d56e72b7be6dba38eb3dea738e386206cbfba6fc2f86a60cdd4a622f62e4b477a3d6,0x8b56337e3c2ffeb15ce770d7d19a8283bbff76f63c15a81bd820fcf9d36c4953bfee7c4377cf043729390261802b7cef2942aa1941ae77788d23cdf71c5d853b1409a916526820bb2afff0f9f1a66f)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case70 : ∃ k : ℕ, (k^70*(k^70-1)-1).Prime := ⟨9,verified (z:=(0xa2aa2de3199a0deb199ae1126d96cebf170d2d8774bd859fd3cbbe6150ee74e7e5c5b192200e77ff0fd96e65c8438fe312b580f792238e2,0x4fe2506c79c1c3eeaa32838f73b78ae836e2404b3590051e595444963686b0f25776da76710e4562690e495082e94a68143d370b8c0224a)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case71 : ∃ k : ℕ, (k^71*(k^71-1)-1).Prime := ⟨600,verified (z:=(0x40bec5e206b7cb011ece428e4eae01922135ae0f7b21af068ec66ada607406f5d6f72baba00b4992c48643ac62f77e8aa504710491c1ad89eb550051dff6c660d5bb44f52f214d9df27baa39a704a5fd6d7778487fb599deac7a6334ca5fc0ce62ebf4a65527f9146a95add71981627caf03d7761e8a630282ca499e0dea3b482cf9aa668f54378afdb09603da70e0846ca52825cc5d0278ee4ebbd3e62faa7281415e3f,0x409e1587f56bbe73843067a68c41813ffb2b46868cb27f5d7b83ec9f27c73008a2a0c61065298b4ca272679f7c6381f3329fe86c7b4ac174b3b9940668fba49eeacf9fdf527de6f9d9bec650ba6075d4b1e5643f141f273bd6f97d900d0c5396e1495739b2c6f00b4a5a80165632c5dad3ed5cb68925e405c5edc62886705a38ed29df89dddfc0bc4cb65dcb00eed1d08e7995b68a1957a1cef2ff828e935df8007a26e3)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case72 : ∃ k : ℕ, (k^72*(k^72-1)-1).Prime := ⟨26,verified (z:=(0x2b2a3e21aaa46f409a47801e76ea1019c39a7010e22c3f30b6defbfad563d8590d4e34e2064f06f354c4a3c683cd922eb50804aa124b433cf45f802c5d21f1c59eb6ae8e2f1e085c00db6c05cc21378493900d460,0x46922e544da103a31b450fb2c3d19725d5bcae1422acc2b5d31ca4869edfe918d38ca8cc108badf663b3874c19dc5d6785c9653059726fe2f59e4c50ce06efe35a1f3abebc151967724bc71f3af4efe21bd9b1aa4)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case73 : ∃ k : ℕ, (k^73*(k^73-1)-1).Prime := ⟨422,verified (z:=(0x10f1b4c39147774e8ede10be343e369c7dccf4908278c758992b09ed145a3932e43579078284cb3c628f0d6a76c2bb8962c6a560861053a5ca3b4b4e226d8a93886cd7f594f4e906bcbb32b93d58fd19e5c59c5e559263a72cde7789fb42d907eaa26f6a3c7a6a0e9a7e05b9863d765813bee234de99197d50c60fb4097e585bc169a7a50678bbc6a286faebd8a315937a212c8e6b9b4fa3c72672fb989c30,0x941b9ae21c2a25f595fdb03009920089a898a877b2368af99f6c4a9729b13e34e49f36232063cbbacafb497e5a0471176db03d8962b04921d26bf014f7cf72e64f3d005b284807da512ff21f795d5d867063bcd4c158428228e513adc263fd0cbd91defbcf8797baee15c38634d1c6b9604c5e768cb6a901a61a731d261ffbb61f69503741471ffd68786dec4ed07271a0ac65ce904e94259f7ad511ca55af)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case74 : ∃ k : ℕ, (k^74*(k^74-1)-1).Prime := ⟨227,verified (z:=(0x2d50d6df77c75cb94cf41be702e9789ed63ec323196728bf5877889652e411cf07ac1d21b41c17ae4386e721aeb920646e1a8fb15466a193509e4934c7fcf88ed8d898ca8f415cc8d14cc34b0fd8d4452e5f7451beaf6e6bd84b29a35067a981a93a78094210360c1f86aa4be5b4f2ae54a41c618ea01a58be8877cd0049ea98f3629570fa47f52d0f97c3d3793e9943cf,0x10f7b89f41539c959ba0062b51bbc9ab501cd802ce50b1331a3950ba0beb3feb460a4e8b25833e17b6a49414da90b00ee575d1fd65ce4bf2be5657fa7c905a89f0b3aa04d6fdd022ace7281c2411dea6e25283fe7f15c4538627db319c492cf28e6abc456a990b070424b568ebc9d1f3efd98610c912ff4c9972cf38ea626f6985c0556a0abf905fe6a944829976fc4131)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case75 : ∃ k : ℕ, (k^75*(k^75-1)-1).Prime := ⟨8,verified (z:=(0x9b25dc682b46e002e6749ab8b4380b4cc4b70527d929f666e74ff83e2a386a483e247806aa83b7d8b98e70d2fe009b576dac0a1f280fa99e,0x9be2b67b87d33d4554edb431e6457208ee06bf813c7928fe5f31484702fb07c6ae361a46ef6ce14d9b7d499325ef7af3860dc683b582a55d)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case76 : ∃ k : ℕ, (k^76*(k^76-1)-1).Prime := ⟨287,verified (z:=(0x51e7f6e94904bdd0fa412cf75961c7586a33426e44a2ca19855ef1f729cc03e4a6233077ffc10b825295cff4480913ad38b791b51ba704b740f98299b41c2212b21b5b64abc790e6e8e181cd067476d80fc00b60915ead74a8dfc3fc4e0557dbed54bfde8bf2ee6801f1e34bcf5bc2b6ee77f6feaa1d008dbf4860b7adbe4b9fdb5bcb363525b5ca7cb54739ee23b32d7fab4f2e9ebcdd0851d0a9,0x10a6a6c88b773911df15c4316b4d38c1784ea768742806cfaf61ddcf5902c80a93ca7be680c2cee0db05869e1c2c399b11d4ff9bdfaa20f526bc3eab0165214af9b09698a061ed77272e3b1c8f2177dc05615256d6be72f1aa861fd393a3f59b000263fe4603b6f782677d3e6014780775697e21306ff018b8b738e0bc10593e9440b6a35f01075d0401e136c9f4e9221417849cdb96692dce336cf)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case77 : ∃ k : ℕ, (k^77*(k^77-1)-1).Prime := ⟨70,verified (z:=(0xdfb928a0b962f764766a02b5a6728765b375dbf37c241de2c691d5257f90865dc0db8b7d9c5cc41f4c39f180e97ad56488e6ffaa86ffd3cb970cd166338cb8f0c01893b675defbff92668648b37c88c4de209783e55ce871c0b06acae1b51349b2fa1ffa1ae337ac0587a4b2442363fffd020b94b2c1,0xa63fb287ac6d485420e4d4a5c3b0a45d6188e7f7c4afb18509f1b63a5f08cb38f250021fa936b532f833877161731b1800d43734e6cef0fbe944a86c2372f036a0edd0ed5da7a94bae6ef9f25beeec96b5bb1986fe814b8c4db44d9c130e043ef0bb30b19a819363b41afd00f0d6b0c8b1ab55dc2b74)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case78 : ∃ k : ℕ, (k^78*(k^78-1)-1).Prime := ⟨180,verified (z:=(0x11d2898068c806bba16ab722ea3db162b8402793b653b95a633e68953c3a4dd8a0e6ab05a9665bd41b03f0d1c8e87fdeb54aa39523d7972f993f487848b3e2f9f72485e8f1cefdd41b377dc624b12d984020e590198371b8002600c370f188834ddd0339f9b32913da5ed7b0f033b75cefac1422898145fbb86b5e1f48ab5fba1725fa5bdd30e7d1ff9fe0958068e8138dcf6,0x1243869aaec345ad0718665ef88fd1b241dd40d21cf096e3c7d5938a0d00c3170a81c4109e53a5e696ca3002480116bfcaa56fae075ce49007cc7c7f43612f7fbb544007cdfe72c1231418bfe6204cd508cea7ce9292156dd01dcab598eb831ade3c5aec809f636b4f00f80e43bff0846da81150d447b2445bac7f4be948053041c122832c95fb3215851aca4a0abe3aa52b7)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case79 : ∃ k : ℕ, (k^79*(k^79-1)-1).Prime := ⟨138,verified (z:=(0x474da44fdd641b7629ed1258df02100731178f67d39666480e732fa0efda9f9f2123668dd43668448b017f29a7758be5435e77465c1f958771e8c0f0b09201ec03675fa116fee24e728392509f303ed6009fbbd49690fb88275f863e5f96f6a8315c6a1834f8cf9561c5e025e77a76be56199da43e33e328a5f93868fe9a2b104f3ce40a377422c8025f23062,0x11e23b617997467bb5264b1d3e522a6087ae177bd346fb54dd4114ddc24f68963c946fb1e4309ce6674052dce66a2782063088e447d6aa47939faffedd212437387dd2b1cdd9ab87c55ffc199100f66050a6b0abe1122c9ab284e110ea26c82c002d82dc6cbb76cba71fb741e16fa48c51200946cf17db72d8a7e0a36e904a475bec5b2d04f4cb209dda59efc)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case80 : ∃ k : ℕ, (k^80*(k^80-1)-1).Prime := ⟨8,verified (z:=(0xc42d359306d506355a52de0dfab130ecca7d3559a7eafd26699c19fb0cadddff6fa046290afaa1b5694d37ebc107eb246122ba680214b76d16416177,0x7dd11ed9ac0e56ca65a02ab9e8c6832be6df07704039f22b333e70ad29e1ecfdcb60ac4bcda16b66f89cb17f80ebe4f54f7950ff108c5729a06f2b9b)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case81 : ∃ k : ℕ, (k^81*(k^81-1)-1).Prime := ⟨6,verified (z:=(0x5730a3bdf25f7536b325c5054433a57da33eb4d9dd4a31d40df3279c96700d6cf4358bff572430ab4822b211635fdd9c3e7fcdd0d,0x66b0c71cf5744705032c5b152a203112166c7c4c4d21e9b71a1a190a3900128fd69f0ea7626980dd35074887635160d7e7dfa74a)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case82 : ∃ k : ℕ, (k^82*(k^82-1)-1).Prime := ⟨80,verified (z:=(0x14c0d603b685b52cad03b6592f6c0777adc6db423f60c5a558142e2326d50c0bb62db783ccaf1047732af052b0aeb974212ecc6e93a2f8ee1399e572104f6244247e7bd0ba5ebeb798f4a35231608c8a89ab81b282fd7c89b366083e7608e60e8f855189b90034be6974dd640e7b3e2ec87f8639a1eb833de1f3981e8fc92aa324a5,0xd7a8f4dc6378a47b5c93a0df8451c8b50367e6b885372c9c478c2d62424378ce7b537e3b240773c91d69f4f6b7afda163f61c6cb51f7f92936044d2f81a290e6c37995061b02b286ad1e4cccd3812837c0c4be1a6db5cc90f44d94664ed30bf450744c4e3bf2369a074197f853c7fbf62b76f90dabe249a810fcf73b532ef813e95)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case83 : ∃ k : ℕ, (k^83*(k^83-1)-1).Prime := ⟨120,verified (z:=(0x50e0997a133577e03f743a72f9bed26633c763cf6adfeb7afdbe48da0accbed9552b49dee1aa3670685e24e978193701fc647baba79457332c95795f9f26afe96caa361a743fe63cb958cfb1c282330da40af6431315c2ad6c89d80f8a954175688b1aeba2baf062b067e4d39078f7aec7447b24689550e272292e6ab75d0f071b84e24d322e078788cf1f62fdcce33,0x13e49180e72c43c8195c7264e563d8dec9d6a58e1801146c399935bbd024cbfd43438a7976a7d9ae82daae31e71e4d2eba7a051bf141fec277adba4e7c39e32de58169ed37a16465d2f8acb51fcfc9d41143ff8f81aff1fdec5408e2a3c167562ea4d06077045bc6580f1785fa6e36c996f8effc19ce4de7d4d34521eb909666cd1c00a2fb358bb7f0f344ee4304eed)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case84 : ∃ k : ℕ, (k^84*(k^84-1)-1).Prime := ⟨359,verified (z:=(0x39ed3b9c7a5f9db1e109f9669803625a11c9105fce2ad9363f2ffebc704893d5774b6b1ec5b6e637373d8717a08dbff88ba1439ea4c910560ebf566350a6987283c8d7aadfe752427d8d7fc015c1af9539862e79696c7fee099de33cb8cf1f4ee3d9b6664ea0e874cb3386b3d791d574309cba3d8fe9a40c63cfe9a9ed35a890037efc060eb737da56ddb326295c8cc03650e2e987864a670d2815d313a527626a86b2e04fa3243f35eb38e1cdcac349401a2,0x27270e2928f19b031a2df6e26a3d191c4affe34be4cb1380e80acd2b0054749bb8cb34c35d206de95b33603201f72b4f076142241ff24a97ad407694fd82c2680925435fcecb3e156b02cb49bc3ab5a0907ece59c19a82db3c9d061cad07652c396edea4c38d1dbad83ff61a0a0a12654ef53e7ccf68c551fdb8c2c984aaafb6dac694084ef3dbca58218b7fe04ddc813da17405faddc69af3471460af1166656ff599b4467c392f424e2f5f766e040cf9d0f)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case85 : ∃ k : ℕ, (k^85*(k^85-1)-1).Prime := ⟨105,verified (z:=(0x67b7afcecccde24038d7e38c704dd2282629a1eb1cc752d9677b0db3294f8bcc9718cdf58d7c79054ca9c56ef2d5c32b8b8b37f0f4cb2f8906afacdedbaa590ad0518e42b118fce0048dbdca15d2135ca7c2849a3f80432292c8be325598b050a147b9d2d18047f6b9a5ffdc5da1f064e82b2afa321d2437f26e5e70bd730dd0de2b6ba90ac418c1b771a021b1af2,0xeb76b696e7ef24b22feed0ff028463d791cd7c18f8c5043869767220e86bf6d16b36c1eb29fc337f5b94e9a91520e5c3f49ae2fe9d747ee25a1c7907fe5ff64007d38a1f98002763cce73522e4c59849f16bc3eb2fb23f5c6aa9d080f6270a33fc66021f6dfc73c266b7444adb67a3a955daab04f29fdbe292e26c84b82d46005392da288b58efa32f046c0ae4199)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case86 : ∃ k : ℕ, (k^86*(k^86-1)-1).Prime := ⟨39,verified (z:=(0x1f5ec00b6d7ec29a422926c6b5e016d7cd1ac23543711de4bbeb459a18e27d772ea5d2d4bdb44dbb42f504c4f0f88c4bd6651a4705123269a9688e432fcd79b9a1ea293fd5a23e519d5e2ddba25c60b092d6ca555181315a3fcddb35af80fc72cc93ac26ff374b2a3f7ef458247a68734cf5,0x8b1e3f9d54515cb8fcaf2e3d73a2729f34b4bfb6628c2ab4f489915b458a423e041a1adfd1d479c27e114df404c878e1f67325e072788abfa7df97d0094fef832e9f8400694d7990fc6a3297b3a695780504865d6257d02d7dadd9e949144f458d05c4ddab09e1bb81c4d33c1c336078825)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case87 : ∃ k : ℕ, (k^87*(k^87-1)-1).Prime := ⟨261,verified (z:=(0x3d33bae65a819e692e6ba0f8b37f7cb0a60cbbd2645f0398a8d7d70e5a27aec5ac9d42912a9d257de7f9af5071d3236e8d3dc51af84b3b720920ff5f8f5833252847a625d6d239fc874e21054243828c89060da7cd9d16312bd5204dbbfd99d0f548395334e937ac3949d75cd110479989940a23c88fecabe17033bdcded5f81f43c43ee2bf127adafe15f08207e342eea786ba20f20210327a18e1ac13aa581ecb27dfdff44fa401b3d6532cd616,0xf41875f05c44860efb151b8ffdbf925b83c0279caa3fcdcbb1353d1470bb768a05f7b0f26385d2312c434cbf060d9cf55d5fd13cb3b515aca94e34765cc47ade07503dd071e954781727772b869d7dbd5490ac5d9380fde92282dbffbad4fb9cfaab48894dd8d04ebff6630c2c401765c61a437a11dd18e03a2142ed6b223320ed25c247eb306749cee5d3989faa73734b5e70d3c838984106515f8ca4ef86e4881636b354ca483849f44ee73eb12)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case88 : ∃ k : ℕ, (k^88*(k^88-1)-1).Prime := ⟨235,verified (z:=(0x23e7620bcd956bd00b37341158cb799b11eaea9fa2424ac7dd7c43558313cc4bcb1d2f47b0c9902517f3ebd8cc9f8e3e17103e991bd65e4f01018a91ba968a6ad20cc464efec80cf76c6f422e1a98b8d0dbe895bb32c1cded03db608b73f423a4f7c84f76fc2bebe6ab5a6a9ea7f443aa313b018fbc528bb7f87f2d049d67e27e9b927ed7bab9f8e253f251d3a7ac469586f477ba74607a9da11c3fde39cf2276e38b51d6e5c9cb1478d75f073a,0xc5a8b7bbc4f9cf3025705f2e8d98cdedcc77bd4a17c5fb8db3004210b04a21c5410750d7a8c597c66a9c3c186f86e9949861ff4559c492173676578010b79285cc89f255788fde8a54fa79c6174cae7739880a0a70efe721a4cddcba72c78824bd3b5a7798b11c7e4bf8a38781383a44c565c05772caf1391b04f7d5c99f8a625cce3235aa717eb7b7aa16ea6a92650d969952ffdbaa604c3fcf6250d45894d5d8367b3cc73f661f8ce2d55d5c)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case89 : ∃ k : ℕ, (k^89*(k^89-1)-1).Prime := ⟨154,verified (z:=(0x10766a948d300ec04903f101a53f29c6b9f9f6c174bfb26f34fb44d5e19fa7551c9eacd75da4bc3844fc1d4e043a89477f11ba4ccaeb242d8555a5977c4b58a645322210684a170d1a84720bb2d9ffbe63b04c48e9145aa7a07939a6e21e4ccbc2ee8cd3a5e3815f42c8ac9c7be7db019e1248ed071b7282d811572a92ed21fb999e0d5d9862d2766968bdb8983d409e0c37061f5f030523a218cc4f7558b397f956,0xc6f11f1c275227a8c9887b50cb51701c5db8828e0c341863bde5a938e12904a59be4a06e35334162d6d5415dfa959bccb5a5f94a2280646fc939a54123a45631b58e5477beb3176ed5339eb54bed9638154a1568cb868a28d9a3a8202fdb35cc00cbce5156a5ae26e87e771e0763e4222168ad626d614446ac8c965ceaa47440baef52749d5b6232a473db2ff46c9be473292e810ebb35e44d8cb406a095d610cbd)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case90 : ∃ k : ℕ, (k^90*(k^90-1)-1).Prime := ⟨38,verified (z:=(0xcc5780da8b9bb1f10a53f135735e2dc308c38059fbaeb508d52e64b5b31afc8cc248cb49de19ce508a8d45d8ddf0905cbd83248c38cd134265d5642e06cc1068099f8d12421422b4b7b7051d4ace363d44890f09d896501afd5227cd9d49099192c483b47afea6cf53122bc704dc0ae7cf2ac79381a0,0x349833b5f62331f990650d2d8c4e2002230c1bb4a842cdf39aa8653e2389cac493fd4ffc4bfe11a5946f2d5aecbaa2778964cf918a1b3f13ad21e896f2228b86ae006c03607af65ef231baf28f46976043e49f6174fb4739b7e808f5b9d185cf4c258a9165b75834e638d5a77a3aeb15f18fd6eab8fd)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case91 : ∃ k : ℕ, (k^91*(k^91-1)-1).Prime := ⟨713,verified (z:=(0x14d3791f4f69522160f9d612786a0216a01fbd2f514b3e1073a4a0ac98e0588ff5f0bb00bc15a6633239635d418b4b159b6434890f36cc44061fe0ddadaec3f10064ff36e85a7ff85818149591c93b8d3f7475f52003777e7c9f8ca53e1b0d8a5f7a6c00233807765a33a0047527170418c188f15ab3b1022761333461385fc7e5ec0d30cf13f02322622fca5d5baacf83c463a85a16bbc6d89e7489b4b7cdf1d3e30e036b61b6b5c8b1908e47569a1abb9b4cbea931c3644b9dbd34efac8b9422271383898517f4b85b385da2ed190082827bdf0866457c,0x1bfa9601bf8e688ab7b108e2baf4eb0685cab0556973099fdf1dc212c36fa705ebe02204916f5bf93d02adc15083a43935d86247fcda9300d2a40ce3019468e939993a9f8c1042a0d6b0387d806f567e88cd86e83460e107ca55ae6b6bd3a31bebe661c0d784de159733e146862f62b9b4242d59adedadd66901363c198ed9b18fe8969d1f1a415c40915f95a34952ad9d788fb9e804a90dad42beeb3bb33c82b2cf96d72bc71372e7ef92c117a4029cd829a7fcaf0ca9f584fee3b2f0eb4a3bae7db8b66494c4f17b7db79e60853c3261e3eeafa59feb04)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case92 : ∃ k : ℕ, (k^92*(k^92-1)-1).Prime := ⟨6,verified (z:=(0x4f05eb9b6fabe1f61ac9ae2aa0a958f8369655fcd79142d2b2d893fe2653ad042ddd440a7481c6dc6604dcf5a97d2ef29038daff554692cea56370f,0xb72f5966e692f312fcb3efc23bd00b9e76f1b91d21990af14843f4f40c65730972539926b4459f51e93e0d5528cba3025290dca368b92a85a42e2b4)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case93 : ∃ k : ℕ, (k^93*(k^93-1)-1).Prime := ⟨180,verified (z:=(0x2924c2bbedffd1353e9e72bb3543af24810f734b51c257a186116b6ac2402f7b5fd4cd77d81196ebbf6371ef6268d10866733e3ef732febdfa81e17799c35f9e62a53a2d18e7af9ad73051f64d61195a438fca75ec2e18f37925bbdf39d427e95c31558f9f8ef6e314532a0965b6360835bf2f3a8de5ff790b6f511c4d4dc1d90c3b7c00638f6cdc88ec36c325ab009c231f5aada71c5f7b7a0a041a9e9143b430d045130b22a8df1351d12dc7d0a,0x1a74adb45cb7efaec77ff858b5e1655dfebd571fe1c37608e83cb568aca6b59a302d2568222e591997f964dca6fab14c472fbb08a1c85c818843571c259a2e4e01d9315cc16dedf5c9dc47c091aba683ea1dbabe22a13cc850c5253de75326e794e40aa36f43d49c6bd399cb2abc6ba6c7ed42184cfbc4da528522201c9feb30bcd71628a2ffacca657d7a4ac2ba20446e4370d1325696533e58a5eccfa47dfae5ae2236d4e84f6bf9cfd782ed531)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case94 : ∃ k : ℕ, (k^94*(k^94-1)-1).Prime := ⟨198,verified (z:=(0xab7a68ab7956ad701fa4d26dd40831c28897babf9b46c13afae78371c9bba543f3df89d285a953880ab394fd5861b4c699258121b68e3552e7ca40e445dcaf1f60d8e8294c4416914a8691b2d2a9685c5b597782e5ab5f17790031f23df821618c1a39f63c118293278370ce312320185a74c41172030728729e51d4893a48d31a02f28834b2fdc5a6edd8528bd9dd3dabee0d8285dc642f0dc5fff5c15f15e8ecce5b7717a92a5f4644e8ff3306fb68f9793c,0x2211f4ae154ab9fd6b18c11b5028228512c8da552bfff06d343cb91ca917a57ef89e0a2f5e5b565f8692f3957b8abe886b8814acb42970ff8c9017cf6a909c1c754830b1fea722f86d2d2ff9186ac8c6f724e002fbc3330e871a3250d6c3c1e19b7043a1064084586c0e9fa5946ded13883bbe6603d76a02f4d729afabbfec2df17842de6f9a9c49b3d1bdf00f8da8e854f0e2fd0dc7e1541edcfe92e067aa0b7d827f4209530265138375367a91682167eaa49)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case95 : ∃ k : ℕ, (k^95*(k^95-1)-1).Prime := ⟨114,verified (z:=(0x2db092fa1b4aab500a32dbc329461d77dfae5e0471bec01afc40ef5794a934729543b58439b09c204e59eeb024c47c06b688324903c8cda80d9eaa248adc7564b721f5974f7a4738bdb4145452b6189aa7ff92a0746129beed9b5d5f7a267571f923d639660174d4c94a712d5f8a876a6d4852b28cec71b0f952c18a9c7507d5b7fca6b31193bea9ebb301bb8ed225da800f68a6beb18cd0360f11d448bc1d9aa683a,0x33c9faab53d849eab4ac24ae74481a8c1093eb04bf134f97cc3e74e99cd07145adbc2a7afb2e24886478a6d97e6238cb4ca454b36ed019ea775f9e2e58199581d67b5309d38de7f71b7ba54d2527cea2b043c39cad40546e543be08ea28514c73f32578308ebaa3113ba94b9c92bb6dd5f26ea8fe7bb1c65155cb71d4a97d4d4212738ad8fa0ab573512f545b17772f40c0e0daab1169af7b97f51bc93d781dd2fd81)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case96 : ∃ k : ℕ, (k^96*(k^96-1)-1).Prime := ⟨47,verified (z:=(0x4eb6737012989ec38304eb4eb989e8af47e86ab44c6296b16859a4213ac7679140ce93114863118361328f472772f8f72df911891eba8b6b549de35e55d92e56a811ff2e11df96325457fea19cbbead28595bb86d3c67a349035b7ccdcd20ead9bebe08c19d922a0796d9ffccb5b0b1643b46d1adc557ea95bf260fe028c37bf8f5ca5655cf,0x3f744c305d805975a9873563737daa2acccacd11650ed28e127f798ac9538c6f0bcb48187c69b4861fedf316c74c1a1d307b3f26f73a346f78c9aac1bdf1fa995122e4a97764baaeba78b007292ef478af45e2149f2da0772ccd500d9497cae504bd6b85fa74aba138f3e9fe8fa849a636d3a9b28d4d4950fd387f30d6f2c01f90128475819)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case97 : ∃ k : ℕ, (k^97*(k^97-1)-1).Prime := ⟨406,verified (z:=(0x207f6479dbed838e72d81ef98fdef1a173620fa6952560830719155df515e63b0dd7247ccdae6c02dc374ffd109c85f9a5472c2e965d0fbaa67100ee4a0b71a2f5ba40888e49703238890ffdcadbae3f1ee6c621333dec282d52b9dd32b4bdd067e0b31dc2d62800ab29d11b29823f99d2e8e8f9a1dd6a8620e5cc84aa8eca37930439ddf98c0154a861fba3f5810898f40b6f46acf72cb1c6f6120178c3c6f3bda2a701a2a878d004be0e683481e8c1af9995dc0c61803e9b465735e384df85c5e223838851dbd2abf9ff7fa617bd0213ea5,0x62dbfea4b466fc135d730b14a3f34369a3b150adce1f28803cc6b73542b2725c9af4a5f7d52d9ac3f1c972be13219840430fbb0344070e1d083204ef4da8c6f20079c52f21bfe7814f89194eaced2b31806db92f962889062db46448495d3cdf7467a4d93e84807870087ce0769c1dd2f4b59c91671386eb4450d7f318227d468e70f897f61c51658ee6308573f8a798372465087a1fcfbde2737b8f3e2ab9abef650b1f37a16033827417412f60c65ec592c60e00214df69c88f1c325bd1af0bbcff92291aa601e7d1bbb4d473bde99f959)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case98 : ∃ k : ℕ, (k^98*(k^98-1)-1).Prime := ⟨95,verified (z:=(0x2dc92ae929ae773e25d9c69a538dbcf83ab92f74328ef4643e20bcdc27de21a5fc175f01014e64daddbb35a723fc0a67012fae815e0493fcbba54b10ba01876bbfb114f8a46763811294244c36badc0628ac0b2d194c439ef321c4a3734784d97b48abde7a9dbd44a1502b314a71b09bddd03165a874400be42ad4df5cbd0c9edae89394c8d4e67b0ca79921c47ee239d007cba16b42dee906cf6f1a74816b614,0x3daeee5c15be3f3e0a45ae5000181377877149e7d74eba85accbcf9b92fd841e28591bb366d48e8c2ba18752d892e33c8c1a27b9088653ec2dde6a484d82b039f296bb50e50458644dc03c2083d7a83a0bd89204e0eadbd50871bffb9ac12835f7d17826f26c1f0ea9d17ae5f3a415edefefbabde1062726177d162ec57420fc3553b94e491ac8925aa750e36cc893ba5786d98092e79acf9abe375064fa2c03cb)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case99 : ∃ k : ℕ, (k^99*(k^99-1)-1).Prime := ⟨44,verified (z:=(0xee720843de56addf8e74d2b4d419fb701c75f743e077d323e43868497188fac5979b0855bf09216b049da156d73ce1f9bfc7bbf0f07d084223d02ebe0a91589348e6d8fcc5a99dab6ad8edc8ecaf1dafbf6c05783c6637a21ff518dc3bf28f8332b4e7778c2e988579327ba2ed7c9de76d229102058d64209ea40fafc1c46739a4a64f3fc04e9f,0x467f6148151a684ed9ce69e65a8b0cc80c2f8a4c7e6a5c4b5126423c8cc73046fa055e1e9f434f30a16ffc69c2ea1f9638f5ae580b4bf3d1ef0fb9a3f42f28483245703a7c071918933a966b640962a36104f97cda2dec4c62c50eaab417171b2919b4a196fc1bef4e401579250ceeb96048c790c07e73348af415f9babba7140863fe9a2f5870)) (by decide +kernel)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem case100 : ∃ k : ℕ, (k^100*(k^100-1)-1).Prime := ⟨108,verified (z:=(0x10c1be78380228b1df3ef2e5308d7cee9419a2a9fadb157f67655d5dcf59b6cf909f099524cc686fc95855396cfe8999ea9a602d1765e96d656970bef1973e8e1fe1e66ce0540798ae7ed018b50faae99cf6b129a9e39d60908fcc3c5685b7905660b31c99a7eb7c91490e006fb55b6b5705d45bac4b5a086dfe1750dd96558431580564876a93a619d0febc953c070cf8df6d631966594a4b58ee87b87bf17748109c22ea0ce1a23b,0x1c6f7377e8012fbe63df2c7463ad9454bccbd6e19ddf279508b3d97d7d91f8119757faf4932c6914bc478a7270ccb34c36066c3c2e175fe6c80d891ce38c249c3381e223a0965dd138c8589b4d10bce819a2de1c1ec673f57c9e71d14b5525487a54a16d943f4f4a28203aa2a3b3da9ddf8cc0c5866b6739f8f3317fce1977ff24a027aa250091b42ab42b82384db92a7454d7b3f7b84c67f40c28bac6a6a3b0fc78979fbb8f259e6f)) (by decide +kernel)⟩
end SunPrime

open SunPrime in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a101406_R1.H1 := by
  intro n lo hi
  by_cases h : n < 51
  · by_cases h : n < 26
    · by_cases h : n < 13
      · by_cases h : n < 7
        · by_cases h : n < 4
          · by_cases h : n < 2
            · have e : n=1 := by omega
              subst n
              exact case1
            · by_cases h : n < 3
              · have e : n=2 := by omega
                subst n
                exact case2
              · have e : n=3 := by omega
                subst n
                exact case3
          · by_cases h : n < 5
            · have e : n=4 := by omega
              subst n
              exact case4
            · by_cases h : n < 6
              · have e : n=5 := by omega
                subst n
                exact case5
              · have e : n=6 := by omega
                subst n
                exact case6
        · by_cases h : n < 10
          · by_cases h : n < 8
            · have e : n=7 := by omega
              subst n
              exact case7
            · by_cases h : n < 9
              · have e : n=8 := by omega
                subst n
                exact case8
              · have e : n=9 := by omega
                subst n
                exact case9
          · by_cases h : n < 11
            · have e : n=10 := by omega
              subst n
              exact case10
            · by_cases h : n < 12
              · have e : n=11 := by omega
                subst n
                exact case11
              · have e : n=12 := by omega
                subst n
                exact case12
      · by_cases h : n < 19
        · by_cases h : n < 16
          · by_cases h : n < 14
            · have e : n=13 := by omega
              subst n
              exact case13
            · by_cases h : n < 15
              · have e : n=14 := by omega
                subst n
                exact case14
              · have e : n=15 := by omega
                subst n
                exact case15
          · by_cases h : n < 17
            · have e : n=16 := by omega
              subst n
              exact case16
            · by_cases h : n < 18
              · have e : n=17 := by omega
                subst n
                exact case17
              · have e : n=18 := by omega
                subst n
                exact case18
        · by_cases h : n < 22
          · by_cases h : n < 20
            · have e : n=19 := by omega
              subst n
              exact case19
            · by_cases h : n < 21
              · have e : n=20 := by omega
                subst n
                exact case20
              · have e : n=21 := by omega
                subst n
                exact case21
          · by_cases h : n < 24
            · by_cases h : n < 23
              · have e : n=22 := by omega
                subst n
                exact case22
              · have e : n=23 := by omega
                subst n
                exact case23
            · by_cases h : n < 25
              · have e : n=24 := by omega
                subst n
                exact case24
              · have e : n=25 := by omega
                subst n
                exact case25
    · by_cases h : n < 38
      · by_cases h : n < 32
        · by_cases h : n < 29
          · by_cases h : n < 27
            · have e : n=26 := by omega
              subst n
              exact case26
            · by_cases h : n < 28
              · have e : n=27 := by omega
                subst n
                exact case27
              · have e : n=28 := by omega
                subst n
                exact case28
          · by_cases h : n < 30
            · have e : n=29 := by omega
              subst n
              exact case29
            · by_cases h : n < 31
              · have e : n=30 := by omega
                subst n
                exact case30
              · have e : n=31 := by omega
                subst n
                exact case31
        · by_cases h : n < 35
          · by_cases h : n < 33
            · have e : n=32 := by omega
              subst n
              exact case32
            · by_cases h : n < 34
              · have e : n=33 := by omega
                subst n
                exact case33
              · have e : n=34 := by omega
                subst n
                exact case34
          · by_cases h : n < 36
            · have e : n=35 := by omega
              subst n
              exact case35
            · by_cases h : n < 37
              · have e : n=36 := by omega
                subst n
                exact case36
              · have e : n=37 := by omega
                subst n
                exact case37
      · by_cases h : n < 44
        · by_cases h : n < 41
          · by_cases h : n < 39
            · have e : n=38 := by omega
              subst n
              exact case38
            · by_cases h : n < 40
              · have e : n=39 := by omega
                subst n
                exact case39
              · have e : n=40 := by omega
                subst n
                exact case40
          · by_cases h : n < 42
            · have e : n=41 := by omega
              subst n
              exact case41
            · by_cases h : n < 43
              · have e : n=42 := by omega
                subst n
                exact case42
              · have e : n=43 := by omega
                subst n
                exact case43
        · by_cases h : n < 47
          · by_cases h : n < 45
            · have e : n=44 := by omega
              subst n
              exact case44
            · by_cases h : n < 46
              · have e : n=45 := by omega
                subst n
                exact case45
              · have e : n=46 := by omega
                subst n
                exact case46
          · by_cases h : n < 49
            · by_cases h : n < 48
              · have e : n=47 := by omega
                subst n
                exact case47
              · have e : n=48 := by omega
                subst n
                exact case48
            · by_cases h : n < 50
              · have e : n=49 := by omega
                subst n
                exact case49
              · have e : n=50 := by omega
                subst n
                exact case50
  · by_cases h : n < 76
    · by_cases h : n < 63
      · by_cases h : n < 57
        · by_cases h : n < 54
          · by_cases h : n < 52
            · have e : n=51 := by omega
              subst n
              exact case51
            · by_cases h : n < 53
              · have e : n=52 := by omega
                subst n
                exact case52
              · have e : n=53 := by omega
                subst n
                exact case53
          · by_cases h : n < 55
            · have e : n=54 := by omega
              subst n
              exact case54
            · by_cases h : n < 56
              · have e : n=55 := by omega
                subst n
                exact case55
              · have e : n=56 := by omega
                subst n
                exact case56
        · by_cases h : n < 60
          · by_cases h : n < 58
            · have e : n=57 := by omega
              subst n
              exact case57
            · by_cases h : n < 59
              · have e : n=58 := by omega
                subst n
                exact case58
              · have e : n=59 := by omega
                subst n
                exact case59
          · by_cases h : n < 61
            · have e : n=60 := by omega
              subst n
              exact case60
            · by_cases h : n < 62
              · have e : n=61 := by omega
                subst n
                exact case61
              · have e : n=62 := by omega
                subst n
                exact case62
      · by_cases h : n < 69
        · by_cases h : n < 66
          · by_cases h : n < 64
            · have e : n=63 := by omega
              subst n
              exact case63
            · by_cases h : n < 65
              · have e : n=64 := by omega
                subst n
                exact case64
              · have e : n=65 := by omega
                subst n
                exact case65
          · by_cases h : n < 67
            · have e : n=66 := by omega
              subst n
              exact case66
            · by_cases h : n < 68
              · have e : n=67 := by omega
                subst n
                exact case67
              · have e : n=68 := by omega
                subst n
                exact case68
        · by_cases h : n < 72
          · by_cases h : n < 70
            · have e : n=69 := by omega
              subst n
              exact case69
            · by_cases h : n < 71
              · have e : n=70 := by omega
                subst n
                exact case70
              · have e : n=71 := by omega
                subst n
                exact case71
          · by_cases h : n < 74
            · by_cases h : n < 73
              · have e : n=72 := by omega
                subst n
                exact case72
              · have e : n=73 := by omega
                subst n
                exact case73
            · by_cases h : n < 75
              · have e : n=74 := by omega
                subst n
                exact case74
              · have e : n=75 := by omega
                subst n
                exact case75
    · by_cases h : n < 88
      · by_cases h : n < 82
        · by_cases h : n < 79
          · by_cases h : n < 77
            · have e : n=76 := by omega
              subst n
              exact case76
            · by_cases h : n < 78
              · have e : n=77 := by omega
                subst n
                exact case77
              · have e : n=78 := by omega
                subst n
                exact case78
          · by_cases h : n < 80
            · have e : n=79 := by omega
              subst n
              exact case79
            · by_cases h : n < 81
              · have e : n=80 := by omega
                subst n
                exact case80
              · have e : n=81 := by omega
                subst n
                exact case81
        · by_cases h : n < 85
          · by_cases h : n < 83
            · have e : n=82 := by omega
              subst n
              exact case82
            · by_cases h : n < 84
              · have e : n=83 := by omega
                subst n
                exact case83
              · have e : n=84 := by omega
                subst n
                exact case84
          · by_cases h : n < 86
            · have e : n=85 := by omega
              subst n
              exact case85
            · by_cases h : n < 87
              · have e : n=86 := by omega
                subst n
                exact case86
              · have e : n=87 := by omega
                subst n
                exact case87
      · by_cases h : n < 94
        · by_cases h : n < 91
          · by_cases h : n < 89
            · have e : n=88 := by omega
              subst n
              exact case88
            · by_cases h : n < 90
              · have e : n=89 := by omega
                subst n
                exact case89
              · have e : n=90 := by omega
                subst n
                exact case90
          · by_cases h : n < 92
            · have e : n=91 := by omega
              subst n
              exact case91
            · by_cases h : n < 93
              · have e : n=92 := by omega
                subst n
                exact case92
              · have e : n=93 := by omega
                subst n
                exact case93
        · by_cases h : n < 97
          · by_cases h : n < 95
            · have e : n=94 := by omega
              subst n
              exact case94
            · by_cases h : n < 96
              · have e : n=95 := by omega
                subst n
                exact case95
              · have e : n=96 := by omega
                subst n
                exact case96
          · by_cases h : n < 99
            · by_cases h : n < 98
              · have e : n=97 := by omega
                subst n
                exact case97
              · have e : n=98 := by omega
                subst n
                exact case98
            · by_cases h : n < 100
              · have e : n=99 := by omega
                subst n
                exact case99
              · have e : n=100 := by omega
                subst n
                exact case100
