import OMAStatements.S_mo_217526

/-!
# Proof of MathOverflow 217526

Conditional on the Hardy-Littlewood dyadic asymptotics `pairs 2 X / scale X -> A`
and `pairs 6 X / scale X -> 2 * A` with `A > 0`, we prove `gaps 6 X / gaps 2 X -> 2`.

For `X >= 3`, `gaps 2 X = pairs 2 X` since every odd prime `p >= 3` has `p + 1` even
and composite. For `X >= 5`, any pair `(p, p + 6)` in `[X, 2X]` with an intermediate
prime yields a prime triple `(p, p + 2, p + 6)` or `(p, p + 4, p + 6)`. Using an
elementary Selberg upper-bound sieve on squarefree moduli coprime to `6`, we bound
the count of such prime triples by `O(X / (log X)^3) = o(scale X)`, from which
`gaps 6 X / scale X -> 2 * A` and `gaps 6 X / gaps 2 X -> 2` follow.
-/

namespace OMA.Proof_mo_217526

open Filter Topology Finset BigOperators
open OMA.S_mo_217526

/-- Squarefree moduli in `[1, z]` coprime to `6`. -/
private def sMod (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)

/-- Multiplicative density `g(d) = 3^(omega(d)) / d`. -/
private noncomputable def gFun (d : ℕ) : ℝ :=
  (3 : ℝ) ^ d.primeFactors.card / (d : ℝ)

/-- Multiplicative Selberg weight factor `h(d) = prod_{p | d} 3 / (p - 3)`. -/
private noncomputable def hFun (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (3 : ℝ) / ((p : ℝ) - 3)

/-- Mobius sign on squarefree numbers `(-1)^(omega(d))`. -/
private def muSign (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ d.primeFactors.card

/-- Selberg denominator `S(z) = sum_{d in sMod z} h(d)`. -/
private noncomputable def selbergSum (z : ℕ) : ℝ :=
  ∑ d ∈ sMod z, hFun d

/-- Explicit Selberg weights `lambda(d)` supported on `sMod z`. -/
private noncomputable def selbergLam (z d : ℕ) : ℝ :=
  (muSign d / (gFun d * selbergSum z)) *
    ∑ m ∈ (sMod z).filter (fun m => d ∣ m), hFun m

/-- Prime triples `(p, p + a, p + 6)` with `p, p + 6 in [X, 2X]`. -/
private noncomputable def tripleFinset (a X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc X (2 * X)).filter
    (fun p => p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + a).Prime ∧ (p + 6).Prime)

private lemma prime_ge_five_of_coprime_six {d p : ℕ} (hc : Nat.Coprime d 6)
    (hp : p ∈ d.primeFactors) : 5 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    intro h
    subst h
    have h2 : 2 ∣ Nat.gcd d 6 := Nat.dvd_gcd hdvd (by decide)
    rw [hc.gcd_eq_one] at h2
    omega
  have hne3 : p ≠ 3 := by
    intro h
    subst h
    have h3 : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd hdvd (by decide)
    rw [hc.gcd_eq_one] at h3
    omega
  have h2le : 2 ≤ p := hpr.two_le
  have hne4 : p ≠ 4 := by
    intro h
    rw [h] at hpr
    exact absurd hpr (by decide)
  omega

private lemma hFun_pos {d : ℕ} (hc : Nat.Coprime d 6) : 0 < hFun d := by
  unfold hFun
  apply Finset.prod_pos
  intro p hp
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hc hp
  have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  exact div_pos (by norm_num) (by linarith)

private lemma gFun_pos {d : ℕ} (hd : 0 < d) : 0 < gFun d := by
  unfold gFun
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  positivity

private lemma one_mem_sMod {z : ℕ} (hz : 1 ≤ z) : 1 ∈ sMod z := by
  simp only [sMod, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left 6⟩

private lemma selbergSum_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergSum z := by
  unfold selbergSum
  have h1 : 1 ∈ sMod z := one_mem_sMod hz
  have hle : hFun 1 ≤ ∑ d ∈ sMod z, hFun d := by
    apply Finset.single_le_sum (f := hFun)
    · intro d hd
      exact (hFun_pos (Finset.mem_filter.mp hd).2.2).le
    · exact h1
  have h1eq : hFun 1 = 1 := by simp [hFun]
  linarith

private lemma hFun_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Nat.Coprime a b) : hFun (a * b) = hFun a * hFun b := by
  unfold hFun
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hc.disjoint_primeFactors]

private lemma gFun_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Nat.Coprime a b) : gFun (a * b) = gFun a * gFun b := by
  unfold gFun
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    pow_add, Nat.cast_mul, mul_div_mul_comm]

private lemma muSign_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Nat.Coprime a b) : muSign (a * b) = muSign a * muSign b := by
  unfold muSign
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]

private lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  exact Nat.prod_primeFactors_of_squarefree hd

private lemma squarefree_divisors_eq_powerset_prod {d : ℕ} (hd : Squarefree d) :
    ∀ f : ℕ → ℝ, (∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → f (a * b) = f a * f b) →
      f 1 = 1 →
      ∑ r ∈ d.divisors, f r = ∏ p ∈ d.primeFactors, (1 + f p) := by
  intro f hmul hf1
  have hd0 : d ≠ 0 := hd.ne_zero
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    have hs₁' : s₁ ⊆ d.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs₁)
    have hs₂' : s₂ ⊆ d.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs₂)
    have hpf : ∀ s : Finset ℕ, s ⊆ d.primeFactors → (∏ p ∈ s, p).primeFactors = s := by
      intro s hs
      ext q
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqd, _⟩
        obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors (hs hp)
        rwa [(Nat.prime_dvd_prime_iff_eq hq hpr).mp hqp]
      · intro hq
        exact ⟨Nat.prime_of_mem_primeFactors (hs hq), Finset.dvd_prod_of_mem _ hq,
          Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero)⟩
    rw [← hpf s₁ hs₁', ← hpf s₂ hs₂', heq]
  have himg : d.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) = d.divisors := by
    ext r
    simp only [Finset.mem_image, Finset.mem_powerset, Nat.mem_divisors]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, hd0⟩
      rw [← prod_primeFactors_eq_of_squarefree hd]
      exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs
    · rintro ⟨hrd, _⟩
      have hrsf : Squarefree r := hd.squarefree_of_dvd hrd
      refine ⟨r.primeFactors, Nat.primeFactors_mono hrd hd0, prod_primeFactors_eq_of_squarefree hrsf⟩
  rw [← himg, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s ⊆ d.primeFactors := Finset.mem_powerset.mp hs
  clear hinj himg
  induction s using Finset.induction_on with
  | empty => simp [hf1]
  | @insert p t hpt ih =>
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hs' (Finset.mem_insert_self p t))
    have ht : t ⊆ d.primeFactors := fun q hq => hs' (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ t, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (Nat.prime_of_mem_primeFactors (ht hq)).ne_zero)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (ht hq)
      exact (Nat.coprime_primes hp hqp).mpr (fun h => hpt (h ▸ hq))
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt, hmul p (∏ q ∈ t, q) hp.ne_zero hprod_ne hcop,
      ih (Finset.mem_powerset.mpr ht) ht]

private lemma sum_inv_hFun_divisors {d : ℕ} (hd : Squarefree d) (hc : Nat.Coprime d 6) :
    ∑ r ∈ d.divisors, (1 / hFun r) = 1 / gFun d := by
  have h1 : ∑ r ∈ d.divisors, (1 / hFun r) = ∏ p ∈ d.primeFactors, (1 + 1 / hFun p) := by
    apply squarefree_divisors_eq_powerset_prod hd (fun r => 1 / hFun r)
    · intro a b ha hb hcop
      rw [hFun_mul_of_coprime ha hb hcop, one_div_mul_one_div]
    · simp [hFun]
  rw [h1]
  have hprod : ∏ p ∈ d.primeFactors, (1 + 1 / hFun p) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / 3) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hc hp
    have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hhp : hFun p = 3 / ((p : ℝ) - 3) := by
      simp [hFun, hpr.primeFactors]
    have hp3 : (p : ℝ) - 3 ≠ 0 := by linarith
    rw [hhp]
    field_simp
    ring
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const]
  have hdp : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hd]
  rw [hdp]
  unfold gFun
  rw [one_div_div]

private lemma sum_hFun_divisors {d : ℕ} (hd : Squarefree d) (hc : Nat.Coprime d 6) :
    ∑ a ∈ d.divisors, hFun a = hFun d / gFun d := by
  have h1 : ∑ a ∈ d.divisors, hFun a = ∏ p ∈ d.primeFactors, (1 + hFun p) := by
    apply squarefree_divisors_eq_powerset_prod hd hFun
    · intro a b ha hb hcop
      exact hFun_mul_of_coprime ha hb hcop
    · simp [hFun]
  rw [h1]
  have hprod : ∏ p ∈ d.primeFactors, (1 + hFun p) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 3)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hc hp
    have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hhp : hFun p = 3 / ((p : ℝ) - 3) := by
      simp [hFun, hpr.primeFactors]
    have hp3 : (p : ℝ) - 3 ≠ 0 := by linarith
    rw [hhp]
    field_simp
    ring
  rw [hprod]
  unfold hFun gFun
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const]
  have hdp : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hd]
  rw [hdp]
  have h3 : (3 : ℝ) ^ d.primeFactors.card ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hden : ∏ p ∈ d.primeFactors, ((p : ℝ) - 3) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_five_of_coprime_six hc hp
      linarith)
  field_simp

private lemma sum_muSign_divisors {k : ℕ} (hk : Squarefree k) :
    ∑ t ∈ k.divisors, muSign t = if k = 1 then 1 else 0 := by
  have h1 : ∑ t ∈ k.divisors, muSign t = ∏ p ∈ k.primeFactors, (1 + muSign p) := by
    apply squarefree_divisors_eq_powerset_prod hk muSign
    · intro a b ha hb hcop
      exact muSign_mul_of_coprime ha hb hcop
    · simp [muSign]
  rw [h1]
  split_ifs with hk1
  · subst hk1; simp
  · have hne : k.primeFactors.Nonempty := by
      exact Nat.nonempty_primeFactors.mpr (by have := hk.ne_zero; omega)
    obtain ⟨p, hp⟩ := hne
    apply Finset.prod_eq_zero hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    simp [muSign, hpr.primeFactors]

private lemma gFun_lcm {d₁ d₂ : ℕ} (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) :
    gFun (Nat.lcm d₁ d₂) = gFun d₁ * gFun d₂ / gFun (Nat.gcd d₁ d₂) := by
  have h10 : d₁ ≠ 0 := h₁.ne_zero
  have h20 : d₂ ≠ 0 := h₂.ne_zero
  have hg0 : Nat.gcd d₁ d₂ ≠ 0 := Nat.gcd_ne_zero_left h10
  have hl0 : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero h10 h20
  have hpf_union : (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hdvd' : p ∣ d₁ * d₂ := hdvd.trans (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
      rcases hp.dvd_mul.mp hdvd' with h | h
      · exact Or.inl ⟨hp, h, h10⟩
      · exact Or.inr ⟨hp, h, h20⟩
    · rintro (⟨hp, h, _⟩ | ⟨hp, h, _⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left d₁ d₂), hl0⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right d₁ d₂), hl0⟩
  have hpf_inter : (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hp, ⟨h1d, h2d⟩, _⟩
      exact ⟨⟨hp, h1d, h10⟩, ⟨hp, h2d, h20⟩⟩
    · rintro ⟨⟨hp, h1d, _⟩, ⟨_, h2d, _⟩⟩
      exact ⟨hp, ⟨h1d, h2d⟩, hg0⟩
  have hcard : (Nat.lcm d₁ d₂).primeFactors.card + (Nat.gcd d₁ d₂).primeFactors.card =
      d₁.primeFactors.card + d₂.primeFactors.card := by
    rw [hpf_union, hpf_inter]
    exact Finset.card_union_add_card_inter d₁.primeFactors d₂.primeFactors
  have hmul_nat : Nat.lcm d₁ d₂ * Nat.gcd d₁ d₂ = d₁ * d₂ := by
    rw [mul_comm, Nat.gcd_mul_lcm]
  have hmul_real : (Nat.lcm d₁ d₂ : ℝ) * (Nat.gcd d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast hmul_nat
  have hpow : (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card *
      (3 : ℝ) ^ (Nat.gcd d₁ d₂).primeFactors.card =
      (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  unfold gFun
  have hg_r : (Nat.gcd d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hg0
  have hl_r : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hl0
  have h1_r : (d₁ : ℝ) ≠ 0 := by exact_mod_cast h10
  have h2_r : (d₂ : ℝ) ≠ 0 := by exact_mod_cast h20
  have h3_r : (3 : ℝ) ^ (Nat.gcd d₁ d₂).primeFactors.card ≠ 0 := by positivity
  field_simp
  calc
    (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card * (d₁ : ℝ) * (d₂ : ℝ) *
        (3 : ℝ) ^ (Nat.gcd d₁ d₂).primeFactors.card
      = ((3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card *
        (3 : ℝ) ^ (Nat.gcd d₁ d₂).primeFactors.card) * ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
    _ = ((3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card) *
        ((Nat.lcm d₁ d₂ : ℝ) * (Nat.gcd d₁ d₂ : ℝ)) := by rw [hpow, hmul_real]
    _ = (Nat.lcm d₁ d₂ : ℝ) * (3 : ℝ) ^ d₁.primeFactors.card *
        (3 : ℝ) ^ d₂.primeFactors.card * (Nat.gcd d₁ d₂ : ℝ) := by ring

private lemma selbergLam_one {z : ℕ} (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam
  have hS : selbergSum z ≠ 0 := (selbergSum_pos hz).ne'
  have hfilt : (sMod z).filter (fun m => 1 ∣ m) = sMod z := by
    ext m
    simp
  rw [hfilt]
  simp only [muSign, gFun, Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
    div_one, one_mul]
  change 1 / selbergSum z * selbergSum z = 1
  field_simp

private lemma abs_selbergLam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ sMod z) :
    |selbergLam z d| ≤ 1 := by
  have hd_mem := Finset.mem_filter.mp hd
  have hd_icc := Finset.mem_Icc.mp hd_mem.1
  have hdsf : Squarefree d := hd_mem.2.1
  have hdcop : Nat.Coprime d 6 := hd_mem.2.2
  have hd0 : 0 < d := hd_icc.1
  have hSpos : 0 < selbergSum z := selbergSum_pos hz
  have hgpos : 0 < gFun d := gFun_pos hd0
  have hhpos : 0 < hFun d := hFun_pos hdcop
  have hsum_nonneg : 0 ≤ ∑ m ∈ (sMod z).filter (fun m => d ∣ m), hFun m := by
    apply Finset.sum_nonneg
    intro m hm
    exact (hFun_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2).le
  have hmu_abs : |muSign d| = 1 := by
    unfold muSign
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have habs : |selbergLam z d| =
      (∑ m ∈ (sMod z).filter (fun m => d ∣ m), hFun m) / (gFun d * selbergSum z) := by
    unfold selbergLam
    rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hgpos hSpos),
      abs_of_nonneg hsum_nonneg]
    ring
  rw [habs, div_le_one (mul_pos hgpos hSpos)]
  -- Show sum_{m in sMod z, d | m} hFun m <= gFun d * selbergSum z
  -- Equivalently (1 / gFun d) * sum_{m} hFun m <= selbergSum z
  -- Write m = d * r with r in sMod (z / d) and Coprime r d, then hFun m = hFun d * hFun r.
  -- Multiply by hFun d / gFun d = sum_{a | d} hFun a.
  have hsplit : ∑ m ∈ (sMod z).filter (fun m => d ∣ m), hFun m =
      hFun d * ∑ r ∈ (sMod (z / d)).filter (fun r => Nat.Coprime r d), hFun r := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun m _ => m / d)
    · intro m hm
      have hm1 := Finset.mem_filter.mp hm
      have hm2 := Finset.mem_filter.mp hm1.1
      have hm_icc := Finset.mem_Icc.mp hm2.1
      have hdm : d ∣ m := hm1.2
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hsf_r : Squarefree (m / d) := hm2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm)
      have hcop_r6 : Nat.Coprime (m / d) 6 := hm2.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hdm)
      have hcop_rd : Nat.Coprime (m / d) d := by
        have hsf_prod : Squarefree (d * (m / d)) := hmul.symm ▸ hm2.2.1
        exact (Nat.squarefree_mul_iff.mp hsf_prod).1.symm
      have hr1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm_icc.1 hdm) hd0
      have hrz : m / d ≤ z / d := Nat.div_le_div_right hm_icc.2
      simp only [sMod, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hr1, hrz⟩, hsf_r, hcop_r6⟩, hcop_rd⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : d * (m₁ / d) = m₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2
      have h2 : d * (m₂ / d) = m₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2
      rw [← h1, ← h2, heq]
    · intro r hr
      have hr1 := Finset.mem_filter.mp hr
      have hr2 := Finset.mem_filter.mp hr1.1
      have hr_icc := Finset.mem_Icc.mp hr2.1
      have hcop_rd : Nat.Coprime r d := hr1.2
      refine ⟨d * r, ?_, Nat.mul_div_cancel_left r hd0⟩
      simp only [sMod, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, dvd_mul_right d r⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd0.ne' (by omega))
      · calc d * r ≤ d * (z / d) := Nat.mul_le_mul_left d hr_icc.2
          _ ≤ z := Nat.mul_div_le z d
      · exact Nat.squarefree_mul_iff.mpr ⟨hcop_rd.symm, hdsf, hr2.2.1⟩
      · exact hdcop.mul_left hr2.2.2
    · intro m hm
      have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
      have hm_mem := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hr0 : m / d ≠ 0 := by
        intro h
        rw [h, mul_zero] at hmul
        exact hm_mem.2.1.ne_zero hmul.symm
      have hcop_dr : Nat.Coprime d (m / d) :=
        (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hm_mem.2.1)).1
      conv_lhs => rw [← hmul]
      exact hFun_mul_of_coprime hd0.ne' hr0 hcop_dr
  rw [hsplit]
  have hdiv_eq : (hFun d / gFun d) *
      ∑ r ∈ (sMod (z / d)).filter (fun r => Nat.Coprime r d), hFun r ≤ selbergSum z := by
    rw [← sum_hFun_divisors hdsf hdcop, Finset.sum_mul]
    have hprod_sum : ∑ a ∈ d.divisors,
        hFun a * ∑ r ∈ (sMod (z / d)).filter (fun r => Nat.Coprime r d), hFun r =
        ∑ p ∈ d.divisors ×ˢ (sMod (z / d)).filter (fun r => Nat.Coprime r d), hFun (p.1 * p.2) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have had : a ∣ d := (Nat.mem_divisors.mp ha).1
      have ha0 : a ≠ 0 := fun h => hdsf.ne_zero (by rw [h, zero_dvd_iff] at had; exact had)
      have hr1 := Finset.mem_filter.mp hr
      have hr2 := Finset.mem_filter.mp hr1.1
      have hr0 : r ≠ 0 := hr2.2.1.ne_zero
      have hcop_ar : Nat.Coprime a r := hr1.2.symm.coprime_dvd_left had
      exact (hFun_mul_of_coprime ha0 hr0 hcop_ar).symm
    rw [hprod_sum]
    unfold selbergSum
    let T := d.divisors ×ˢ (sMod (z / d)).filter (fun r => Nat.Coprime r d)
    have hmap : ∑ p ∈ T, hFun (p.1 * p.2) =
        ∑ m ∈ T.image (fun p => p.1 * p.2), hFun m := by
      symm
      apply Finset.sum_image
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
      have h2 := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
      have ha1 : p₁.1 ∣ d := (Nat.mem_divisors.mp h1.1).1
      have ha2 : p₂.1 ∣ d := (Nat.mem_divisors.mp h2.1).1
      have hr1 : Nat.Coprime p₁.2 d := (Finset.mem_filter.mp h1.2).2
      have hr2 : Nat.Coprime p₂.2 d := (Finset.mem_filter.mp h2.2).2
      have hgcd1 : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 hr1, Nat.gcd_eq_left ha1]
      have hgcd2 : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 hr2, Nat.gcd_eq_left ha2]
      have hfst : p₁.1 = p₂.1 := by rw [← hgcd1, heq, hgcd2]
      have ha1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos ha1 hd0
      have hsnd : p₁.2 = p₂.2 := by
        rw [hfst] at heq
        exact Nat.eq_of_mul_eq_mul_left (hfst ▸ ha1_pos) heq
      exact Prod.ext hfst hsnd
    rw [hmap]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨⟨a, r⟩, har, rfl⟩ := Finset.mem_image.mp hm
      have har' := Finset.mem_product.mp har
      have had : a ∣ d := (Nat.mem_divisors.mp har'.1).1
      have hr1 := Finset.mem_filter.mp har'.2
      have hr2 := Finset.mem_filter.mp hr1.1
      have hr_icc := Finset.mem_Icc.mp hr2.1
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos had hd0
      have ha_le : a ≤ d := Nat.le_of_dvd hd0 had
      have hcop_ar : Nat.Coprime a r := hr1.2.symm.coprime_dvd_left had
      simp only [sMod, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha_pos.ne' (by omega)), ?_⟩, ?_, ?_⟩
      · calc a * r ≤ d * (z / d) := Nat.mul_le_mul ha_le hr_icc.2
          _ ≤ z := Nat.mul_div_le z d
      · exact Nat.squarefree_mul_iff.mpr ⟨hcop_ar, hdsf.squarefree_of_dvd had, hr2.2.1⟩
      · exact (hdcop.coprime_dvd_left had).mul_left hr2.2.2
    · intro m hm _
      exact (hFun_pos (Finset.mem_filter.mp hm).2.2).le
  calc
    hFun d * ∑ r ∈ (sMod (z / d)).filter (fun r => Nat.Coprime r d), hFun r
      = gFun d * ((hFun d / gFun d) *
        ∑ r ∈ (sMod (z / d)).filter (fun r => Nat.Coprime r d), hFun r) := by
          field_simp [hgpos.ne']
    _ ≤ gFun d * selbergSum z := by
          exact mul_le_mul_of_nonneg_left hdiv_eq hgpos.le

private lemma selberg_u_eval {z r : ℕ} (hz : 1 ≤ z) (hr : r ∈ sMod z) :
    ∑ d ∈ (sMod z).filter (fun d => r ∣ d), selbergLam z d * gFun d =
      muSign r * hFun r / selbergSum z := by
  have hS : selbergSum z ≠ 0 := (selbergSum_pos hz).ne'
  have hstep : ∀ d ∈ (sMod z).filter (fun d => r ∣ d),
      selbergLam z d * gFun d =
        (muSign d / selbergSum z) * ∑ m ∈ (sMod z).filter (fun m => d ∣ m), hFun m := by
    intro d hd
    have hd_mem := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    have hg0 : gFun d ≠ 0 := (gFun_pos (Finset.mem_Icc.mp hd_mem.1).1).ne'
    unfold selbergLam
    field_simp
  rw [Finset.sum_congr rfl hstep]
  have hswap :
      ∑ d ∈ (sMod z).filter (fun d => r ∣ d),
        (muSign d / selbergSum z) * ∑ m ∈ (sMod z).filter (fun m => d ∣ m), hFun m =
      ∑ m ∈ (sMod z).filter (fun m => r ∣ m),
        (hFun m / selbergSum z) *
          ∑ d ∈ (sMod z).filter (fun d => r ∣ d ∧ d ∣ m), muSign d := by
    trans (∑ d ∈ (sMod z).filter (fun d => r ∣ d),
        ∑ m ∈ (sMod z).filter (fun m => d ∣ m), (muSign d * hFun m) / selbergSum z)
    · apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    trans (∑ d ∈ sMod z, ∑ m ∈ sMod z,
        if r ∣ d ∧ d ∣ m then (muSign d * hFun m) / selbergSum z else 0)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hrd
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        simp [hrd]
      · simp [hrd]
    rw [Finset.sum_comm]
    trans (∑ m ∈ (sMod z).filter (fun m => r ∣ m),
        ∑ d ∈ (sMod z).filter (fun d => r ∣ d ∧ d ∣ m), (muSign d * hFun m) / selbergSum z)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs with hrm
      · rw [Finset.sum_filter]
      · apply Finset.sum_eq_zero
        intro d _
        split_ifs with hd
        · exact absurd (hd.1.trans hd.2) hrm
        · rfl
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hswap]
  have hinner : ∀ m ∈ (sMod z).filter (fun m => r ∣ m),
      ∑ d ∈ (sMod z).filter (fun d => r ∣ d ∧ d ∣ m), muSign d =
        if m = r then muSign r else 0 := by
    intro m hm
    have hm1 := Finset.mem_filter.mp hm
    have hm2 := Finset.mem_filter.mp hm1.1
    have hrm : r ∣ m := hm1.2
    have hmsf : Squarefree m := hm2.2.1
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm2.1).1
    have hr0 : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hmul : r * (m / r) = m := Nat.mul_div_cancel' hrm
    have hksf : Squarefree (m / r) := hmsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hrm)
    have hcop_rk : Nat.Coprime r (m / r) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hmsf)).1
    have hbij : ∑ d ∈ (sMod z).filter (fun d => r ∣ d ∧ d ∣ m), muSign d =
        ∑ t ∈ (m / r).divisors, muSign r * muSign t := by
      apply Finset.sum_bij (fun d _ => d / r)
      · intro d hd
        have hd1 := Finset.mem_filter.mp hd
        have hdm : d ∣ m := hd1.2.2
        have hrd : r ∣ d := hd1.2.1
        rw [Nat.mem_divisors]
        refine ⟨?_, hksf.ne_zero⟩
        have h1 : r * (d / r) ∣ r * (m / r) := by
          rw [Nat.mul_div_cancel' hrd, hmul]
          exact hdm
        exact (Nat.mul_dvd_mul_iff_left hr0).mp h1
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 : r * (d₁ / r) = d₁ := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2.1
        have h2 : r * (d₂ / r) = d₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2.1
        rw [← h1, ← h2, heq]
      · intro t ht
        have htk : t ∣ m / r := (Nat.mem_divisors.mp ht).1
        have hrtm : r * t ∣ m := by
          rw [← hmul]
          exact Nat.mul_dvd_mul_left r htk
        have hrt_pos : 0 < r * t := Nat.pos_of_dvd_of_pos hrtm hm0
        have hrt_le : r * t ≤ z := (Nat.le_of_dvd hm0 hrtm).trans (Finset.mem_Icc.mp hm2.1).2
        refine ⟨r * t, ?_, Nat.mul_div_cancel_left t hr0⟩
        simp only [sMod, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨hrt_pos, hrt_le⟩, hmsf.squarefree_of_dvd hrtm,
          hm2.2.2.coprime_dvd_left hrtm⟩, dvd_mul_right r t, hrtm⟩
      · intro d hd
        have hd1 := Finset.mem_filter.mp hd
        have hrd : r ∣ d := hd1.2.1
        have hdm : d ∣ m := hd1.2.2
        have hmul_d : r * (d / r) = d := Nat.mul_div_cancel' hrd
        have ht0 : d / r ≠ 0 := by
          intro h
          rw [h, mul_zero] at hmul_d
          exact (Finset.mem_filter.mp hd1.1).2.1.ne_zero hmul_d.symm
        have hcop_rt : Nat.Coprime r (d / r) :=
          (Nat.squarefree_mul_iff.mp (hmul_d.symm ▸ (Finset.mem_filter.mp hd1.1).2.1)).1
        conv_lhs => rw [← hmul_d]
        exact muSign_mul_of_coprime hr0.ne' ht0 hcop_rt
    rw [hbij, ← Finset.mul_sum, sum_muSign_divisors hksf]
    have hiff : m / r = 1 ↔ m = r := by
      constructor
      · intro h
        rw [h, mul_one] at hmul
        exact hmul.symm
      · intro h
        subst h
        exact Nat.div_self hr0
    by_cases hmr : m = r
    · rw [if_pos (hiff.mpr hmr), if_pos hmr, mul_one]
    · rw [if_neg (mt hiff.mp hmr), if_neg hmr, mul_zero]
  have hcongr : ∑ m ∈ (sMod z).filter (fun m => r ∣ m),
      (hFun m / selbergSum z) *
        ∑ d ∈ (sMod z).filter (fun d => r ∣ d ∧ d ∣ m), muSign d =
      ∑ m ∈ (sMod z).filter (fun m => r ∣ m),
        if m = r then (hFun m / selbergSum z) * muSign r else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [hinner m hm]
    split_ifs <;> ring
  rw [hcongr, Finset.sum_ite_eq']
  have hrm : r ∈ (sMod z).filter (fun m => r ∣ m) := by
    simp [hr]
  rw [if_pos hrm]
  ring

private lemma selberg_quadratic_form {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z,
      selbergLam z d₁ * selbergLam z d₂ * gFun (Nat.lcm d₁ d₂) = 1 / selbergSum z := by
  have hSpos : 0 < selbergSum z := selbergSum_pos hz
  have hterm : ∀ d₁ ∈ sMod z, ∀ d₂ ∈ sMod z,
      selbergLam z d₁ * selbergLam z d₂ * gFun (Nat.lcm d₁ d₂) =
      ∑ r ∈ sMod z, if r ∣ d₁ ∧ r ∣ d₂ then
        (1 / hFun r) * (selbergLam z d₁ * gFun d₁) * (selbergLam z d₂ * gFun d₂) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := Finset.mem_filter.mp hd₁
    have h2 := Finset.mem_filter.mp hd₂
    have hsf1 : Squarefree d₁ := h1.2.1
    have hsf2 : Squarefree d₂ := h2.2.1
    have hgsf : Squarefree (Nat.gcd d₁ d₂) := hsf1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hgcop : Nat.Coprime (Nat.gcd d₁ d₂) 6 := h1.2.2.coprime_dvd_left (Nat.gcd_dvd_left d₁ d₂)
    rw [gFun_lcm hsf1 hsf2]
    have hinv : 1 / gFun (Nat.gcd d₁ d₂) = ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (1 / hFun r) :=
      (sum_inv_hFun_divisors hgsf hgcop).symm
    have hsub : (Nat.gcd d₁ d₂).divisors = (sMod z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r
      simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, sMod, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, _⟩
        have hd1_icc := Finset.mem_Icc.mp h1.1
        refine ⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 hd1_icc.1,
          (Nat.le_of_dvd hd1_icc.1 hr1).trans hd1_icc.2⟩,
          hsf1.squarefree_of_dvd hr1, h1.2.2.coprime_dvd_left hr1⟩, hr1, hr2⟩
      · rintro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, hgsf.ne_zero⟩
    rw [← Finset.sum_filter, ← hsub]
    calc
      selbergLam z d₁ * selbergLam z d₂ * (gFun d₁ * gFun d₂ / gFun (Nat.gcd d₁ d₂))
        = (1 / gFun (Nat.gcd d₁ d₂)) *
          ((selbergLam z d₁ * gFun d₁) * (selbergLam z d₂ * gFun d₂)) := by ring
      _ = (∑ r ∈ (Nat.gcd d₁ d₂).divisors, (1 / hFun r)) *
          ((selbergLam z d₁ * gFun d₁) * (selbergLam z d₂ * gFun d₂)) := by rw [hinv]
      _ = ∑ r ∈ (Nat.gcd d₁ d₂).divisors,
          (1 / hFun r) * (selbergLam z d₁ * gFun d₁) * (selbergLam z d₂ * gFun d₂) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r _
          ring
  calc
    ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z,
        selbergLam z d₁ * selbergLam z d₂ * gFun (Nat.lcm d₁ d₂)
      = ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z, ∑ r ∈ sMod z,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (1 / hFun r) * (selbergLam z d₁ * gFun d₁) * (selbergLam z d₂ * gFun d₂)
          else 0 := by
          apply Finset.sum_congr rfl
          intro d₁ hd₁
          apply Finset.sum_congr rfl
          intro d₂ hd₂
          exact hterm d₁ hd₁ d₂ hd₂
    _ = ∑ r ∈ sMod z, (1 / hFun r) *
          (∑ d ∈ (sMod z).filter (fun d => r ∣ d), selbergLam z d * gFun d) *
          (∑ d ∈ (sMod z).filter (fun d => r ∣ d), selbergLam z d * gFun d) := by
          rw [Finset.sum_comm]
          trans (∑ d₂ ∈ sMod z, ∑ r ∈ sMod z, ∑ d₁ ∈ sMod z,
            if r ∣ d₁ ∧ r ∣ d₂ then
              (1 / hFun r) * (selbergLam z d₁ * gFun d₁) * (selbergLam z d₂ * gFun d₂)
            else 0)
          · apply Finset.sum_congr rfl
            intro d₂ _
            exact Finset.sum_comm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d₂ _
          split_ifs with hr2
          · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d₁ _
            simp [hr2]
          · apply Finset.sum_eq_zero
            intro d₁ _
            simp [hr2]
    _ = ∑ r ∈ sMod z, hFun r / (selbergSum z) ^ 2 := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [selberg_u_eval hz hr]
          have hhr : hFun r ≠ 0 := (hFun_pos (Finset.mem_filter.mp hr).2.2).ne'
          have hmu2 : muSign r * muSign r = 1 := by
            unfold muSign
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
          have hS0 : selbergSum z ≠ 0 := hSpos.ne'
          field_simp
          rw [sq, hmu2]
    _ = (∑ r ∈ sMod z, hFun r) / (selbergSum z) ^ 2 := by rw [Finset.sum_div]
    _ = 1 / selbergSum z := by
          change selbergSum z / (selbergSum z) ^ 2 = 1 / selbergSum z
          field_simp [hSpos.ne']

/-- Number of roots of `x * (x + a) * (x + 6) = 0` in `ZMod p` for prime `p >= 5` and `a in {2, 4}`. -/
private lemma card_roots_prime {p a : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a = 2 ∨ a = 4) :
    ((Finset.univ : Finset (ZMod p)).filter
      (fun r => r * (r + (a : ZMod p)) * (r + (6 : ZMod p)) = 0)).card = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hset : (Finset.univ : Finset (ZMod p)).filter
      (fun r => r * (r + (a : ZMod p)) * (r + (6 : ZMod p)) = 0) =
      {(0 : ZMod p), -(a : ZMod p), -(6 : ZMod p)} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero]
    constructor
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (neg_add_cancel _))
      · exact Or.inr (neg_add_cancel _)
  rw [hset]
  have hnd : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk1 hk2 h
    have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
    have hle : p ≤ k := Nat.le_of_dvd hk1 hd
    omega
  have h12 : (0 : ZMod p) ≠ -(a : ZMod p) := by
    intro h
    have ha0 : (a : ZMod p) = 0 := by
      have := congrArg Neg.neg h
      simpa using this.symm
    rcases ha with rfl | rfl
    · exact hnd 2 (by decide) (by omega) ha0
    · exact hnd 4 (by decide) (by omega) ha0
  have h13 : (0 : ZMod p) ≠ -(6 : ZMod p) := by
    intro h
    have h60 : (6 : ZMod p) = 0 := by
      have := congrArg Neg.neg h
      simpa using this.symm
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h60
    have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hne6 : p ≠ 6 := by
      intro h6
      rw [h6] at hp
      exact absurd hp (by decide)
    have hp5eq : p = 5 := by omega
    rw [hp5eq] at hd
    exact absurd hd (by decide)
  have h23 : -(a : ZMod p) ≠ -(6 : ZMod p) := by
    intro h
    have hsub : ((6 - a : ℕ) : ZMod p) = 0 := by
      have h' : (a : ZMod p) = (6 : ZMod p) := neg_inj.mp h
      rcases ha with rfl | rfl
      · change (4 : ZMod p) = 0
        have h2 : (2 : ZMod p) = (6 : ZMod p) := by simpa using h'
        have : (6 : ZMod p) - (2 : ZMod p) = (4 : ZMod p) := by norm_num
        rw [← this, ← h2, sub_self]
      · change (2 : ZMod p) = 0
        have h4 : (4 : ZMod p) = (6 : ZMod p) := by simpa using h'
        have : (6 : ZMod p) - (4 : ZMod p) = (2 : ZMod p) := by norm_num
        rw [← this, ← h4, sub_self]
    rcases ha with rfl | rfl
    · exact hnd 4 (by decide) (by omega) hsub
    · exact hnd 2 (by decide) (by omega) hsub
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

private lemma card_roots_zmod_congr {n₁ n₂ a : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂) :
    ((Finset.univ : Finset (ZMod n₁)).filter
      (fun r => r * (r + (a : ZMod n₁)) * (r + (6 : ZMod n₁)) = 0)).card =
    ((Finset.univ : Finset (ZMod n₂)).filter
      (fun r => r * (r + (a : ZMod n₂)) * (r + (6 : ZMod n₂)) = 0)).card := by
  subst h
  rfl

/-- Number of roots of `x * (x + a) * (x + 6) = 0` in `ZMod m` for squarefree `m` coprime to `6`. -/
private lemma card_roots_zmod {m a : ℕ} [NeZero m] (hm : Squarefree m) (hcop6 : Nat.Coprime m 6)
    (ha : a = 2 ∨ a = 4) :
    ((Finset.univ : Finset (ZMod m)).filter
      (fun r => r * (r + (a : ZMod m)) * (r + (6 : ZMod m)) = 0)).card =
      3 ^ m.primeFactors.card := by
  induction hn : m.primeFactors.card generalizing m with
  | zero =>
    have hm0 : m ≠ 0 := hm.ne_zero
    have hm1 : m = 1 := by
      by_contra h1
      have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      have := hne.card_pos
      omega
    rw [card_roots_zmod_congr (a := a) hm1]
    rcases ha with rfl | rfl <;> decide
  | succ k ih =>
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hcop6 hp
    let m' := m / p
    have hmul : p * m' = m := Nat.mul_div_cancel' hpm
    have hm'sf : Squarefree m' := hm.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm)
    have hcop_pm' : Nat.Coprime p m' := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hm)).1
    have hm'cop6 : Nat.Coprime m' 6 := hcop6.coprime_dvd_left (Nat.div_dvd_of_dvd hpm)
    have : NeZero p := ⟨hpr.ne_zero⟩
    have : NeZero m' := ⟨hm'sf.ne_zero⟩
    have : NeZero (p * m') := ⟨Nat.mul_ne_zero hpr.ne_zero hm'sf.ne_zero⟩
    have hcard_m' : m'.primeFactors.card = k := by
      have hpf : m.primeFactors = {p} ∪ m'.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul hpr.ne_zero hm'sf.ne_zero, hpr.primeFactors]
      have hdisj : Disjoint ({p} : Finset ℕ) m'.primeFactors := by
        rw [← hpr.primeFactors]
        exact hcop_pm'.disjoint_primeFactors
      have hc := Finset.card_union_of_disjoint hdisj
      rw [← hpf, Finset.card_singleton] at hc
      omega
    have hih := ih hm'sf hm'cop6 hcard_m'
    let e := ZMod.chineseRemainder hcop_pm'
    have heq_card :
        ((Finset.univ : Finset (ZMod (p * m'))).filter
          (fun r => r * (r + (a : ZMod (p * m'))) * (r + (6 : ZMod (p * m'))) = 0)).card =
        ((Finset.univ : Finset (ZMod p)).filter
          (fun r => r * (r + (a : ZMod p)) * (r + (6 : ZMod p)) = 0)).card *
        ((Finset.univ : Finset (ZMod m')).filter
          (fun r => r * (r + (a : ZMod m')) * (r + (6 : ZMod m')) = 0)).card := by
      rw [← Finset.card_product]
      apply Finset.card_bij (fun r _ => e r)
      · intro r hr
        have h0 : r * (r + (a : ZMod (p * m'))) * (r + (6 : ZMod (p * m'))) = 0 :=
          (Finset.mem_filter.mp hr).2
        have hmap := congrArg e h0
        simp only [map_mul, map_add, map_natCast, map_ofNat, map_zero] at hmap
        have h1 : (e r).1 * ((e r).1 + (a : ZMod p)) * ((e r).1 + (6 : ZMod p)) = 0 := by
          simpa using congrArg Prod.fst hmap
        have h2 : (e r).2 * ((e r).2 + (a : ZMod m')) * ((e r).2 + (6 : ZMod m')) = 0 := by
          simpa using congrArg Prod.snd hmap
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · intro r₁ _ r₂ _ h
        exact e.injective h
      · intro q hq
        have hq' := Finset.mem_product.mp hq
        have h1 := (Finset.mem_filter.mp hq'.1).2
        have h2 := (Finset.mem_filter.mp hq'.2).2
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        apply e.injective
        simp only [map_mul, map_add, map_natCast, map_ofNat, map_zero, e.apply_symm_apply]
        exact Prod.ext (by simpa using h1) (by simpa using h2)
    rw [card_roots_zmod_congr (a := a) hmul.symm, heq_card, card_roots_prime hpr hp5 ha, hih,
      pow_succ']

/-- Residue class count in `Icc X (2*X)` is within `1` of `(X + 1) / m`. -/
private lemma card_mod_class_Icc {m X : ℕ} (hm : 0 < m) (r : ZMod m) :
    |(((Finset.Icc X (2 * X)).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ) -
      ((X + 1 : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  let c : ℕ := (r - (X : ZMod m)).val
  have hc : c < m := ZMod.val_lt _
  have hcard_eq :
      ((Finset.Icc X (2 * X)).filter (fun n : ℕ => (n : ZMod m) = r)).card =
      ((Finset.range (X + 1)).filter (fun t => t % m = c)).card := by
    apply Finset.card_bij (fun n _ => n - X)
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have h_icc := Finset.mem_Icc.mp hn'.1
      have hnt : n = X + (n - X) := (Nat.add_sub_of_le h_icc.1).symm
      have hz : ((n - X : ℕ) : ZMod m) = r - (X : ZMod m) := by
        have hcast : ((X + (n - X) : ℕ) : ZMod m) = r := hnt ▸ hn'.2
        rw [Nat.cast_add] at hcast
        exact eq_sub_of_add_eq' hcast
      have hmod : (n - X) % m = c := by
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast] at hval
        exact hval
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
      omega
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have ht_lt : t < X + 1 := Finset.mem_range.mp ht'.1
      refine ⟨X + t, ?_, Nat.add_sub_cancel_left X t⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have htz : (t : ZMod m) = r - (X : ZMod m) := by
        have : (t : ZMod m) = ((t % m : ℕ) : ZMod m) := by
          rw [ZMod.natCast_mod]
        rw [this, ht'.2]
        exact ZMod.natCast_zmod_val _
      rw [Nat.cast_add, htz, add_sub_cancel]
  rw [hcard_eq]
  let F := (Finset.range (X + 1)).filter (fun t => t % m = c)
  have hlo : (X + 1) / m ≤ F.card := by
    rw [← Finset.card_range ((X + 1) / m)]
    apply Finset.card_le_card_of_injOn (fun q => m * q + c)
    · intro q hq
      have hq' : q < (X + 1) / m := Finset.mem_range.mp hq
      have hlt : m * q + c < X + 1 := by
        have h1 : m * (q + 1) ≤ m * ((X + 1) / m) := Nat.mul_le_mul_left m hq'
        have h2 : m * ((X + 1) / m) ≤ X + 1 := Nat.mul_div_le (X + 1) m
        nlinarith
      have hmod : (m * q + c) % m = c := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmod⟩
    · intro q₁ _ q₂ _ heq
      dsimp only at heq
      have h1 : m * q₁ = m * q₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hm h1
  have hhi : F.card ≤ (X + 1) / m + 1 := by
    rw [← Finset.card_range ((X + 1) / m + 1)]
    apply Finset.card_le_card_of_injOn (fun t => t / m)
    · intro t ht
      have ht' : t < X + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht'.le))
    · intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      have h1 : t₁ % m = c := (Finset.mem_filter.mp ht₁).2
      have h2 : t₂ % m = c := (Finset.mem_filter.mp ht₂).2
      have hd1 := Nat.div_add_mod t₁ m
      have hd2 := Nat.div_add_mod t₂ m
      rw [← hd1, ← hd2, h1, h2, heq]
  have hq_le : (((X + 1) / m : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (X + 1) m)
  have hq_ge : ((X + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (((X + 1) / m : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    have hlt : X + 1 < ((X + 1) / m + 1) * m := by
      have h := Nat.lt_div_mul_add (a := X + 1) hm
      nlinarith
    exact_mod_cast hlt.le
  have hlo_r : (((X + 1) / m : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hlo
  have hhi_r : (F.card : ℝ) ≤ (((X + 1) / m : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-- Congruence count in `Icc X (2*X)` for `m | n * (n + a) * (n + 6)` equals
`(X + 1) * gFun m` up to error at most `3 ^ omega(m)`. -/
private lemma card_div_triple_approx {m a X : ℕ} (hm : Squarefree m) (hcop6 : Nat.Coprime m 6)
    (ha : a = 2 ∨ a = 4) :
    |(((Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + a) * (n + 6))).card : ℝ) -
      ((X + 1 : ℕ) : ℝ) * gFun m| ≤ (3 : ℝ) ^ m.primeFactors.card := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have : NeZero m := ⟨hm.ne_zero⟩
  let R := (Finset.univ : Finset (ZMod m)).filter
    (fun r => r * (r + (a : ZMod m)) * (r + (6 : ZMod m)) = 0)
  have hRcard : R.card = 3 ^ m.primeFactors.card := card_roots_zmod hm hcop6 ha
  have hpart :
      ((Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + a) * (n + 6))).card =
      ∑ r ∈ R, ((Finset.Icc X (2 * X)).filter (fun n : ℕ => (n : ZMod m) = r)).card := by
    have hbi :
        (Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + a) * (n + 6)) =
        R.biUnion (fun r => (Finset.Icc X (2 * X)).filter (fun n : ℕ => (n : ZMod m) = r)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h_icc, hdvd⟩
        refine ⟨(n : ZMod m), ?_, h_icc, rfl⟩
        have h0 : ((n * (n + a) * (n + 6) : ℕ) : ZMod m) = 0 :=
          (ZMod.natCast_eq_zero_iff _ m).mpr hdvd
        simpa [Nat.cast_mul, Nat.cast_add] using h0
      · rintro ⟨r, hr, h_icc, rfl⟩
        refine ⟨h_icc, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Nat.cast_mul, Nat.cast_add] using hr
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  rw [hpart, Nat.cast_sum]
  have hmain : ((X + 1 : ℕ) : ℝ) * gFun m = ∑ _r ∈ R, ((X + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard]
    unfold gFun
    push_cast
    ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ R, ((((Finset.Icc X (2 * X)).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ) -
        ((X + 1 : ℕ) : ℝ) / (m : ℝ))|
      ≤ ∑ r ∈ R, |((((Finset.Icc X (2 * X)).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ) -
        ((X + 1 : ℕ) : ℝ) / (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact card_mod_class_Icc hm_pos r
    _ = (3 : ℝ) ^ m.primeFactors.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hRcard]
        push_cast
        rfl

/-- Selberg upper bound for prime triples `(p, p + a, p + 6)` in `[X, 2X]`. -/
private lemma tripleFinset_card_le {a X z : ℕ} (ha : a = 2 ∨ a = 4) (hz1 : 1 ≤ z) (hzX : z < X) :
    ((tripleFinset a X).card : ℝ) ≤
      ((X + 1 : ℕ) : ℝ) / selbergSum z + (z : ℝ) ^ 4 := by
  classical
  have hpt : ∀ p ∈ tripleFinset a X,
      (1 : ℝ) = (∑ d ∈ (sMod z).filter (fun d => d ∣ p * (p + a) * (p + 6)),
        selbergLam z d) ^ 2 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_icc := Finset.mem_Icc.mp hp'.1
    have hp1 : p.Prime := hp'.2.2.1
    have hp2 : (p + a).Prime := hp'.2.2.2.1
    have hp3 : (p + 6).Prime := hp'.2.2.2.2
    have hfilt : (sMod z).filter (fun d => d ∣ p * (p + a) * (p + 6)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hd_s, hd_dvd⟩
        by_contra hd1
        have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd_s).1
        have hq : d.minFac.Prime := Nat.minFac_prime hd1
        have hqd : d.minFac ∣ d := Nat.minFac_dvd d
        have hq_le : d.minFac ≤ z := (Nat.le_of_dvd hd_icc.1 hqd).trans hd_icc.2
        have hq_prod : d.minFac ∣ p * (p + a) * (p + 6) := hqd.trans hd_dvd
        rcases hq.dvd_mul.mp hq_prod with h12 | h3
        · rcases hq.dvd_mul.mp h12 with h1 | h2
          · have heq := (Nat.prime_dvd_prime_iff_eq hq hp1).mp h1
            omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hq hp2).mp h2
            omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hq hp3).mp h3
          omega
      · rintro rfl
        exact ⟨one_mem_sMod hz1, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, selbergLam_one hz1, one_pow]
  have hstep1 : ((tripleFinset a X).card : ℝ) ≤
      ∑ n ∈ Finset.Icc X (2 * X),
        (∑ d ∈ (sMod z).filter (fun d => d ∣ n * (n + a) * (n + 6)), selbergLam z d) ^ 2 := by
    calc
      ((tripleFinset a X).card : ℝ) = ∑ _p ∈ tripleFinset a X, (1 : ℝ) := by simp
      _ = ∑ p ∈ tripleFinset a X,
            (∑ d ∈ (sMod z).filter (fun d => d ∣ p * (p + a) * (p + 6)), selbergLam z d) ^ 2 := by
            apply Finset.sum_congr rfl hpt
      _ ≤ ∑ n ∈ Finset.Icc X (2 * X),
            (∑ d ∈ (sMod z).filter (fun d => d ∣ n * (n + a) * (n + 6)), selbergLam z d) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.filter_subset _ _
            · intro n _ _
              exact sq_nonneg _
  have hexpand :
      ∑ n ∈ Finset.Icc X (2 * X),
        (∑ d ∈ (sMod z).filter (fun d => d ∣ n * (n + a) * (n + 6)), selbergLam z d) ^ 2 =
      ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z, selbergLam z d₁ * selbergLam z d₂ *
        (((Finset.Icc X (2 * X)).filter
          (fun n => Nat.lcm d₁ d₂ ∣ n * (n + a) * (n + 6))).card : ℝ) := by
    have hsq : ∀ n ∈ Finset.Icc X (2 * X),
        (∑ d ∈ (sMod z).filter (fun d => d ∣ n * (n + a) * (n + 6)), selbergLam z d) ^ 2 =
        ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z,
          if Nat.lcm d₁ d₂ ∣ n * (n + a) * (n + 6) then
            selbergLam z d₁ * selbergLam z d₂
          else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      trans (∑ d₁ ∈ (sMod z).filter (fun d => d ∣ n * (n + a) * (n + 6)),
        ∑ d₂ ∈ (sMod z).filter (fun d => d ∣ n * (n + a) * (n + 6)),
          selbergLam z d₁ * selbergLam z d₂)
      · apply Finset.sum_congr rfl
        intro d₁ _
        rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₁ _
      split_ifs with h1
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d₂ _
        simp [Nat.lcm_dvd_iff, h1]
      · symm
        apply Finset.sum_eq_zero
        intro d₂ _
        simp [Nat.lcm_dvd_iff, h1]
    rw [Finset.sum_congr rfl hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₂ _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  rw [hexpand] at hstep1
  have hdecomp :
      ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z, selbergLam z d₁ * selbergLam z d₂ *
        (((Finset.Icc X (2 * X)).filter
          (fun n => Nat.lcm d₁ d₂ ∣ n * (n + a) * (n + 6))).card : ℝ)
      ≤ ((X + 1 : ℕ) : ℝ) / selbergSum z +
        ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z,
          (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := by
    have hmain : ((X + 1 : ℕ) : ℝ) / selbergSum z =
        ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z, selbergLam z d₁ * selbergLam z d₂ *
          (((X + 1 : ℕ) : ℝ) * gFun (Nat.lcm d₁ d₂)) := by
      rw [div_eq_mul_one_div, ← selberg_quadratic_form hz1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ _
      ring
    rw [hmain, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d₁ hd₁
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d₂ hd₂
    have h1 := Finset.mem_filter.mp hd₁
    have h2 := Finset.mem_filter.mp hd₂
    have hlsf : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hd12 : p * p ∣ d₁ * d₂ :=
        hdvd.trans (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
      have hdiv_or : p ∣ d₁ ∨ p ∣ d₂ := hp.dvd_mul.mp (dvd_of_mul_right_dvd hd12)
      -- Since p^2 | lcm(d₁, d₂), v_p(lcm) >= 2, so max(v_p(d₁), v_p(d₂)) >= 2
      have hl0 : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero h1.2.1.ne_zero h2.2.1.ne_zero
      have hpow : p ^ 2 ∣ Nat.lcm d₁ d₂ := by simpa [pow_two] using hdvd
      have hle2 : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
        (hp.pow_dvd_iff_le_factorization hl0).mp hpow
      rw [Nat.factorization_lcm h1.2.1.ne_zero h2.2.1.ne_zero, Finsupp.sup_apply] at hle2
      rcases le_max_iff.mp hle2 with h | h
      · have : p ^ 2 ∣ d₁ := (hp.pow_dvd_iff_le_factorization h1.2.1.ne_zero).mpr (by omega)
        exact h1.2.1 p (by simpa [pow_two] using this) |> hp.not_isUnit
      · have : p ^ 2 ∣ d₂ := (hp.pow_dvd_iff_le_factorization h2.2.1.ne_zero).mpr (by omega)
        exact h2.2.1 p (by simpa [pow_two] using this) |> hp.not_isUnit
    have hlcop6 : Nat.Coprime (Nat.lcm d₁ d₂) 6 := by
      exact (h1.2.2.mul_left h2.2.2).coprime_dvd_left
        (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
    have herr := card_div_triple_approx (X := X) hlsf hlcop6 ha
    have hlam1 : |selbergLam z d₁| ≤ 1 := abs_selbergLam_le_one hz1 hd₁
    have hlam2 : |selbergLam z d₂| ≤ 1 := abs_selbergLam_le_one hz1 hd₂
    have hpf_le : (Nat.lcm d₁ d₂).primeFactors.card ≤ d₁.primeFactors.card + d₂.primeFactors.card := by
      have hsub : (Nat.lcm d₁ d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := (Nat.dvd_of_mem_primeFactors hp).trans
          (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
        rcases hpr.dvd_mul.mp hdvd with h | h
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr, h, h1.2.1.ne_zero⟩)
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, h, h2.2.1.ne_zero⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hpow_le : (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card ≤
        (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hpf_le
    let err : ℝ :=
      (((Finset.Icc X (2 * X)).filter
        (fun n => Nat.lcm d₁ d₂ ∣ n * (n + a) * (n + 6))).card : ℝ) -
        ((X + 1 : ℕ) : ℝ) * gFun (Nat.lcm d₁ d₂)
    have hdiff :
        selbergLam z d₁ * selbergLam z d₂ * err ≤
        (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := by
      calc
        selbergLam z d₁ * selbergLam z d₂ * err
          ≤ |selbergLam z d₁ * selbergLam z d₂ * err| := le_abs_self _
        _ = |selbergLam z d₁| * |selbergLam z d₂| * |err| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by
            apply mul_le_mul (mul_le_mul hlam1 hlam2 (abs_nonneg _) zero_le_one) herr
              (abs_nonneg _) (by norm_num)
        _ = (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by ring
        _ ≤ (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := hpow_le
    dsimp only [err] at hdiff
    linarith
  have herr_z4 :
      ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z,
        (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card ≤ (z : ℝ) ^ 4 := by
    have h3le : ∀ d ∈ sMod z, (3 : ℝ) ^ d.primeFactors.card ≤ (z : ℝ) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hprod : (3 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
        conv_rhs => rw [← prod_primeFactors_eq_of_squarefree hd'.2.1]
        rw [Nat.cast_prod, ← Finset.prod_const]
        apply Finset.prod_le_prod
        · intro _ _; positivity
        · intro p hp
          have hp5 := prime_ge_five_of_coprime_six hd'.2.2 hp
          exact_mod_cast (by omega : 3 ≤ p)
      exact hprod.trans (by exact_mod_cast (Finset.mem_Icc.mp hd'.1).2)
    have hsum1 : ∑ d ∈ sMod z, (3 : ℝ) ^ d.primeFactors.card ≤ (z : ℝ) ^ 2 := by
      calc
        ∑ d ∈ sMod z, (3 : ℝ) ^ d.primeFactors.card
          ≤ ∑ _d ∈ sMod z, (z : ℝ) := Finset.sum_le_sum h3le
        _ = ((sMod z).card : ℝ) * (z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (z : ℝ) := by
            have hcard : (sMod z).card ≤ z := by
              calc (sMod z).card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = z := by simp
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (z : ℝ) ^ 2 := by ring
    calc
      ∑ d₁ ∈ sMod z, ∑ d₂ ∈ sMod z,
          (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card
        = (∑ d ∈ sMod z, (3 : ℝ) ^ d.primeFactors.card) *
          (∑ d ∈ sMod z, (3 : ℝ) ^ d.primeFactors.card) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro d₁ _
            rw [Finset.mul_sum]
      _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 :=
            mul_le_mul hsum1 hsum1 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = (z : ℝ) ^ 4 := by ring
  linarith

/-- Single-prime geometric cube bound: for prime `p >= 5`, the nonzero triples in `(Fin K)^3`
sum to at most `3 / (p - 3)`. -/
private lemma single_prime_cube_sum_le {p m : ℕ} (hp5 : 5 ≤ p) :
    ∑ v ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1))).filter
      (fun v => v.1.val + v.2.1.val + v.2.2.val ≠ 0),
      ((1 : ℝ) / (p : ℝ)) ^ (v.1.val + v.2.1.val + v.2.2.val) ≤ 3 / ((p : ℝ) - 3) := by
  let K := m + 1
  let B : Finset (Fin K × Fin K × Fin K) :=
    (Finset.univ : Finset (Fin K × Fin K × Fin K)).filter (fun v => v.1.val + v.2.1.val + v.2.2.val ≠ 0)
  have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  let q : ℝ := 1 / (p : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by linarith)]
    linarith
  have hsum_all :
      ∑ v ∈ (Finset.univ : Finset (Fin K × Fin K × Fin K)),
        q ^ (v.1.val + v.2.1.val + v.2.2.val) =
      (∑ i ∈ Finset.range K, q ^ i) ^ 3 := by
    rw [pow_three]
    have h1 : ∑ i ∈ Finset.range K, q ^ i = ∑ i : Fin K, q ^ i.val :=
      (Fin.sum_univ_eq_sum_range (fun i => q ^ i) K).symm
    rw [h1]
    simp only [Fintype.sum_prod_type, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hzero_mem : ((⟨0, Nat.succ_pos m⟩ : Fin K),
      (⟨0, Nat.succ_pos m⟩ : Fin K), (⟨0, Nat.succ_pos m⟩ : Fin K)) ∈
      (Finset.univ : Finset (Fin K × Fin K × Fin K)) := Finset.mem_univ _
  have hB_eq : B = (Finset.univ : Finset (Fin K × Fin K × Fin K)).erase
      ((⟨0, Nat.succ_pos m⟩ : Fin K),
       (⟨0, Nat.succ_pos m⟩ : Fin K), (⟨0, Nat.succ_pos m⟩ : Fin K)) := by
    ext ⟨i, j, k⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Prod.mk.injEq, Fin.ext_iff]
    omega
  have hsum_B :
      ∑ v ∈ B, q ^ (v.1.val + v.2.1.val + v.2.2.val) =
      (∑ i ∈ Finset.range K, q ^ i) ^ 3 - 1 := by
    rw [hB_eq, Finset.sum_erase_eq_sub hzero_mem, hsum_all]
    simp
  change ∑ v ∈ B, q ^ (v.1.val + v.2.1.val + v.2.2.val) ≤ 3 / ((p : ℝ) - 3)
  rw [hsum_B]
  have hgeom : ∑ i ∈ Finset.range K, q ^ i ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := by linarith
    rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
      have : q - 1 = -(1 - q) := by ring
      rw [this]; field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 K]) h1q.le
  have hgeom_nonneg : 0 ≤ ∑ i ∈ Finset.range K, q ^ i :=
    Finset.sum_nonneg (fun _ _ => pow_nonneg hq0 _)
  have hcube_le : (∑ i ∈ Finset.range K, q ^ i) ^ 3 ≤ (1 / (1 - q)) ^ 3 :=
    pow_le_pow_left₀ hgeom_nonneg hgeom 3
  have halg : (1 / (1 - q)) ^ 3 - 1 ≤ 3 / ((p : ℝ) - 3) := by
    dsimp only [q]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp3 : (p : ℝ) - 3 ≠ 0 := by linarith
    have h1mq : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
    rw [h1mq, one_div_div, div_pow]
    rw [sub_le_iff_le_add]
    rw [div_add_one hp3, div_le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) 3) (by linarith)]
    nlinarith
  linarith

/-- Inductive bound on triples `(a, b, c)` in `[1, m]^3` whose product has prime support `s`. -/
private lemma triple_sum_support_le (m : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    ∑ t ∈ ((Finset.Icc 1 m) ×ˢ ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m))).filter
      (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = s),
      (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) ≤
      ∏ p ∈ s, (3 : ℝ) / ((p : ℝ) - 3) := by
  let I := Finset.Icc 1 m
  let I3 := I ×ˢ (I ×ˢ I)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : I3.filter (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = ∅) ⊆ {(1, 1, 1)} := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp ht'.1).1
      have h23 := Finset.mem_product.mp (Finset.mem_product.mp ht'.1).2
      have h2 := Finset.mem_Icc.mp h23.1
      have h3 := Finset.mem_Icc.mp h23.2
      have hN1 : t.1 * t.2.1 * t.2.2 = 1 := by
        by_contra hne
        have hpos : 0 < t.1 * t.2.1 * t.2.2 := Nat.mul_pos (Nat.mul_pos h1.1 h2.1) h3.1
        have hnonempty : (t.1 * t.2.1 * t.2.2).primeFactors.Nonempty :=
          Nat.nonempty_primeFactors.mpr (by omega)
        rw [ht'.2] at hnonempty
        exact Finset.not_nonempty_empty hnonempty
      have hc1 : t.2.2 = 1 := Nat.eq_one_of_mul_eq_one_left hN1
      have hab : t.1 * t.2.1 = 1 := by simpa [hc1] using hN1
      have ha1 : t.1 = 1 := Nat.eq_one_of_mul_eq_one_right hab
      have hb1 : t.2.1 = 1 := Nat.eq_one_of_mul_eq_one_left hab
      simp [Prod.ext_iff, ha1, hb1, hc1]
    calc
      ∑ t ∈ I3.filter (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = ∅),
          (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
        ≤ ∑ t ∈ ({(1, 1, 1)} : Finset (ℕ × ℕ × ℕ)),
            (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _
          positivity
      _ = 1 := by simp
  | @insert p u hpu ih =>
    have hp_all := hs p (Finset.mem_insert_self p u)
    have hpr : p.Prime := hp_all.1
    have hp5 : 5 ≤ p := hp_all.2
    have hus : ∀ q ∈ u, q.Prime ∧ 5 ≤ q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let K := m + 1
    let B : Finset (Fin K × Fin K × Fin K) :=
      (Finset.univ : Finset (Fin K × Fin K × Fin K)).filter (fun v => v.1.val + v.2.1.val + v.2.2.val ≠ 0)
    let Fpu := I3.filter (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = insert p u)
    let Fu := I3.filter (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = u)
    have hfac_le : ∀ n : ℕ, n ∈ I → n.factorization p ≤ m := by
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hpow : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn'.1 (Nat.ordProj_dvd n p)
      have h2pow : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
      have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpr.two_le _
      omega
    let psi : ℕ × ℕ × ℕ → (Fin K × Fin K × Fin K) × (ℕ × ℕ × ℕ) :=
      fun t =>
        ((⟨min (t.1.factorization p) m, Nat.lt_succ_of_le (min_le_right _ _)⟩,
          ⟨min (t.2.1.factorization p) m, Nat.lt_succ_of_le (min_le_right _ _)⟩,
          ⟨min (t.2.2.factorization p) m, Nat.lt_succ_of_le (min_le_right _ _)⟩),
         (t.1 / p ^ (t.1.factorization p),
          t.2.1 / p ^ (t.2.1.factorization p),
          t.2.2 / p ^ (t.2.2.factorization p)))
    have hmaps : ∀ t ∈ Fpu, psi t ∈ B ×ˢ Fu := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have h1 := Finset.mem_product.mp ht'.1
      have h23 := Finset.mem_product.mp h1.2
      have haI : t.1 ∈ I := h1.1
      have hbI : t.2.1 ∈ I := h23.1
      have hcI : t.2.2 ∈ I := h23.2
      have ha_icc := Finset.mem_Icc.mp haI
      have hb_icc := Finset.mem_Icc.mp hbI
      have hc_icc := Finset.mem_Icc.mp hcI
      have ha0 : t.1 ≠ 0 := by omega
      have hb0 : t.2.1 ≠ 0 := by omega
      have hc0 : t.2.2 ≠ 0 := by omega
      have hN0 : t.1 * t.2.1 * t.2.2 ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero ha0 hb0) hc0
      have hpmem : p ∈ (t.1 * t.2.1 * t.2.2).primeFactors := by
        rw [ht'.2]; exact Finset.mem_insert_self p u
      have hpd : p ∣ t.1 * t.2.1 * t.2.2 := Nat.dvd_of_mem_primeFactors hpmem
      have hpos : 0 < (t.1 * t.2.1 * t.2.2).factorization p :=
        (hpr.dvd_iff_one_le_factorization hN0).mp hpd
      rw [Nat.factorization_mul (Nat.mul_ne_zero ha0 hb0) hc0,
        Nat.factorization_mul ha0 hb0] at hpos
      simp only [Finsupp.add_apply] at hpos
      have hBmem : (psi t).1 ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, psi,
          min_eq_left (hfac_le t.1 haI),
          min_eq_left (hfac_le t.2.1 hbI),
          min_eq_left (hfac_le t.2.2 hcI)]
        omega
      let a' := t.1 / p ^ (t.1.factorization p)
      let b' := t.2.1 / p ^ (t.2.1.factorization p)
      let c' := t.2.2 / p ^ (t.2.2.factorization p)
      have ha_eq : p ^ (t.1.factorization p) * a' = t.1 := Nat.mul_div_cancel' (Nat.ordProj_dvd t.1 p)
      have hb_eq : p ^ (t.2.1.factorization p) * b' = t.2.1 := Nat.mul_div_cancel' (Nat.ordProj_dvd t.2.1 p)
      have hc_eq : p ^ (t.2.2.factorization p) * c' = t.2.2 := Nat.mul_div_cancel' (Nat.ordProj_dvd t.2.2 p)
      have ha'I : a' ∈ I := by
        simp only [I, Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd ha_icc.1 (Nat.ordProj_dvd t.1 p)) (pow_pos hpr.pos _),
          (Nat.div_le_self _ _).trans ha_icc.2⟩
      have hb'I : b' ∈ I := by
        simp only [I, Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hb_icc.1 (Nat.ordProj_dvd t.2.1 p)) (pow_pos hpr.pos _),
          (Nat.div_le_self _ _).trans hb_icc.2⟩
      have hc'I : c' ∈ I := by
        simp only [I, Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hc_icc.1 (Nat.ordProj_dvd t.2.2 p)) (pow_pos hpr.pos _),
          (Nat.div_le_self _ _).trans hc_icc.2⟩
      have hN'0 : a' * b' * c' ≠ 0 :=
        (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp ha'I).1 (Finset.mem_Icc.mp hb'I).1)
          (Finset.mem_Icc.mp hc'I).1).ne'
      have hprod_eq : p ^ (t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p) *
          (a' * b' * c') = t.1 * t.2.1 * t.2.2 := by
        calc p ^ (t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p) * (a' * b' * c')
            = (p ^ (t.1.factorization p) * a') * (p ^ (t.2.1.factorization p) * b') *
              (p ^ (t.2.2.factorization p) * c') := by rw [pow_add, pow_add]; ring
          _ = t.1 * t.2.1 * t.2.2 := by rw [ha_eq, hb_eq, hc_eq]
      have hp_ndvd : ¬ p ∣ a' * b' * c' := by
        intro hd
        have h1 : p ∣ a' ∨ p ∣ b' ∨ p ∣ c' := by
          rcases hpr.dvd_mul.mp hd with h12 | h3
          · rcases hpr.dvd_mul.mp h12 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        rcases h1 with h1 | h2 | h3
        · exact Nat.not_dvd_ordCompl hpr ha0 h1
        · exact Nat.not_dvd_ordCompl hpr hb0 h2
        · exact Nat.not_dvd_ordCompl hpr hc0 h3
      have hpf_u : (a' * b' * c').primeFactors = u := by
        ext q
        constructor
        · intro hq
          have hqpr := Nat.prime_of_mem_primeFactors hq
          have hqd := Nat.dvd_of_mem_primeFactors hq
          have hqne : q ≠ p := fun h => hp_ndvd (h ▸ hqd)
          have hqN : q ∈ (t.1 * t.2.1 * t.2.2).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqpr, hqd.trans (hprod_eq ▸ dvd_mul_left _ _), hN0⟩
          rw [ht'.2, Finset.mem_insert] at hqN
          exact hqN.resolve_left hqne
        · intro hq
          have hqne : q ≠ p := fun h => hpu (h ▸ hq)
          have hqN : q ∈ (t.1 * t.2.1 * t.2.2).primeFactors := by
            rw [ht'.2]; exact Finset.mem_insert_of_mem hq
          have hqpr := Nat.prime_of_mem_primeFactors hqN
          have hqd := Nat.dvd_of_mem_primeFactors hqN
          rw [← hprod_eq] at hqd
          rcases hqpr.dvd_mul.mp hqd with hpow | hrest
          · have hqp := (Nat.prime_dvd_prime_iff_eq hqpr hpr).mp (hqpr.dvd_of_dvd_pow hpow)
            exact absurd hqp hqne
          · exact Nat.mem_primeFactors.mpr ⟨hqpr, hrest, hN'0⟩
      exact Finset.mem_product.mpr ⟨hBmem,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha'I, Finset.mem_product.mpr ⟨hb'I, hc'I⟩⟩, hpf_u⟩⟩
    have hinj : Set.InjOn psi (Fpu : Set (ℕ × ℕ × ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).1
      have h1_23 := Finset.mem_product.mp h1.2
      have h2_23 := Finset.mem_product.mp h2.2
      have he1 : t₁.1.factorization p = t₂.1.factorization p := by
        have h := congrArg (fun x => x.1.1.val) heq
        dsimp only [psi] at h
        rwa [min_eq_left (hfac_le t₁.1 h1.1), min_eq_left (hfac_le t₂.1 h2.1)] at h
      have he2 : t₁.2.1.factorization p = t₂.2.1.factorization p := by
        have h := congrArg (fun x => x.1.2.1.val) heq
        dsimp only [psi] at h
        rwa [min_eq_left (hfac_le t₁.2.1 h1_23.1), min_eq_left (hfac_le t₂.2.1 h2_23.1)] at h
      have he3 : t₁.2.2.factorization p = t₂.2.2.factorization p := by
        have h := congrArg (fun x => x.1.2.2.val) heq
        dsimp only [psi] at h
        rwa [min_eq_left (hfac_le t₁.2.2 h1_23.2), min_eq_left (hfac_le t₂.2.2 h2_23.2)] at h
      have hq1 : t₁.1 / p ^ (t₁.1.factorization p) = t₂.1 / p ^ (t₂.1.factorization p) :=
        congrArg (fun x => x.2.1) heq
      have hq2 : t₁.2.1 / p ^ (t₁.2.1.factorization p) = t₂.2.1 / p ^ (t₂.2.1.factorization p) :=
        congrArg (fun x => x.2.2.1) heq
      have hq3 : t₁.2.2 / p ^ (t₁.2.2.factorization p) = t₂.2.2 / p ^ (t₂.2.2.factorization p) :=
        congrArg (fun x => x.2.2.2) heq
      have hfst : t₁.1 = t₂.1 := by
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd t₁.1 p),
          ← Nat.mul_div_cancel' (Nat.ordProj_dvd t₂.1 p), hq1, he1]
      have hsnd1 : t₁.2.1 = t₂.2.1 := by
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd t₁.2.1 p),
          ← Nat.mul_div_cancel' (Nat.ordProj_dvd t₂.2.1 p), hq2, he2]
      have hsnd2 : t₁.2.2 = t₂.2.2 := by
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd t₁.2.2 p),
          ← Nat.mul_div_cancel' (Nat.ordProj_dvd t₂.2.2 p), hq3, he3]
      exact Prod.ext hfst (Prod.ext hsnd1 hsnd2)
    have hval : ∀ t ∈ Fpu,
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
        (((1 : ℝ) / (p : ℝ)) ^
          ((psi t).1.1.val + (psi t).1.2.1.val + (psi t).1.2.2.val)) *
        ((1 : ℝ) / (((psi t).2.1 : ℝ) * ((psi t).2.2.1 : ℝ) * ((psi t).2.2.2 : ℝ))) := by
      intro t ht
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
      have h23 := Finset.mem_product.mp h1.2
      have ha_eq : p ^ (t.1.factorization p) * (t.1 / p ^ (t.1.factorization p)) = t.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd t.1 p)
      have hb_eq : p ^ (t.2.1.factorization p) * (t.2.1 / p ^ (t.2.1.factorization p)) = t.2.1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd t.2.1 p)
      have hc_eq : p ^ (t.2.2.factorization p) * (t.2.2 / p ^ (t.2.2.factorization p)) = t.2.2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd t.2.2 p)
      have ha_r : (t.1 : ℝ) = (p : ℝ) ^ (t.1.factorization p) * ((t.1 / p ^ (t.1.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast ha_eq.symm
      have hb_r : (t.2.1 : ℝ) = (p : ℝ) ^ (t.2.1.factorization p) * ((t.2.1 / p ^ (t.2.1.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hb_eq.symm
      have hc_r : (t.2.2 : ℝ) = (p : ℝ) ^ (t.2.2.factorization p) * ((t.2.2 / p ^ (t.2.2.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hc_eq.symm
      dsimp only [psi]
      rw [min_eq_left (hfac_le t.1 h1.1),
        min_eq_left (hfac_le t.2.1 h23.1),
        min_eq_left (hfac_le t.2.2 h23.2),
        ha_r, hb_r, hc_r, one_div_pow, pow_add, pow_add]
      ring
    rw [Finset.prod_insert hpu]
    calc
      ∑ t ∈ Fpu, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
        = ∑ t ∈ Fpu,
            (((1 : ℝ) / (p : ℝ)) ^
              ((psi t).1.1.val + (psi t).1.2.1.val + (psi t).1.2.2.val)) *
            ((1 : ℝ) / (((psi t).2.1 : ℝ) * ((psi t).2.2.1 : ℝ) * ((psi t).2.2.2 : ℝ))) :=
          Finset.sum_congr rfl hval
      _ = ∑ z ∈ Fpu.image psi,
            (((1 : ℝ) / (p : ℝ)) ^ (z.1.1.val + z.1.2.1.val + z.1.2.2.val)) *
            ((1 : ℝ) / ((z.2.1 : ℝ) * (z.2.2.1 : ℝ) * (z.2.2.2 : ℝ))) :=
          (Finset.sum_image
            (f := fun z : (Fin K × Fin K × Fin K) × (ℕ × ℕ × ℕ) =>
              (((1 : ℝ) / (p : ℝ)) ^ (z.1.1.val + z.1.2.1.val + z.1.2.2.val)) *
              ((1 : ℝ) / ((z.2.1 : ℝ) * (z.2.2.1 : ℝ) * (z.2.2.2 : ℝ)))) hinj).symm
      _ ≤ ∑ z ∈ B ×ˢ Fu,
            (((1 : ℝ) / (p : ℝ)) ^ (z.1.1.val + z.1.2.1.val + z.1.2.2.val)) *
            ((1 : ℝ) / ((z.2.1 : ℝ) * (z.2.2.1 : ℝ) * (z.2.2.2 : ℝ))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro z hz
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
            exact hmaps t ht
          · intro _ _ _
            positivity
      _ = (∑ v ∈ B, ((1 : ℝ) / (p : ℝ)) ^ (v.1.val + v.2.1.val + v.2.2.val)) *
          (∑ t ∈ Fu, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.mul_sum]
      _ ≤ (3 / ((p : ℝ) - 3)) * ∏ q ∈ u, (3 : ℝ) / ((q : ℝ) - 3) := by
          have hp_le := single_prime_cube_sum_le (m := m) hp5
          have hu_le := ih hus
          have hp_nn : 0 ≤ ∑ v ∈ B, ((1 : ℝ) / (p : ℝ)) ^ (v.1.val + v.2.1.val + v.2.2.val) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          have hu_nn : 0 ≤ ∑ t ∈ Fu, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          exact mul_le_mul hp_le hu_le hu_nn (div_nonneg (by norm_num) (by linarith))

/-- Fiber bound: triples `(a, b, c)` in `[1, m]` coprime to `6` with `rad(a*b*c) = d`
contribute at most `hFun d`. -/
private lemma fiber_sum_le_hFun {m d : ℕ} (_hdsf : Squarefree d) (hdcop6 : Nat.Coprime d 6) :
    ∑ t ∈ (((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)) ×ˢ
        (((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)) ×ˢ
          ((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)))).filter
      (fun t => (∏ p ∈ (t.1 * t.2.1 * t.2.2).primeFactors, p) = d),
      (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) ≤ hFun d := by
  have hsub :
      (((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)) ×ˢ
        (((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)) ×ˢ
          ((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)))).filter
        (fun t => (∏ p ∈ (t.1 * t.2.1 * t.2.2).primeFactors, p) = d) ⊆
      ((Finset.Icc 1 m) ×ˢ ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m))).filter
        (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = d.primeFactors) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have h1 := Finset.mem_product.mp ht'.1
    have h23 := Finset.mem_product.mp h1.2
    have ha := (Finset.mem_filter.mp h1.1).1
    have hb := (Finset.mem_filter.mp h23.1).1
    have hc := (Finset.mem_filter.mp h23.2).1
    have hN0 : t.1 * t.2.1 * t.2.2 ≠ 0 :=
      (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1)
        (Finset.mem_Icc.mp hc).1).ne'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, ?_⟩
    rw [← ht'.2]
    ext q
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hqd, _⟩
      exact ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqd, hN0⟩),
        Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)⟩
    · rintro ⟨hq, hqd, _⟩
      exact ⟨hq, hqd.trans (Nat.prod_primeFactors_dvd _), hN0⟩
  calc
    ∑ t ∈ (((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)) ×ˢ
        (((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)) ×ˢ
          ((Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)))).filter
      (fun t => (∏ p ∈ (t.1 * t.2.1 * t.2.2).primeFactors, p) = d),
      (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
      ≤ ∑ t ∈ ((Finset.Icc 1 m) ×ˢ ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m))).filter
          (fun t => (t.1 * t.2.1 * t.2.2).primeFactors = d.primeFactors),
          (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro _ _ _
        positivity
    _ ≤ ∏ p ∈ d.primeFactors, (3 : ℝ) / ((p : ℝ) - 3) :=
        triple_sum_support_le m d.primeFactors
          (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, prime_ge_five_of_coprime_six hdcop6 hp⟩)
    _ = hFun d := rfl

/-- Lower bound on `selbergSum (m ^ 3)` via the cube of the coprime-to-6 harmonic sum. -/
private lemma cube_harmonic_le_selbergSum (m : ℕ) (_hm : 1 ≤ m) :
    (∑ a ∈ (Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6), (1 : ℝ) / (a : ℝ)) ^ 3 ≤
      selbergSum (m ^ 3) := by
  let A := (Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hcube : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 3 =
      ∑ t ∈ A ×ˢ (A ×ˢ A), (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
    rw [pow_three, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hcube]
  have hmap_mem : ∀ t ∈ A ×ˢ (A ×ˢ A), rad (t.1 * t.2.1 * t.2.2) ∈ sMod (m ^ 3) := by
    intro t ht
    have h1 := Finset.mem_filter.mp (Finset.mem_product.mp ht).1
    have h23 := Finset.mem_product.mp (Finset.mem_product.mp ht).2
    have h2 := Finset.mem_filter.mp h23.1
    have h3 := Finset.mem_filter.mp h23.2
    have ha := Finset.mem_Icc.mp h1.1
    have hb := Finset.mem_Icc.mp h2.1
    have hc := Finset.mem_Icc.mp h3.1
    let N := t.1 * t.2.1 * t.2.2
    have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos ha.1 hb.1) hc.1
    have hNle : N ≤ m ^ 3 := by
      calc N = t.1 * t.2.1 * t.2.2 := rfl
        _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul ha.2 hb.2) hc.2
        _ = m ^ 3 := by ring
    have hrad_dvd : rad N ∣ N := Nat.prod_primeFactors_dvd N
    have hrad_pos : 0 < rad N := Nat.pos_of_dvd_of_pos hrad_dvd hNpos
    have hrad_sf : Squarefree (rad N) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hpr_prod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert q u hqu ih =>
          rw [Finset.prod_insert hqu]
          have hqp := hs q (Finset.mem_insert_self q u)
          have hus : ∀ r ∈ u, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
          have hcop : Nat.Coprime q (∏ r ∈ u, r) := by
            apply Nat.Coprime.prod_right
            intro r hr
            exact (Nat.coprime_primes hqp (hus r hr)).mpr (fun h => hqu (h ▸ hr))
          exact Nat.squarefree_mul_iff.mpr ⟨hcop, hqp.squarefree, ih hus⟩
      exact hp.not_isUnit (hpr_prod N.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq) p hdvd)
    have hNcop6 : Nat.Coprime N 6 := (h1.2.mul_left h2.2).mul_left h3.2
    simp only [sMod, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrad_pos, (Nat.le_of_dvd hNpos hrad_dvd).trans hNle⟩, hrad_sf,
      hNcop6.coprime_dvd_left hrad_dvd⟩
  have hfiber :
      ∑ t ∈ A ×ˢ (A ×ˢ A), (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      ∑ d ∈ sMod (m ^ 3),
        ∑ t ∈ (A ×ˢ (A ×ˢ A)).filter (fun t => rad (t.1 * t.2.1 * t.2.2) = d),
          (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmap_mem _
  rw [hfiber]
  unfold selbergSum
  apply Finset.sum_le_sum
  intro d hd
  have hd' := Finset.mem_filter.mp hd
  exact fiber_sum_le_hFun hd'.2.1 hd'.2.2

/-- Harmonic sum lower bound: `log (N + 1) <= sum_{k=1}^N 1/k`. -/
private lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hn2.ne' hn1.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
      have heq : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hsum : ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) + 1 / ((n + 1 : ℕ) : ℝ) := by
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    rw [hsum]
    linarith

/-- Lower bound for the coprime-to-6 harmonic sum up to `m`. -/
private lemma harmonic_coprime_six_ge {m : ℕ} (hm : 13 ≤ m) :
    (1 / 12 : ℝ) * Real.log ((m : ℝ) / 6) ≤
      ∑ a ∈ (Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6), (1 : ℝ) / (a : ℝ) := by
  let N := (m - 1) / 6
  let A := (Finset.Icc 1 m).filter (fun n => Nat.Coprime n 6)
  have hN1 : (m : ℝ) / 6 ≤ ((N + 1 : ℕ) : ℝ) := by
    have hnat : m ≤ 6 * (N + 1) := by dsimp [N]; omega
    have hr : (m : ℝ) ≤ 6 * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog : Real.log ((m : ℝ) / 6) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hN1
  have hsub : (Finset.Icc 1 N).image (fun k => 6 * k + 1) ⊆ A := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hk' := Finset.mem_Icc.mp hk
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by dsimp [N] at hk'; omega⟩, ?_⟩
    have : Nat.Coprime (6 * k + 1) 6 := by
      rw [Nat.coprime_comm]
      simp
    exact this
  have hsum_ge :
      (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.Icc 1 N, (1 / 12 : ℝ) * (1 / (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((6 * k + 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hle : ((6 * k + 1 : ℕ) : ℝ) ≤ 12 * (k : ℝ) := by
              push_cast; linarith
            rw [show (1 / 12 : ℝ) * (1 / (k : ℝ)) = 1 / (12 * (k : ℝ)) by ring]
            exact one_div_le_one_div_of_le (by positivity) hle
      _ = ∑ a ∈ (Finset.Icc 1 N).image (fun k : ℕ => 6 * k + 1), (1 : ℝ) / (a : ℝ) := by
            symm
            apply Finset.sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ))
            intro k₁ _ k₂ _ heq
            dsimp only at heq
            omega
      _ ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro _ _ _
            positivity
  calc
    (1 / 12 : ℝ) * Real.log ((m : ℝ) / 6)
      ≤ (1 / 12 : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) := by linarith
    _ ≤ (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
        linarith [log_succ_le_harmonic N]
    _ ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := hsum_ge

/-- The count of prime triples `(p, p + a, p + 6)` in `[X, 2X]` is `o(scale X)`. -/
private lemma tendsto_triple_div_scale {a : ℕ} (ha : a = 2 ∨ a = 4) :
    Tendsto (fun X => ((tripleFinset a X).card : ℝ) / scale X) atTop (𝓝 0) := by
  have hlog_pos_ev : ∀ᶠ X : ℕ in atTop, 2 ^ 150 ≤ X := Filter.eventually_ge_atTop (2 ^ 150)
  have hbound : ∀ᶠ X : ℕ in atTop,
      0 ≤ ((tripleFinset a X).card : ℝ) / scale X ∧
      ((tripleFinset a X).card : ℝ) / scale X ≤ (10 ^ 10 : ℝ) / Real.log (X : ℝ) := by
    filter_upwards [hlog_pos_ev] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by
      have : 0 < X := lt_of_lt_of_le (by positivity) hX
      exact_mod_cast this
    have hX2 : (2 : ℝ) ≤ (X : ℝ) := by
      have : 2 ≤ X := le_trans (by decide) hX
      exact_mod_cast this
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hscale_pos : 0 < scale X := by
      unfold scale
      positivity
    refine ⟨div_nonneg (Nat.cast_nonneg _) hscale_pos.le, ?_⟩
    let L := Nat.log 2 X
    have hL150 : 150 ≤ L := by
      rw [← Nat.log_pow (by decide : 1 < 2) 150]
      exact Nat.log_mono_right hX
    let k := L / 15
    have hk10 : 10 ≤ k := by dsimp [k]; omega
    let m := 2 ^ k
    have hm13 : 13 ≤ m := by
      calc 13 ≤ 2 ^ 10 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk10
    have hm1 : 1 ≤ m := by omega
    let z := m ^ 3
    have hz1 : 1 ≤ z := one_le_pow₀ hm1
    have hm15_le : m ^ 15 ≤ X := by
      have h1 : m ^ 15 = 2 ^ (k * 15) := by dsimp [m]; rw [← pow_mul]
      rw [h1]
      have h2 : k * 15 ≤ L := Nat.div_mul_le_self L 15
      exact (Nat.pow_le_pow_right (by decide) h2).trans
        (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    have hzX : z < X := by
      have h1 : m ^ 3 < m ^ 15 := Nat.pow_lt_pow_right (by omega : 1 < m) (by decide)
      exact lt_of_lt_of_le h1 hm15_le
    have hselb := tripleFinset_card_le ha hz1 hzX
    -- Lower bound log(m/6) >= (1/40) * log X
    have hX_lt : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hL_le : L + 1 ≤ 15 * k + 15 := by dsimp [k]; omega
    have hlogX_le : Real.log (X : ℝ) ≤ (15 * k + 15 : ℝ) * Real.log 2 := by
      have hXle : (X : ℝ) ≤ (2 : ℝ) ^ (15 * k + 15) := by
        have hnat : X ≤ 2 ^ (15 * k + 15) :=
          hX_lt.le.trans (Nat.pow_le_pow_right (by decide) hL_le)
        exact_mod_cast hnat
      calc Real.log (X : ℝ) ≤ Real.log ((2 : ℝ) ^ (15 * k + 15)) :=
            Real.log_le_log hXpos hXle
        _ = (15 * k + 15 : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hlogm6 : (1 / 40 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((m : ℝ) / 6) := by
      have hm_r : (m : ℝ) = (2 : ℝ) ^ k := by dsimp [m]; push_cast; rfl
      have hlog6 : Real.log 6 ≤ 3 * Real.log 2 := by
        have : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        calc Real.log 6 ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by norm_num) this
          _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hkr : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
      rw [Real.log_div (by positivity) (by norm_num), hm_r, Real.log_pow]
      nlinarith
    have hS_lower : ((1 / 480 : ℝ) * Real.log (X : ℝ)) ^ 3 ≤ selbergSum z := by
      have h1 := harmonic_coprime_six_ge hm13
      have h2 := cube_harmonic_le_selbergSum m hm1
      have h3 : (1 / 480 : ℝ) * Real.log (X : ℝ) ≤ (1 / 12 : ℝ) * Real.log ((m : ℝ) / 6) := by
        linarith
      exact (pow_le_pow_left₀ (by positivity) (h3.trans h1) 3).trans h2
    have hterm1 : ((X + 1 : ℕ) : ℝ) / selbergSum z ≤
        (5 * 10 ^ 8 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      have hX1 : ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by push_cast; linarith
      have hSpos : 0 < ((1 / 480 : ℝ) * Real.log (X : ℝ)) ^ 3 := by positivity
      calc
        ((X + 1 : ℕ) : ℝ) / selbergSum z
          ≤ (2 * (X : ℝ)) / (((1 / 480 : ℝ) * Real.log (X : ℝ)) ^ 3) :=
            div_le_div₀ (by positivity) hX1 hSpos hS_lower
        _ = (2 * 480 ^ 3 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by field_simp
        _ ≤ (5 * 10 ^ 8 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
    -- Upper bound z^4 <= (5 * 10^8) * X / (log X)^3 using z^4 * m^3 = m^15 <= X and exp(u) >= u^3 / 6
    have hterm2 : (z : ℝ) ^ 4 ≤ (5 * 10 ^ 8 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      have hz4m3 : (z : ℝ) ^ 4 * (m : ℝ) ^ 3 ≤ (X : ℝ) := by
        have hnat : z ^ 4 * m ^ 3 = m ^ 15 := by dsimp [z]; ring
        have hnat' : z ^ 4 * m ^ 3 ≤ X := hnat.symm ▸ hm15_le
        exact_mod_cast hnat'
      have hu : (1 / 6 : ℝ) * Real.log (X : ℝ) ≤ 3 * (k : ℝ) * Real.log 2 := by
        have hkr : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith
      have hexp_ge : ((1 / 6 : ℝ) * Real.log (X : ℝ)) ^ 3 / 6 ≤ (m : ℝ) ^ 3 := by
        have hm3_eq : (m : ℝ) ^ 3 = Real.exp (3 * (k : ℝ) * Real.log 2) := by
          dsimp [m]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          push_cast
          ring
        rw [hm3_eq]
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 6 : ℝ) * Real.log (X : ℝ)) 4
        have hterm3 : ((1 / 6 : ℝ) * Real.log (X : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤
            ∑ i ∈ Finset.range 4, ((1 / 6 : ℝ) * Real.log (X : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
          exact Finset.single_le_sum
            (f := fun i => ((1 / 6 : ℝ) * Real.log (X : ℝ)) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (by decide : 3 ∈ Finset.range 4)
        have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        rw [hfact3] at hterm3
        exact (hterm3.trans hsum).trans (Real.exp_le_exp.mpr hu)
      have hdenom_pos : 0 < ((1 / 6 : ℝ) * Real.log (X : ℝ)) ^ 3 / 6 := by positivity
      calc
        (z : ℝ) ^ 4 ≤ (X : ℝ) / (m : ℝ) ^ 3 := by
          rw [le_div_iff₀ (by positivity)]
          exact hz4m3
        _ ≤ (X : ℝ) / (((1 / 6 : ℝ) * Real.log (X : ℝ)) ^ 3 / 6) :=
          div_le_div_of_nonneg_left hXpos.le hdenom_pos hexp_ge
        _ = (1296 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by field_simp; ring
        _ ≤ (5 * 10 ^ 8 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
    have htotal : ((tripleFinset a X).card : ℝ) ≤
        (10 ^ 10 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      have : (5 * 10 ^ 8 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
          (5 * 10 ^ 8 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ≤
          (10 ^ 10 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      linarith
    calc
      ((tripleFinset a X).card : ℝ) / scale X
        ≤ ((10 ^ 10 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) / scale X :=
          div_le_div_of_nonneg_right htotal hscale_pos.le
      _ = (10 ^ 10 : ℝ) / Real.log (X : ℝ) := by
          unfold scale
          field_simp [hXpos.ne', hlogX_pos.ne']
  have htop : Tendsto (fun X : ℕ => (10 ^ 10 : ℝ) / Real.log (X : ℝ)) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hlog_top
  exact squeeze_zero' (hbound.mono (fun _ h => h.1)) (hbound.mono (fun _ h => h.2)) htop

private lemma gaps_two_eq_pairs_two {X : ℕ} (hX : 3 ≤ X) : gaps 2 X = pairs 2 X := by
  classical
  unfold gaps pairs cnt
  congr 1
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    have hp_odd : p % 2 = 1 := by
      rcases h3.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    intro hp1
    rcases hp1.eq_two_or_odd with h | h <;> omega

private lemma pairs_six_sub_gaps_six_bounds {X : ℕ} (hX : 5 ≤ X) :
    0 ≤ pairs 6 X - gaps 6 X ∧
    pairs 6 X - gaps 6 X ≤ ((tripleFinset 2 X).card : ℝ) + ((tripleFinset 4 X).card : ℝ) := by
  classical
  let P6 := (Finset.Icc X (2 * X)).filter (fun p => p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + 6).Prime ∧ True)
  let G6 := (Finset.Icc X (2 * X)).filter
    (fun p => p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + 6).Prime ∧ ∀ j : ℕ, 0 < j → j < 6 → ¬ (p + j).Prime)
  have hsub : G6 ⊆ P6 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, trivial⟩
  have hsdiff : P6 \ G6 ⊆ tripleFinset 2 X ∪ tripleFinset 4 X := by
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp
    have hpP := Finset.mem_filter.mp hp'.1
    have h_icc := Finset.mem_Icc.mp hpP.1
    have hnotG : ¬ ∀ j : ℕ, 0 < j → j < 6 → ¬ (p + j).Prime := by
      intro hall
      exact hp'.2 (Finset.mem_filter.mpr ⟨hpP.1, hpP.2.1, hpP.2.2.1, hpP.2.2.2.1, hall⟩)
    push Not at hnotG
    obtain ⟨j, hj1, hj6, hpj⟩ := hnotG
    have hp_odd : p % 2 = 1 := by
      rcases hpP.2.2.1.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hpj_odd : (p + j) % 2 = 1 := by
      rcases hpj.eq_two_or_odd with h | h
      · omega
      · exact h
    have hj_cases : j = 2 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpP.1, hpP.2.1, hpP.2.2.1, hpj, hpP.2.2.2.1⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpP.1, hpP.2.1, hpP.2.2.1, hpj, hpP.2.2.2.1⟩)
  have hP6 : pairs 6 X = (P6.card : ℝ) := by
    unfold pairs cnt
    congr 1
    congr 1
    ext p
    simp [P6]
  have hG6 : gaps 6 X = (G6.card : ℝ) := by
    unfold gaps cnt
    congr 1
  rw [hP6, hG6]
  have hle : G6.card ≤ P6.card := Finset.card_le_card hsub
  have hcard_diff : (P6.card : ℝ) - (G6.card : ℝ) = ((P6 \ G6).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub hle]
  refine ⟨by rw [hcard_diff]; positivity, ?_⟩
  rw [hcard_diff]
  have hcard_le : (P6 \ G6).card ≤ (tripleFinset 2 X).card + (tripleFinset 4 X).card :=
    (Finset.card_le_card hsdiff).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard_le

end OMA.Proof_mo_217526

open Filter Topology OMA.S_mo_217526 OMA.Proof_mo_217526

theorem OMA.solution : type_of% @OMA.S_mo_217526.main := by
  intro A hA h2 h6
  have htri2 : Tendsto (fun X => ((tripleFinset 2 X).card : ℝ) / scale X) atTop (𝓝 0) :=
    tendsto_triple_div_scale (Or.inl rfl)
  have htri4 : Tendsto (fun X => ((tripleFinset 4 X).card : ℝ) / scale X) atTop (𝓝 0) :=
    tendsto_triple_div_scale (Or.inr rfl)
  have hdiff : Tendsto (fun X => (pairs 6 X - gaps 6 X) / scale X) atTop (𝓝 0) := by
    have hsum : Tendsto (fun X =>
        (((tripleFinset 2 X).card : ℝ) + ((tripleFinset 4 X).card : ℝ)) / scale X)
        atTop (𝓝 0) := by
      have := htri2.add htri4
      rw [add_zero] at this
      exact this.congr (fun X => (add_div _ _ _).symm)
    have hlo : ∀ᶠ X : ℕ in atTop, 0 ≤ (pairs 6 X - gaps 6 X) / scale X := by
      filter_upwards [Filter.eventually_ge_atTop 5] with X hX
      have hscale : 0 ≤ scale X := by
        unfold scale
        positivity
      exact div_nonneg (pairs_six_sub_gaps_six_bounds hX).1 hscale
    have hhi : ∀ᶠ X : ℕ in atTop,
        (pairs 6 X - gaps 6 X) / scale X ≤
        (((tripleFinset 2 X).card : ℝ) + ((tripleFinset 4 X).card : ℝ)) / scale X := by
      filter_upwards [Filter.eventually_ge_atTop 5] with X hX
      have hscale : 0 ≤ scale X := by
        unfold scale
        positivity
      exact div_le_div_of_nonneg_right (pairs_six_sub_gaps_six_bounds hX).2 hscale
    exact squeeze_zero' hlo hhi hsum
  have hg6 : Tendsto (fun X => gaps 6 X / scale X) atTop (𝓝 (2 * A)) := by
    have hsub := h6.sub hdiff
    rw [sub_zero] at hsub
    refine hsub.congr (fun X => ?_)
    ring
  have hg2 : Tendsto (fun X => gaps 2 X / scale X) atTop (𝓝 A) := by
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with X hX
    rw [gaps_two_eq_pairs_two hX]
  have hquot : Tendsto (fun X => (gaps 6 X / scale X) / (gaps 2 X / scale X))
      atTop (𝓝 ((2 * A) / A)) := hg6.div hg2 hA.ne'
  rw [mul_div_cancel_right₀ 2 hA.ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hscale_ne : scale X ≠ 0 := by
    unfold scale
    positivity
  exact div_div_div_cancel_right₀ hscale_ne (gaps 6 X) (gaps 2 X)
