import GaussianIntegers

/-! At a split rational prime, the two places of the actual Gaussian number
field have completion residue fields isomorphic to the prime field. -/
namespace GaussianRank
open NumberField IsDedekindDomain
variable {p : ℕ} [Fact p.Prime]

private noncomputable def evalRoot (r : ZMod p) (hr : r^2 = -1) : 𝓞 K →+* ZMod p :=
  (Zsqrtd.lift (d:= -1) ⟨r,by simpa [pow_two] using hr⟩).comp integersEquiv.symm.toRingHom

private theorem evalRoot_mk (r : ZMod p) (hr : r^2 = -1) (a b : ℤ) :
    evalRoot r hr (integersEquiv ⟨a,b⟩) = (a:ZMod p)+b*r := by
  simp only [evalRoot,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rfl

private theorem evalRoot_surj (r : ZMod p) (hr : r^2 = -1) : Function.Surjective (evalRoot r hr) :=
  fun x => ⟨(x.val : 𝓞 K),by simp⟩

noncomputable def splitPlace (r : ZMod p) (hr : r^2 = -1) : HeightOneSpectrum (𝓞 K) where
  asIdeal := RingHom.ker (evalRoot r hr)
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    intro h
    have hm : (p : 𝓞 K) ∈ RingHom.ker (evalRoot r hr) := by
      rw [RingHom.mem_ker]; simp
    rw [h,Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm

/-- The field used by the registered Euler factor, at the place of a root. -/
noncomputable def splitResidueEquiv (r : ZMod p) (hr : r^2 = -1) :
    IsLocalRing.ResidueField ((splitPlace r hr).adicCompletionIntegers K) ≃+* ZMod p :=
  ((splitPlace r hr).residueFieldEquivAdicCompletionIntegers (K:=K)).symm.trans
    (RingHom.quotientKerEquivOfSurjective (evalRoot_surj r hr))

private theorem neg_root {r : ZMod p} (hr : r^2 = -1) : (-r)^2 = -1 := by simpa using hr

private noncomputable def evalPair (r : ZMod p) (hr : r^2 = -1) :=
  (evalRoot r hr).prod (evalRoot (-r) (neg_root hr))

private theorem pair_surjective (r : ZMod p) (hr : r^2 = -1) (ht : (2 : ZMod p) ≠ 0) :
    Function.Surjective (evalPair r hr) := by
  rintro ⟨x,y⟩
  have hr0 : r≠0 := by rintro rfl; simp at hr
  let a := (x+y)/2
  let b := (x-y)/(2*r)
  refine ⟨integersEquiv ⟨a.val,b.val⟩,Prod.ext ?_ ?_⟩
  · change evalRoot r hr _ = x
    rw [evalRoot_mk]
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [a,b]
    field_simp
    ring
  · change evalRoot (-r) (neg_root hr) _ = y
    rw [evalRoot_mk]
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [a,b]
    field_simp
    ring

private theorem split_intersection (r : ZMod p) (hr : r^2 = -1) (ht : (2:ZMod p)≠0) :
    (splitPlace r hr).asIdeal ⊓ (splitPlace (-r) (neg_root hr)).asIdeal =
      Ideal.span {(p:𝓞 K)} := by
  let A := Ideal.span {(p:𝓞 K)}
  have hA : A ≤ RingHom.ker (evalPair r hr) := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker,map_natCast]
    ext <;> simp
  let f := Ideal.Quotient.lift A (evalPair r hr) (fun _ hx => hA hx)
  have hc : Nat.card ((𝓞 K) ⧸ A) = p^2 := by
    change A.absNorm = _
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,QuadraticAlgebra.finrank_eq_two]
  have : Finite ((𝓞 K) ⧸ A) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hf : Function.Bijective f := (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨Ideal.Quotient.lift_surjective_of_surjective _ _ (pair_surjective r hr ht),
      by rw [hc,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]⟩
  have hk : RingHom.ker (evalPair r hr) = A := by
    refine le_antisymm (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (hf.1 ?_)) hA
    change f (Ideal.Quotient.mk A x) = f 0
    rw [map_zero]
    exact hx
  change _ = A
  rw [← hk]
  ext x
  change (_=0 ∧ _=0) ↔ (_,_)=(0,0)
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

/-- Exactly two places contain p. Both residue fields here are the residue
fields of the actual completed local rings used in the Euler product. -/
theorem split_places (hp : p%4=1) :
    ∃ v w : HeightOneSpectrum (𝓞 K), v≠w ∧
      (∀ u : HeightOneSpectrum (𝓞 K), (p:𝓞 K) ∈ u.asIdeal ↔ u=v ∨ u=w) ∧
      Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) ∧
      Nonempty (IsLocalRing.ResidueField (w.adicCompletionIntegers K) ≃+* ZMod p) := by
  obtain ⟨r,hsq⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have hr : r^2 = -1 := by simpa [pow_two] using hsq.symm
  have ht : (2:ZMod p)≠0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := (Fact.out : p.Prime).two_le
    omega
  let v := splitPlace r hr
  let w := splitPlace (-r) (neg_root hr)
  have hw : v≠w := by
    obtain ⟨x,hx⟩ := pair_surjective r hr ht (0,1)
    have hvx : x ∈ v.asIdeal := congrArg Prod.fst hx
    intro he
    rw [he] at hvx
    have hwx : evalRoot (-r) (neg_root hr) x = 1 := congrArg Prod.snd hx
    exact zero_ne_one ((show evalRoot (-r) (neg_root hr) x = 0 from hvx).symm.trans hwx)
  refine ⟨v,w,hw,?_,⟨splitResidueEquiv _ _⟩,⟨splitResidueEquiv _ _⟩⟩
  intro u
  constructor
  · intro hu
    have hle : v.asIdeal*w.asIdeal ≤ u.asIdeal := Ideal.mul_le_inf.trans
      ((split_intersection r hr ht) ▸ (Ideal.span_singleton_le_iff_mem _).mpr hu)
    exact (u.isPrime.mul_le.mp hle).imp
      (fun hv => HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top hv).symm)
      (fun hw' => HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top hw').symm)
  · rintro (rfl|rfl) <;> change evalRoot _ _ (p:𝓞 K)=0 <;> simp

open WeierstrassCurve IsLocalRing Polynomial
open BSDLocalModelTransport BSDTwistPointTrace BSDTwistEulerLocal

/-- Transport the registered minimal-model polynomial to an explicit
residue field for the good Gaussian fibers of the curve. -/
theorem gaussian_polynomial (v : HeightOneSpectrum (𝓞 K)) {F : Type*} [Field F]
    (e : ResidueField (v.adicCompletionIntegers K) ≃+* F) (h2 : (2:F)≠0) :
    (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K) =
      fiberPolynomial (curve (1:F)) := by
  let R := v.adicCompletionIntegers K
  let k := v.adicCompletion K
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hu : IsUnit (2:R) := (residue_ne_zero_iff_isUnit _).mp (fun h =>
    h2 (by simpa only [map_ofNat,map_zero] using congrArg e h))
  have he : E.baseChange k = curve (1:k) := by
    ext <;> simp [E,CongruentOne.E,WeierstrassCurve.baseChange,curve]
  rw [he]
  have hh := localPolynomial_curve (K:=k) R 1 (by decide) (Or.inl (by simpa using hu))
  simp only [Nat.cast_one] at hh
  refine hh.trans ((fiberPolynomial_map _ e).symm.trans ?_)
  rw [curve_map,map_one]

/-- At every Gaussian place over a split rational prime, the actual local
Euler factor agrees with the rational factor as an arithmetic function. -/
theorem split_eulerFactor (l : HeightOneSpectrum (𝓞 ℚ)) (hp : (placePrime l:ℕ)%4=1)
    (v : HeightOneSpectrum (𝓞 K)) (hv : ((placePrime l:ℕ):𝓞 K) ∈ v.asIdeal) :
    (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) =
    ((curve (1:ℚ)).baseChange (l.adicCompletion ℚ)).localEulerFactor (l.adicCompletionIntegers ℚ) := by
  let p : ℕ := placePrime l
  have hp' : p.Prime := (placePrime l).property
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨a,b,_,hab,ha,hb⟩ := split_places (p:=p) hp
  have hex : Nonempty (ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p) := by
    rcases (hab v).mp hv with rfl|rfl
    · exact ha
    · exact hb
  obtain ⟨e⟩ := hex
  have h2 : (2:ZMod p)≠0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne (by
    change p%4=1 at hp
    omega))
  have hq : Nat.card (ResidueField (v.adicCompletionIntegers K)) = p :=
    (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])
  have hrat := registered_eq_fiber 1 squarefree_one (by decide) l
  simp only [Nat.cast_one,registeredPolynomial] at hrat
  have hpol := (gaussian_polynomial v e h2).trans hrat.symm
  unfold localEulerFactor localPowerSeries
  rw [hpol,hq,BSDTwistLFunction.residue_card]

#print axioms split_eulerFactor
#print axioms split_places
end GaussianRank
