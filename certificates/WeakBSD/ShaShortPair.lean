import ShaShortNative
namespace BSDShortDescent
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord
open scoped Classical
noncomputable section
variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]

theorem forward_surjective {b : L} (hb : b ≠ 0) : Function.Surjective (forwardHom hb) := by
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0,map_zero _⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u^2-4*b) (n := 2) (by decide)
  let x := (u+s)/2
  have he : x^2-u*x+b=0 := by dsimp [x]; linear_combination hs/4
  have hx : x ≠ 0 := by intro hh; simp [hh] at he; exact hb he
  have hX : X b x = u := by unfold X; field_simp; linear_combination he
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x^2+b)) (n := 2) (by decide)
  have hY := forward_eqn hx hy
  rw [hX, ← (eqn _ u v).mp h.1] at hY
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY with hv | hv
  · refine ⟨.some x y (ns hb hy), ?_⟩
    change forward b hb (.some x y (ns hb hy)) = Point.some u v h
    simp only [forward, dif_neg hx, Point.some.injEq]
    exact ⟨hX,hv⟩
  · have hneg : (-y)^2 = x*(x^2+b) := by simpa using hy
    refine ⟨.some x (-y) (ns hb hneg), ?_⟩
    change forward b hb (.some x (-y) (ns hb hneg)) = Point.some u v h
    simp only [forward, dif_neg hx, Point.some.injEq]
    refine ⟨hX, ?_⟩
    calc Y b x (-y) = -(Y b x y) := by unfold Y; ring
         _ = v := by rw [hv,neg_neg]

theorem forward_kernel {b : L} (hb : b ≠ 0) (P : (C b).Point)
    (hz : forwardHom hb P = 0) : (2:ℕ) • P = 0 := by
  cases P with
  | zero => exact nsmul_zero _
  | some x y h =>
    change forward b hb (.some x y h) = 0 at hz
    by_cases hx : x = 0
    · subst x
      have hy : y=0 := by
        have he := (eqn b 0 y).mp h.1
        simpa [sq_eq_zero_iff] using he
      subst y
      rw [two_nsmul]
      exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY])
    · simp [forward,hx] at hz

end
end BSDShortDescent

namespace BSDShortDescent

/-- Descend multiplication by two through a surjective group map with kernel
killed by two. Both composites are multiplication by two. -/
theorem dual_of_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hs : Function.Surjective f) (hk : ∀ a, f a=0 → (2:ℕ) • a=0) :
    ∃ g : B →+ A, (∀ a, g (f a) = (2:ℕ) • a) ∧ (∀ b, f (g b) = (2:ℕ) • b) := by
  let d : A →+ A := AddMonoidHom.id A + AddMonoidHom.id A
  have hd (a : A) : d a = (2:ℕ) • a := (two_nsmul a).symm
  have hker : f.ker ≤ d.ker := fun a ha => (hd a).trans (hk a ha)
  let g := f.liftOfSurjective hs ⟨d,hker⟩
  have hgf (a : A) : g (f a) = (2:ℕ) • a :=
    (f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨d,hker⟩ a).trans (hd a)
  refine ⟨g,hgf,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := hs b
  rw [hgf,map_nsmul]

end BSDShortDescent

namespace BSDShortDescent
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDIsogenyBaseChange
open ShaCoefficientMap BSDShortNative
open scoped Classical
noncomputable section

variable {K : Type u} [Field K] [NumberField K]

/-- The concrete forward map has a reverse map on registered Sha whose
composites in both orders are doubling. -/
theorem sha_dual (b : K) (hb : b ≠ 0) :
    ∃ g : (C (-4*b)).tateShafarevich →+ (C b).tateShafarevich,
      (∀ a, g (forwardSha b hb a) = (2:ℕ) • a) ∧
      (∀ c, forwardSha b hb (g c) = (2:ℕ) • c) := by
  let L := AlgebraicClosure K
  let s := transport (C_baseChange (L := L) b)
  let t := (transport (C_baseChange (L := L) (-4*b))).trans (transport (target_eq (L := L) b))
  let v := forwardHom ((map_ne_zero (algebraMap K L)).mpr hb)
  let f := t.symm.toAddMonoidHom.comp (v.comp s.toAddMonoidHom)
  have hs : Function.Surjective f := t.symm.surjective.comp ((forward_surjective ((map_ne_zero (algebraMap K L)).mpr hb)).comp s.surjective)
  have hk (a : GeometricPoints (C b)) (ha : f a=0) : (2:ℕ) • a = 0 := by
    apply s.injective
    rw [map_nsmul,map_zero]
    apply forward_kernel ((map_ne_zero (algebraMap K L)).mpr hb)
    have h := congrArg t ha
    change t (t.symm (v (s a))) = t 0 at h
    simpa using h
  obtain ⟨g,hgf,hfg⟩ := dual_of_surjective f hs hk
  have hf (σ : Field.absoluteGaloisGroup K) (P : GeometricPoints (C b)) :
      f (Point.map (W' := C b) σ.toAlgHom P) =
        Point.map (W' := C (-4*b)) σ.toAlgHom (f P) :=
    (forwardCoeff b hb).hom.isIntertwining σ P
  have hg (σ : Field.absoluteGaloisGroup K) (Q : GeometricPoints (C (-4*b))) :
      g (Point.map (W' := C (-4*b)) σ.toAlgHom Q) =
        Point.map (W' := C b) σ.toAlgHom (g Q) := by
    obtain ⟨P,rfl⟩ := hs Q
    rw [← hf,hgf,hgf,map_nsmul]
  refine ⟨shaMap (pointMap (E := C (-4*b)) (F := C b) g hg), ?_, ?_⟩
  · exact point_double (E := C b) (F := C (-4*b)) f g hf hg hgf
  · exact point_double (E := C (-4*b)) (F := C b) g f hg hf hfg

private theorem transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (h : ∀ a, g (f a) = (2 : ℕ) • a) :
    HasTower A → HasTower B := by
  rintro ⟨x, hne, hkill, hstep⟩
  have step (n : ℕ) : (2 : ℕ) • f (x (n+1)) = f (x n) := by
    rw [← map_nsmul, hstep]
  by_cases hz : f (x 0) = 0
  · refine ⟨fun n => f (x (n+1)), ?_, (step 0).trans hz, fun n => step (n+1)⟩
    intro h₁
    apply hne
    calc
      x 0 = (2 : ℕ) • x (0+1) := (hstep 0).symm
      _ = g (f (x (0+1))) := (h _).symm
      _ = 0 := (congrArg g h₁).trans g.map_zero
  · exact ⟨fun n => f (x n), hz, by rw [← map_nsmul, hkill, map_zero], step⟩


theorem noTower_iff (b : K) (hb : b ≠ 0) :
    (¬ HasTower (C b).tateShafarevich) ↔ (¬ HasTower (C (-4*b)).tateShafarevich) := by
  obtain ⟨g,hgf,hfg⟩ := sha_dual b hb
  exact not_congr ⟨transfer (forwardSha b hb) g hgf,
    transfer g (forwardSha b hb) hfg⟩

/-- If the entire two-primary subgroup of the source vanishes, the
two-primary subgroup of the target has exponent dividing two. -/
theorem dual_primary_killed_by_two (b : K) (hb : b ≠ 0)
    (h : ∀ (n : ℕ) (a : (C b).tateShafarevich), (2^n : ℕ) • a=0 → a=0)
    (n : ℕ) (c : (C (-4*b)).tateShafarevich) (hc : (2^n : ℕ) • c=0) :
    (2:ℕ) • c=0 := by
  obtain ⟨g,-,hfg⟩ := sha_dual b hb
  have hg := h n (g c) (by rw [← map_nsmul,hc,map_zero])
  rw [← hfg,hg,map_zero]

end
end BSDShortDescent

#print axioms BSDShortDescent.sha_dual
#print axioms BSDShortDescent.dual_primary_killed_by_two
