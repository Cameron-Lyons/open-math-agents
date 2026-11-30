import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic

/-! The centralizer recursion described by Kohl and Hulpke at
https://mathoverflow.net/questions/184328 works for every prefix length.
This lemma is about the fibers of the classification; it gives no delay bound. -/
namespace PrefixConjugacy
variable {I G : Type*} [Group G]

def extension (s : I → G) (b : G) : Option I → G
  | none => b
  | some i => s i

def sameOrbit {J : Type*} (s t : J → G) : Prop := ∃ p : G, ∀ i, t i = p * s i * p⁻¹

theorem extension_iff (s : I → G) (b c : G) :
    sameOrbit (extension s b) (extension s c) ↔
    ∃ p : G, (∀ i, Commute p (s i)) ∧ c = p * b * p⁻¹ := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p, fun i => ?_, hp none⟩
    have h : s i = p * s i * p⁻¹ := hp (some i)
    simpa [Commute, SemiconjBy, mul_assoc] using (congrArg (fun x => x * p) h.symm)
  · rintro ⟨p,hp,h⟩
    refine ⟨p,?_⟩
    rintro (_ | i)
    · exact h
    · change s i = p * s i * p⁻¹
      rw [(hp i).eq, mul_assoc, mul_inv_cancel, mul_one]

/-- For a fixed conjugacy type, the extensions are exactly double cosets:
two conjugators differ by a prefix centralizer on the left and the centralizer
of the new coordinate on the right. -/
theorem double_coset (s : I → G) (a u v : G) :
    sameOrbit (extension s (u * a * u⁻¹)) (extension s (v * a * v⁻¹)) ↔
    ∃ p z : G, (∀ i, Commute p (s i)) ∧ Commute z a ∧ v = p * u * z := by
  rw [extension_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    let z := (p * u)⁻¹ * v
    refine ⟨p,z,hp,?_, by dsimp [z]; group⟩
    change z * a = a * z
    calc
      z * a = (p*u)⁻¹ * (v*a*v⁻¹) * v := by dsimp [z]; group
      _ = (p*u)⁻¹ * (p*(u*a*u⁻¹)*p⁻¹) * v := by rw [h]
      _ = a * z := by dsimp [z]; group
  · rintro ⟨p,z,hp,hz,rfl⟩
    refine ⟨p,hp,?_⟩
    calc
      p*u*z*a*(p*u*z)⁻¹ = p*u*(z*a)*z⁻¹*(p*u)⁻¹ := by group
      _ = p*u*(a*z)*z⁻¹*(p*u)⁻¹ := by rw [hz.eq]
      _ = p*(u*a*u⁻¹)*p⁻¹ := by group

#print axioms extension_iff
#print axioms double_coset
end PrefixConjugacy
