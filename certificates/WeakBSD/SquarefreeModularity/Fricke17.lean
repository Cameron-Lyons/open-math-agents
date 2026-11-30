import BSDOddSquarefreeGammaZero

/-! A finite twist-by-17 inversion for a level-64 function. The elementary
matrix relating the two translated inversions is exhibited for each residue. -/
namespace Fricke17
open Finset

def partner (j : ZMod 17) : ZMod 17 := -(64*j)⁻¹

private theorem invol : ∀ j, partner (partner j) = j := by decide +kernel

private theorem dvd_rows : ∀ j : ZMod 17, j ≠ 0 →
    (17:ℤ) ∣ 64*(j.val:ℤ)*((partner j).val:ℤ)+1 := by decide +kernel

def permutation : Equiv.Perm (ZMod 17) :=
  { toFun := partner, invFun := partner, left_inv := invol, right_inv := invol }

/-- Γ₀(64) invariance in the numerator/denominator form needed in the
twist computation. The determinant and the lower-left divisibility are exact. -/
theorem twist_fricke (F : ℂ → ℂ)
    (hl : ∀ (a b c d : ℤ), a*d-b*c=1 → 64∣c →
      ∀ w : ℂ, 0<w.im →
      F (((a:ℂ)*w+b)/((c:ℂ)*w+d)) = ((c:ℂ)*w+d)^2*F w)
    (hW : ∀ z : ℂ, 0<z.im → F (-1/(64*z)) = -64*z^2*F z)
    (B : ZMod 17 → ℂ) (h0 : B 0=0) (hp : ∀ j, B (partner j)=B j)
    (z : ℂ) (hz : 0<z.im) :
    (∑ j : ZMod 17, B j*F (-1/(18496*z)-(j.val:ℂ)/17)) =
      -18496*z^2* ∑ j : ZMod 17, B j*F (z-(j.val:ℂ)/17) := by
  have step (j : ZMod 17) : B j*F (-1/(18496*z)-(j.val:ℂ)/17) =
      -18496*z^2 * (B (partner j)*F (z-((partner j).val:ℂ)/17)) := by
    by_cases hj : j=0
    · subst j; rw [show partner 0=0 by decide +kernel,h0]; ring
    let J : ℤ := j.val
    let K : ℤ := (partner j).val
    obtain ⟨A,hA⟩ := dvd_rows j hj
    change 64*J*K+1 = 17*A at hA
    have hdet : A*17-(-J)*(-64*K)=1 := by linarith
    let u : ℂ := z-(K:ℂ)/17
    have hu : 0<u.im := by simpa [u] using hz
    have huz : u ≠ 0 := (⟨u,hu⟩:UpperHalfPlane).ne_zero
    have hzz : z ≠ 0 := (⟨z,hz⟩:UpperHalfPlane).ne_zero
    let w := -1/(64*u)
    have hw : 0<w.im := by
      have h64 : 0<(64*u).im := by simp [Complex.mul_im]; linarith
      simpa [w,neg_div] using (⟨64*u,h64⟩:UpperHalfPlane).im_inv_neg_coe_pos
    have ht := hl A (-J) (-64*K) 17 hdet (by exact ⟨-K,by ring⟩) w hw
    push_cast at ht
    have hden : -(64:ℂ)*K*w+17 = 17*z/u := by dsimp [w]; field_simp; dsimp [u]; ring
    have hc : (64:ℂ)*J*K+1=17*A := by exact_mod_cast hA
    have hA' : (A:ℂ) = (64*(J:ℂ)*K+1)/17 := by linear_combination -hc/17
    have harg : ((A:ℂ)*w+(-J))/(-(64:ℂ)*K*w+17) = -1/(18496*z)-(J:ℂ)/17 := by
      rw [hden,hA']
      dsimp [w]
      field_simp [huz,hzz]
      dsimp [u]
      ring
    change B j*F (-1/(18496*z)-(J:ℂ)/17) = -18496*z^2*(B (partner j)*F u)
    rw [hp,← harg,ht,hden]
    change _ * (_^2 * F (-1/(64*u))) = _
    rw [hW u hu]
    field_simp [huz]
    ring
  simp_rw [step]
  rw [← mul_sum]
  congr 1
  exact Equiv.sum_comp permutation (fun j : ZMod 17 => B j*F (z-(j.val:ℂ)/17))

#print axioms twist_fricke
end Fricke17
