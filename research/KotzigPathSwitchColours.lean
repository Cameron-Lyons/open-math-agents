import research.KotzigPathSwitchAssembly
import research.KotzigSignedColours

/-! # Colour sequences of the two seven-edge paths -/
namespace KotzigPathSwitchColours
open Finset KotzigLeaf KotzigRandomSwitcher KotzigPathSwitchCoordinates
open KotzigPathSwitchJoin KotzigSignedColours

theorem joined {n : ℕ} (hn : 0 < n) (u v z t : Fin (2*n+1))
    (P : Fin 6 → Fin (2*n+1)) (start : P 0=0) (finish : P 5=t)
    (inj : Function.Injective (join u v z P)) :
    (fun i : Fin 7 => nd n hn (join u v z P i.castSucc) (join u v z P i.succ)) =
      Fin.cons (label hn (z-u))
        (Fin.snoc (fun i : Fin 5 => label hn (P i.succ-P i.castSucc))
          (label hn (v-(z+t)))) := by
  rw [KotzigSignedColours.edges hn _ inj]
  change label hn ∘ (fun i : Fin 7 => join u v z P i.succ-join u v z P i.castSucc) = _
  rw [KotzigPathSwitchJoin.increments u v z t P start finish,Fin.comp_cons,Fin.comp_snoc]
  rfl

theorem path_colours {n : ℕ} (hn : 0 < n) (c₁ : Fin n) (k : Fin (2*n+1))
    (x : Fin (2*n+1) × Fin (2*n+1) × Fin (2*n+1))
    (u v z : Fin (2*n+1))
    (nonzero : ∀ i, KotzigPathSwitchCoordinates.increments k x i ≠ 0)
    (inj : Function.Injective (join u v z (path (step c₁) k x))) :
    (fun i : Fin 7 => nd n hn (join u v z (path (step c₁) k x) i.castSucc)
      (join u v z (path (step c₁) k x) i.succ)) =
      Fin.cons (label hn (z-u)) (Fin.snoc
        (Fin.cons c₁ (fun i => label hn (KotzigPathSwitchCoordinates.increments k x i)))
        (label hn (v-(z+(step c₁+k))))) := by
  rw [joined hn u v z (step c₁+k) _ (by rfl) (by rfl) inj]
  congr 2
  change label hn ∘ (fun i : Fin 5 => path (step c₁) k x i.succ-path (step c₁) k x i.castSucc) = _
  rw [(KotzigPathSwitchCoordinates.edges (step c₁) k x).1]
  funext i
  fin_cases i
  · exact label_step hn c₁
  · rfl
  · rfl
  · exact label_neg hn (nonzero 2)
  · exact label_neg hn (nonzero 3)

theorem alternative_colours {n : ℕ} (hn : 0 < n) (c₁ c₂ : Fin n) (k : Fin (2*n+1))
    (x : Fin (2*n+1) × Fin (2*n+1) × Fin (2*n+1))
    (u v z : Fin (2*n+1))
    (sign : step c₁+k+k=step c₂ ∨ step c₁+k+k= -step c₂)
    (nonzero : ∀ i, KotzigPathSwitchCoordinates.increments k x i ≠ 0)
    (inj : Function.Injective (join u v z (alternative (step c₁) k x))) :
    (fun i : Fin 7 => nd n hn (join u v z (alternative (step c₁) k x) i.castSucc)
      (join u v z (alternative (step c₁) k x) i.succ)) =
      Fin.cons (label hn (z-u)) (Fin.snoc
        (Fin.cons c₂ (fun i : Fin 4 => label hn (KotzigPathSwitchCoordinates.increments k x i.rev)))
        (label hn (v-(z+(step c₁+k))))) := by
  rw [joined hn u v z (step c₁+k) _ (by rfl) (by rfl) inj]
  congr 2
  change label hn ∘ (fun i : Fin 5 => alternative (step c₁) k x i.succ-alternative (step c₁) k x i.castSucc) = _
  rw [(KotzigPathSwitchCoordinates.edges (step c₁) k x).2]
  funext i
  fin_cases i
  · change label hn (step c₁+k+k)=c₂
    apply (label_eq hn _ c₂).mpr sign
    rcases sign with h|h
    · rw [h]; intro eq; have hv := congrArg Fin.val eq; simp [step] at hv
    · rw [h]; intro eq
      have h' := neg_eq_zero.mp eq
      have hv := congrArg Fin.val h'
      simp [step] at hv
  · rfl
  · rfl
  · exact label_neg hn (nonzero 1)
  · exact label_neg hn (nonzero 0)

end KotzigPathSwitchColours
