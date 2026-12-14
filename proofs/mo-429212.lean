import OMAStatements.S_mo_429212
import Mathlib

open unitInterval OMA.S_mo_429212

theorem OMA.solution : type_of% @OMA.S_mo_429212.main := by
  intro B F _ _ p
  have h1 : Continuous (fun x : Cocyl p => x.1) := continuous_subtype_val
  refine ⟨⟨{ toFun := fun x => (x.1.1, x.1.2.2)
             invFun := fun y => ⟨(y.1, (y.1 0, y.2)), rfl⟩
             left_inv := ?_
             right_inv := ?_
             continuous_toFun := ?_
             continuous_invFun := ?_ }⟩, ?_⟩
  · rintro ⟨⟨β, b, f⟩, h⟩
    apply Subtype.ext
    have h' : β 0 = b := h
    show (β, (β 0, f)) = (β, (b, f))
    rw [h']
  · rintro ⟨β, f⟩
    rfl
  · exact (continuous_fst.comp h1).prodMk (continuous_snd.comp (continuous_snd.comp h1))
  · exact Continuous.subtype_mk
      (continuous_fst.prodMk
        (((continuous_eval_const (0 : I)).comp continuous_fst).prodMk continuous_snd)) _
  · have hlam : Continuous (fun x : Cocyl p =>
        (ContinuousMap.prodSwap : C(F × B, B × F)).comp
          ((ContinuousMap.const I x.1.2.2).prodMk x.1.1)) :=
      (ContinuousMap.continuous_postcomp ContinuousMap.prodSwap).comp
        (ContinuousMap.continuous_prodMk_const.comp
          ((continuous_snd.comp (continuous_snd.comp h1)).prodMk (continuous_fst.comp h1)))
    exact ⟨⟨_, hlam⟩, ⟨fun x t => rfl, fun x => Prod.ext x.2 rfl⟩, fun x φ hφ t => rfl⟩
