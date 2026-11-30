import research.KotzigRandomSwitcher
import research.KotzigPathSwitchCores

/-! # Near-distance colours as unsigned nonzero increments -/
namespace KotzigSignedColours
open Finset KotzigLeaf KotzigRandomSwitcher

noncomputable def label {n : ℕ} (hn : 0 < n) (a : Fin (2*n+1)) : Fin n :=
  nd n hn 0 a

theorem label_eq {n : ℕ} (hn : 0 < n) {a : Fin (2*n+1)} (ha : a ≠ 0) (d : Fin n) :
    label hn a=d ↔ a=step d ∨ a= -step d := by
  simpa [label,endpoints] using nd_eq_iff hn ha.symm d

theorem label_signed {n : ℕ} (hn : 0 < n) {a b : Fin (2*n+1)}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    label hn a=label hn b ↔ a=b ∨ a= -b := by
  constructor
  · intro eq
    have x := (label_eq hn ha (label hn b)).mp eq
    have y := (label_eq hn hb (label hn b)).mp rfl
    rcases x with x|x <;> rcases y with y|y
    · exact Or.inl (x.trans y.symm)
    · exact Or.inr (x.trans (by simpa only [neg_neg] using (congrArg Neg.neg y).symm))
    · exact Or.inr (x.trans (congrArg Neg.neg y).symm)
    · exact Or.inl (x.trans y.symm)
  · rintro (rfl|eq)
    · rfl
    · have h := (label_eq hn hb (label hn b)).mp rfl
      apply (label_eq hn ha (label hn b)).mpr
      rcases h with h|h
      · exact Or.inr (eq.trans (congrArg Neg.neg h))
      · exact Or.inl (eq.trans (by simpa only [neg_neg] using congrArg Neg.neg h))

theorem label_neg {n : ℕ} (hn : 0 < n) {a : Fin (2*n+1)} (ha : a ≠ 0) :
    label hn (-a)=label hn a :=
  (label_signed hn (neg_ne_zero.mpr ha) ha).mpr (Or.inr rfl)

theorem label_step {n : ℕ} (hn : 0 < n) (d : Fin n) : label hn (step d)=d := by
  apply (label_eq hn _ d).mpr (Or.inl rfl)
  intro eq
  have h := congrArg Fin.val eq
  simp [step] at h

theorem edge_label {n : ℕ} (hn : 0 < n) {u v : Fin (2*n+1)} (h : u ≠ v) :
    nd n hn u v=label hn (v-u) := by
  have nz : v-u ≠ 0 := sub_ne_zero.mpr h.symm
  have sign := (label_eq hn nz (label hn (v-u))).mp rfl
  apply (nd_eq_iff hn h _).mpr
  simp only [endpoints,mem_insert,mem_singleton]
  rcases sign with sign|sign
  · left
    exact (sub_eq_iff_eq_add.mp sign).trans (add_comm _ _)
  · right
    exact (sub_eq_iff_eq_add.mp sign).trans (by abel)

theorem edges {n m : ℕ} (hn : 0 < n) (P : Fin (m+1) → Fin (2*n+1))
    (inj : Function.Injective P) :
    (fun i : Fin m => nd n hn (P i.castSucc) (P i.succ)) =
      (fun i => label hn (P i.succ-P i.castSucc)) := by
  funext i
  apply edge_label hn
  intro eq
  have h := congrArg Fin.val (inj eq)
  simp at h

theorem avoid {n : ℕ} (hn : 0 < n) (D : Finset (Fin n)) {a : Fin (2*n+1)}
    (h : a ∉ KotzigPathSwitchCores.signedPalette D) : label hn a ∉ D := by
  have out := KotzigPathSwitchCores.palette_avoid D a h
  intro mem
  have sign := (label_eq hn out.1 (label hn a)).mp rfl
  exact sign.elim (out.2 _ mem).1 (out.2 _ mem).2

end KotzigSignedColours
