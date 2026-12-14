import OMAStatements.S_mo_484505
import Mathlib

open OMA.S_mo_484505

namespace OMA.H484505

universe u v w

theorem lob_rule {Atom : Type u} {I : Type v} (φ : IForm Atom I)
    (h : IPrv (.imp (.box φ) φ)) : IPrv φ :=
  IPrv.mp h (IPrv.mp (IPrv.ax_lob φ) (IPrv.nec h))

theorem conj_box {Atom : Type u} {I : Type v} (φ : I → IForm Atom I) :
    IPrv (.imp (.box (.conj φ)) (.conj (fun i => .box (φ i)))) :=
  IPrv.r_conj_intro (.box (.conj φ)) (fun i => .box (φ i))
    (fun i => IPrv.mp (IPrv.ax_K (.conj φ) (φ i)) (IPrv.nec (IPrv.ax_conj_elim φ i)))

theorem sound {Atom : Type u} {I : Type v} {W : Type w} (R : W → W → Prop)
    (htr : ∀ x y z, R x y → R y z → R x z) (hwf : WellFounded (fun y x => R x y))
    (V : Atom → W → Prop) (φ : IForm Atom I) (h : IPrv φ) : ∀ w, eval V R φ w := by
  induction h with
  | ax_k φ ψ => exact fun w a _ => a
  | ax_s φ ψ χ => exact fun w a b c => a c (b c)
  | ax_dne φ => exact fun w a => Classical.byContradiction (fun hn => a hn)
  | ax_conj_elim φ i => exact fun w a => a i
  | r_conj_intro ψ φ _ ih => exact fun w a i => ih i w a
  | ax_K φ ψ => exact fun w a b v hv => a v hv (b v hv)
  | ax_4 φ => exact fun w a v hv u hu => a u (htr _ _ _ hv hu)
  | ax_lob φ =>
    intro w a
    have key : ∀ v, R w v → eval V R φ v := by
      intro v
      refine hwf.induction (C := fun v => R w v → eval V R φ v) v ?_
      intro x ih hx
      exact a x hx (fun u hu => ih u hu (htr _ _ _ hx hu))
    exact key
  | mp _ _ ih1 ih2 => exact fun w => ih1 w (ih2 w)
  | nec _ ih => exact fun w v _ => ih v

theorem frame_char {Atom : Type u} {I : Type v} {W : Type w} (a : Atom) (R : W → W → Prop)
    (h : ∀ (V : Atom → W → Prop) (w : W),
      eval V R (.imp (.box (.imp (.box (.var a)) (.var a))) (.box (.var a)) : IForm Atom I) w) :
    (∀ x y z, R x y → R y z → R x z) ∧ (¬ ∃ f : Nat → W, ∀ n, R (f n) (f (n + 1))) := by
  constructor
  · intro x y z hxy hyz
    by_contra hxz
    have h1 : (∀ v, R x v → ((∀ u, R v u → (u ≠ y ∧ u ≠ z)) → (v ≠ y ∧ v ≠ z))) →
        ∀ v, R x v → (v ≠ y ∧ v ≠ z) := h (fun _ u => u ≠ y ∧ u ≠ z) x
    have h2 := h1 (by
      intro v hv hbox
      refine ⟨?_, ?_⟩
      · intro hvy
        rw [hvy] at hbox
        exact (hbox z hyz).2 rfl
      · intro hvz
        rw [hvz] at hv
        exact hxz hv)
    exact (h2 y hxy).1 rfl
  · rintro ⟨f, hf⟩
    have h1 : (∀ v, R (f 0) v → ((∀ u, R v u → ∀ n, u ≠ f n) → ∀ n, v ≠ f n)) →
        ∀ v, R (f 0) v → ∀ n, v ≠ f n := h (fun _ u => ∀ n, u ≠ f n) (f 0)
    have h2 := h1 (by
      intro v hv hbox n hvn
      rw [hvn] at hbox
      exact hbox (f (n + 1)) (hf n) (n + 1) rfl)
    exact h2 (f 1) (hf 0) 1 rfl

theorem abs_lob {L : Type u} (imp : L → L → L) (Pr : L → L) (Thm : L → Prop)
    (mp : ∀ p q, Thm (imp p q) → Thm p → Thm q)
    (nec : ∀ p, Thm p → Thm (Pr p))
    (K : ∀ p q, Thm (imp (Pr (imp p q)) (imp (Pr p) (Pr q))))
    (four : ∀ p, Thm (imp (Pr p) (Pr (Pr p))))
    (S : ∀ p q r, Thm (imp p (imp q r)) → Thm (imp (imp p q) (imp p r)))
    (Kax : ∀ p q, Thm (imp p (imp q p)))
    (diag : ∀ φ, ∃ ψ, Thm (imp ψ (imp (Pr ψ) φ)) ∧ Thm (imp (imp (Pr ψ) φ) ψ))
    (φ : L) (hφ : Thm (imp (Pr φ) φ)) : Thm φ := by
  have comp : ∀ a b c, Thm (imp a b) → Thm (imp b c) → Thm (imp a c) := by
    intro a b c hab hbc
    exact mp _ _ (S a b c (mp _ _ (Kax (imp b c) a) hbc)) hab
  obtain ⟨ψ, d1, d2⟩ := diag φ
  have s3 : Thm (imp (Pr ψ) (Pr (imp (Pr ψ) φ))) := mp _ _ (K ψ (imp (Pr ψ) φ)) (nec _ d1)
  have s4 : Thm (imp (Pr (imp (Pr ψ) φ)) (imp (Pr (Pr ψ)) (Pr φ))) := K (Pr ψ) φ
  have s5 : Thm (imp (Pr ψ) (imp (Pr (Pr ψ)) (Pr φ))) := comp _ _ _ s3 s4
  have s7 : Thm (imp (Pr ψ) (Pr φ)) := mp _ _ (S _ _ _ s5) (four ψ)
  have s8 : Thm (imp (Pr ψ) φ) := comp _ _ _ s7 hφ
  have s9 : Thm ψ := mp _ _ d2 s8
  exact mp _ _ s8 (nec _ s9)

end OMA.H484505

open OMA.H484505

theorem OMA.solution : type_of% @OMA.S_mo_484505.main :=
  ⟨fun φ => ⟨lob_rule φ, lob_rule _⟩,
    fun φ => conj_box φ,
    fun R htr hwf V φ w => ⟨fun h => sound R htr hwf V φ h w,
      fun ψ => ⟨fun a i v hv => a v hv i, fun a v hv i => a i v hv⟩⟩,
    fun a R h => frame_char a R h,
    fun imp Pr Thm h1 h2 h3 h4 h5 h6 h7 φ hφ => abs_lob imp Pr Thm h1 h2 h3 h4 h5 h6 h7 φ hφ⟩
