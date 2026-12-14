import OMAStatements.S_mo_230603
import Mathlib

open Filter Topology

open OMA.S_mo_230603

theorem OMA.solution : type_of% @OMA.S_mo_230603.main := by
  intro M Mt E F Γ _ _ _ _ _ _ p hp hdeck D hD
  have hp' : ∀ x : Mt, ∃ e : OpenPartialHomeomorph Mt M, x ∈ e.source ∧ p = e := hp
  choose e hsrc heq using hp'
  have hpx : ∀ x y, (e x) y = p y := fun x y => (congrFun (heq x) y).symm
  have hD' : ∀ (s₁ s₂ : M → E) (x : M), s₁ =ᶠ[𝓝 x] s₂ → D s₁ x = D s₂ x := hD
  have tr : ∀ (x : Mt) (q : Mt → Prop), (∀ᶠ y in 𝓝 x, q y) →
      ∀ᶠ m in 𝓝 (p x), q ((e x).symm m) := by
    intro x q h
    have h1 := ((e x).eventually_nhds' q (hsrc x)).mpr h
    rwa [hpx x x] at h1
  have rinv : ∀ x : Mt, ∀ᶠ m in 𝓝 (p x), p ((e x).symm m) = m := by
    intro x
    have h1 := (e x).eventually_right_inverse' (hsrc x)
    simp only [hpx x] at h1
    exact h1
  have linv : ∀ x : Mt, ∀ᶠ y in 𝓝 x, (e x).symm (p y) = y := by
    intro x
    have h1 := (e x).eventually_left_inverse (hsrc x)
    simp only [hpx x] at h1
    exact h1
  refine ⟨fun st x => D (fun m => st ((e x).symm m)) (p x), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s₁ s₂ x h
    have h2 : (fun m => s₁ ((e x).symm m)) =ᶠ[𝓝 (p x)] (fun m => s₂ ((e x).symm m)) :=
      tr x (fun y => s₁ y = s₂ y) h
    exact hD' _ _ (p x) h2
  · intro s
    funext x
    have h2 : (fun m => (s ∘ p) ((e x).symm m)) =ᶠ[𝓝 (p x)] s :=
      (rinv x).mono (fun m hm => congrArg s hm)
    exact hD' _ _ (p x) h2
  · intro g st x
    show D (fun m => st (g • (e x).symm m)) (p x) =
      D (fun m => st ((e (g • x)).symm m)) (p (g • x))
    rw [hdeck g x]
    apply hD'
    have h1 : ∀ᶠ y in 𝓝 x, g • y ∈ (e (g • x)).source :=
      (continuous_const_smul g).continuousAt.preimage_mem_nhds
        ((e (g • x)).open_source.mem_nhds (hsrc (g • x)))
    have h2 : ∀ᶠ y in 𝓝 x, (e (g • x)).symm (p y) = g • y := by
      filter_upwards [h1] with y hy
      rw [← hdeck g y, ← hpx (g • x) (g • y)]
      exact (e (g • x)).left_inv hy
    have h3 := tr x (fun y => (e (g • x)).symm (p y) = g • y) h2
    filter_upwards [h3, rinv x] with m hm1 hm2
    have hm1' : (e (g • x)).symm (p ((e x).symm m)) = g • (e x).symm m := hm1
    rw [hm2] at hm1'
    show st (g • (e x).symm m) = st ((e (g • x)).symm m)
    rw [hm1']
  · rintro Dt' ⟨hloc', hlift', -⟩
    funext st x
    have hloc'' : ∀ (s₁ s₂ : Mt → E) (x : Mt), s₁ =ᶠ[𝓝 x] s₂ → Dt' s₁ x = Dt' s₂ x := hloc'
    have h1 : ((fun m => st ((e x).symm m)) ∘ p) =ᶠ[𝓝 x] st :=
      (linv x).mono (fun y hy => congrArg st hy)
    have h2 := hloc'' _ _ x h1
    have h3 := congrFun (hlift' (fun m => st ((e x).symm m))) x
    exact h2.symm.trans h3
