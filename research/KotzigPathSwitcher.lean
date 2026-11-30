import research.KotzigPathSwitchColours

/-! # A length-seven two-colour switcher

The two simple paths have prescribed distinct endpoints, avoid a forbidden
vertex set internally, and use six common colours plus one prescribed colour.
This is the finite form of Montgomery--Pokrovskiy--Sudakov Lemma 5.2.
-/
namespace KotzigPathSwitcher
open Finset KotzigLeaf KotzigRandomSwitcher KotzigPathSwitchCoordinates
open KotzigPathSwitchCores KotzigPathSwitchJoin KotzigSignedColours

def sequence {A : Type*} (L c R : A) (J : Fin 4 → A) : Fin 7 → A :=
  Fin.cons L (Fin.snoc (Fin.cons c J) R)

theorem sequence_injective {A : Type*} (L c R : A) (J : Fin 4 → A)
    (inj : Function.Injective J) (lc : L ≠ c) (rc : R ≠ c) (lr : L ≠ R)
    (cj : ∀ i, c ≠ J i) (lj : ∀ i, L ≠ J i) (rj : ∀ i, R ≠ J i) :
    Function.Injective (sequence L c R J) := by
  apply Fin.cons_injective_of_injective
  · simp only [Fin.range_snoc,Fin.range_cons,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
    exact ⟨lr,lc,fun i eq => lj i eq.symm⟩
  · apply Fin.snoc_injective_of_injective
    · apply Fin.cons_injective_of_injective
      · rintro ⟨i,eq⟩
        exact cj i eq.symm
      · exact inj
    · simp only [Fin.range_cons,Set.mem_insert_iff,Set.mem_range,not_or,not_exists]
      exact ⟨rc,fun i eq => rj i eq.symm⟩

theorem sequence_palette {A : Type*} [DecidableEq A] (L c R : A) (J : Fin 4 → A) :
    univ.image (sequence L c R J) = insert c (insert L (insert R (univ.image J))) := by
  ext a
  simp only [mem_insert,mem_image,mem_univ,true_and]
  change (a ∈ Set.range (sequence L c R J)) ↔ _
  rw [sequence,Fin.range_cons,Fin.range_snoc,Fin.range_cons]
  simp only [Set.mem_insert_iff,Set.mem_range]
  tauto

theorem reverse_palette {A : Type*} [DecidableEq A] (J : Fin 4 → A) :
    univ.image (fun i : Fin 4 => J i.rev) = univ.image J := by
  ext a
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,h⟩; exact ⟨i.rev,h⟩
  · rintro ⟨i,h⟩; exact ⟨i.rev,by simpa using h⟩

theorem switcher {n : ℕ} (hn : 0 < n) (c₁ c₂ : Fin n) (different : c₁ ≠ c₂)
    (u v : Fin (2*n+1)) (uv : u ≠ v)
    (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 12*X.card+8*D.card+100 < 2*n+1) :
    ∃ (P Q : Fin 8 → Fin (2*n+1)) (C : Finset (Fin n)),
      Function.Injective P ∧ Function.Injective Q ∧
      P 0=u ∧ P 7=v ∧ Q 0=u ∧ Q 7=v ∧
      (∀ i : Fin 6, P i.castSucc.succ ∉ X ∧ Q i.castSucc.succ ∉ X) ∧
      C.card=6 ∧ Disjoint C D ∧ c₁ ∉ C ∧ c₂ ∉ C ∧
      Function.Injective (fun i : Fin 7 => nd n hn (P i.castSucc) (P i.succ)) ∧
      Function.Injective (fun i : Fin 7 => nd n hn (Q i.castSucc) (Q i.succ)) ∧
      univ.image (fun i : Fin 7 => nd n hn (P i.castSucc) (P i.succ))=insert c₁ C ∧
      univ.image (fun i : Fin 7 => nd n hn (Q i.castSucc) (Q i.succ))=insert c₂ C := by
  classical
  obtain ⟨c,k,x,z,sign,hk,p,q,vp,vq,avoid,rainbow,left,right,li,ri,lr,opposite⟩ :=
    KotzigPathSwitchAssembly.assemble c₁ c₂ different u v uv X D room
  let I := KotzigPathSwitchCoordinates.increments k x
  let J : Fin 4 → Fin n := fun i => label hn (I i)
  let L := label hn (z-u)
  let R := label hn (v-(z+(step c₁+k)))
  let C := insert L (insert R (univ.image J))
  let P := join u v z (path (step c₁) k x)
  let Q := join u v z (alternative (step c₁) k x)
  have nz (i : Fin 4) : I i ≠ 0 := (palette_avoid _ _ (avoid i)).1
  have l0 := (palette_avoid _ _ left).1
  have r0 := (palette_avoid _ _ right).1
  have ij : Function.Injective J := by
    intro i j eq
    by_contra ne
    have h := (label_signed hn (nz i) (nz j)).mp eq
    exact h.elim (rainbow i j ne).1 (rainbow i j ne).2
  have lJ (i : Fin 4) : L ≠ J i := by
    intro eq
    have h := (label_signed hn l0 (nz i)).mp eq
    exact h.elim (li i).1 (li i).2
  have rJ (i : Fin 4) : R ≠ J i := by
    intro eq
    have h := (label_signed hn r0 (nz i)).mp eq
    exact h.elim (ri i).1 (ri i).2
  have lR : L ≠ R := by
    intro eq
    have h := (label_signed hn l0 r0).mp eq
    exact h.elim lr opposite
  have jf (i : Fin 4) : J i ∉ insert c₁ (insert c₂ D) := KotzigSignedColours.avoid hn _ (avoid i)
  have lf : L ∉ insert c₁ (insert c₂ D) := KotzigSignedColours.avoid hn _ left
  have rf : R ∉ insert c₁ (insert c₂ D) := KotzigSignedColours.avoid hn _ right
  have dis : Disjoint C (insert c₁ (insert c₂ D)) := by
    apply disjoint_left.mpr
    intro a ha hb
    rcases mem_insert.mp ha with rfl|ha
    · exact lf hb
    rcases mem_insert.mp ha with rfl|ha
    · exact rf hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact jf i hb
  have cc : C.card=6 := by
    have rnot : R ∉ univ.image J := by
      simpa using (fun i eq => rJ i eq.symm : ∀ i, J i ≠ R)
    have lnot : L ∉ insert R (univ.image J) := by
      simpa using And.intro lR (fun i eq => lJ i eq.symm : ∀ i, J i ≠ L)
    dsimp only [C]
    rw [card_insert_of_notMem lnot,card_insert_of_notMem rnot,card_image_of_injective _ ij]
    simp
  have pc := KotzigPathSwitchColours.path_colours hn c₁ k x u v z nz p
  have qc := KotzigPathSwitchColours.alternative_colours hn c₁ c₂ k x u v z
    (by rwa [← hk]) nz q
  change (fun i : Fin 7 => nd n hn (P i.castSucc) (P i.succ))=sequence L c₁ R J at pc
  change (fun i : Fin 7 => nd n hn (Q i.castSucc) (Q i.succ))=
    sequence L c₂ R (fun i => J i.rev) at qc
  have constraints (c' : Fin n) (hc : c' ∈ insert c₁ (insert c₂ D)) :
      L ≠ c' ∧ R ≠ c' ∧ ∀ i, c' ≠ J i := by
    refine ⟨fun eq => lf (eq ▸ hc),fun eq => rf (eq ▸ hc),?_⟩
    intro i eq
    exact jf i (eq ▸ hc)
  have c₁f := constraints c₁ (mem_insert_self _ _)
  have c₂f := constraints c₂ (mem_insert_of_mem (mem_insert_self _ _))
  refine ⟨P,Q,C,p,q,rfl,rfl,rfl,rfl,?_,cc,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [P,Q,KotzigPathSwitchJoin.inner] using And.intro (vp i) (vq i)
  · exact dis.mono_right (by intro a h; exact mem_insert_of_mem (mem_insert_of_mem h))
  · intro h; exact disjoint_left.mp dis h (mem_insert_self _ _)
  · intro h; exact disjoint_left.mp dis h (mem_insert_of_mem (mem_insert_self _ _))
  · rw [pc]
    exact sequence_injective L c₁ R J ij c₁f.1 c₁f.2.1 lR c₁f.2.2 lJ rJ
  · rw [qc]
    exact sequence_injective L c₂ R (fun i => J i.rev)
      (ij.comp (fun _ _ h => Fin.rev_injective h)) c₂f.1 c₂f.2.1 lR
      (fun i => c₂f.2.2 i.rev) (fun i => lJ i.rev) (fun i => rJ i.rev)
  · rw [pc,sequence_palette]
  · rw [qc,sequence_palette,reverse_palette]

end KotzigPathSwitcher
