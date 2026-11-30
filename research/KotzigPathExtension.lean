import research.KotzigShortPathRate

/-! # Adding connecting paths to a given rainbow core (MPS 6.4)
The internal vertices are new. All old vertices retain their images, and all
new edges land in the reserved colours. -/
namespace KotzigPathExtension
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed KotzigExactRequest
  KotzigShortConnections KotzigShortPathPack KotzigRandomSwitcher KotzigCoreLeaves

inductive Segment | first | middle | last

def endpoints {I : Type*} {m : ℕ} (u v : Fin m → I) (i : Fin m) :
    Segment → (I ⊕ (Fin m × Bool)) × (I ⊕ (Fin m × Bool))
  | .first => (.inl (u i),.inr (i,false))
  | .middle => (.inr (i,false),.inr (i,true))
  | .last => (.inr (i,true),.inl (v i))

def Joined {I : Type*} {m : ℕ} (R : I → I → Prop) (u v : Fin m → I)
    (a b : I ⊕ (Fin m × Bool)) : Prop :=
  (∃ i j, R i j ∧ a=.inl i ∧ b=.inl j) ∨
    ∃ i s, (a,b)=endpoints u v i s ∨ (b,a)=endpoints u v i s

private def internal {n} (P : Path₃ n) (b : Bool) := if b then P.y else P.x
private noncomputable def code {n} (hn : 0 < n) (P : Path₃ n) : Segment → Fin n
  | .first => nd n hn P.u P.x
  | .middle => nd n hn P.x P.y
  | .last => nd n hn P.y P.v

private theorem code_mem {n} (hn : 0 < n) (P : Path₃ n) (s : Segment) : code hn P s ∈ palette hn P := by
  cases s <;> simp [code,palette]

private theorem code_inj {n} (hn : 0 < n) (P : Path₃ n) (ok : Valid hn P) : Function.Injective (code hn P) := by
  have h := ok.rainbow
  simp [List.nodup_cons] at h
  intro s t eq
  cases s <;> cases t <;> simp_all [code]

/-- The deterministic extension, valid even if different paths share a
terminal. The internal vertices of distinct paths remain disjoint. -/
theorem extend {n m : ℕ} (hn : 0 < n) {I : Type*} (f : I ↪ Host n) (R : I → I → Prop)
    (old : Rainbow (nd n hn) f R) (u v : Fin m → I) (ne : ∀ i, u i ≠ v i)
    (w : Field n) (k : ℕ) (ready : Robust hn (bitSet w) k) (budget : 7*m ≤ k)
    (freeV : ∀ i, f i ∉ verts w) (freeC : ∀ i j, R i j → nd n hn (f i) (f j) ∉ rainbowPool w) :
    ∃ g : I ⊕ (Fin m × Bool) ↪ Host n, (∀ i, g (.inl i)=f i) ∧
      (∀ z, g (.inr z) ∈ verts w) ∧ Rainbow (nd n hn) g (Joined R u v) ∧
      ∀ i s, let e := endpoints u v i s; nd n hn (g e.1) (g e.2) ∈ rainbowPool w := by
  classical
  obtain ⟨P,ok,sep⟩ := connect hn (bitSet w) k m ready budget (fun i => f (u i)) (fun i => f (v i))
    (fun i => f.injective.ne (ne i))
  let inn (z : Fin m × Bool) := internal (P z.1) z.2
  have imem (z) : inn z ∈ KotzigShortPathPack.inner (P z.1) := by
    cases z with | mk i b => cases b <;> simp [inn,KotzigShortPathPack.inner,internal]
  have istay z : inn z ∈ verts w := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((ok z.1).2.2.2.1 (inr_mem_disjSum.mpr (imem z)))).2⟩
  have iinj : Function.Injective inn := by
    rintro ⟨i,b⟩ ⟨j,t⟩ eq
    have same : i=j := by
      by_contra h
      exact disjoint_left.mp (sep h) (inr_mem_disjSum.mpr (imem (i,b)))
        (inr_mem_disjSum.mpr (eq ▸ imem (j,t)))
    subst j
    have h := (ok i).2.2.1.distinct
    simp [List.nodup_cons] at h
    cases b <;> cases t <;> simp_all [inn,internal]
  let g : I ⊕ (Fin m × Bool) ↪ Host n := ⟨Sum.elim f inn,by
    intro x y eq
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (f.injective eq)
      | inr j => change f i = inn j at eq; exact (freeV i (eq ▸ istay j)).elim
    | inr i =>
      cases y with
      | inl j => change inn i = f j at eq; exact (freeV j (eq.symm ▸ istay i)).elim
      | inr j => exact congrArg Sum.inr (iinj eq)⟩
  let col (i : Fin m) := code hn (P i)
  have stay i s : col i s ∈ rainbowPool w := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((ok i).2.2.2.1 (inl_mem_disjSum.mpr (code_mem hn (P i) s)))).2⟩
  have unique {i j : Fin m} {s t : Segment} (eq : col i s=col j t) : i=j ∧ s=t := by
    have ij : i=j := by
      by_contra h
      change code hn (P i) s = code hn (P j) t at eq
      exact disjoint_left.mp (sep h) (inl_mem_disjSum.mpr (code_mem hn _ s))
        (inl_mem_disjSum.mpr (eq ▸ code_mem hn (P j) t))
    subst j
    exact ⟨rfl,code_inj hn _ (ok i).2.2.1 eq⟩
  have canonical i s : let e := endpoints u v i s; nd n hn (g e.1) (g e.2) = col i s := by
    cases s <;> simp [g,inn,internal,endpoints,col,code,(ok i).1,(ok i).2.1]
  have colour {a b} {i s} (e : (a,b)=endpoints u v i s ∨ (b,a)=endpoints u v i s) :
      nd n hn (g a) (g b)=col i s := by
    have h := canonical i s
    rcases e with eq|eq <;> rw [← eq] at h
    · exact h
    · exact (nd_symm hn _ _).trans h
  refine ⟨g,fun _ => rfl,istay,?_,fun i s => by dsimp only; rw [canonical]; exact stay i s⟩
  intro a b x y ab xy eq
  rcases ab with ⟨i,i₂,old₁,rfl,rfl⟩|⟨i,s,ab⟩ <;> rcases xy with ⟨k,l,old₂,rfl,rfl⟩|⟨j,t,xy⟩
  · rcases old old₁ old₂ eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · exact (freeC i i₂ old₁ (by change nd n hn (g (.inl i)) (g (.inl i₂)) ∈ _; rw [eq,colour xy]; exact stay _ _)).elim
  · exact (freeC k l old₂ (by change nd n hn (g (.inl k)) (g (.inl l)) ∈ _; rw [← eq,colour ab]; exact stay _ _)).elim
  · obtain ⟨rfl,rfl⟩ := unique ((colour ab).symm.trans (eq.trans (colour xy)))
    rcases ab with e|e <;> rcases xy with h|h <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e.trans h.symm)
    exacts [.inl ⟨h₁,h₂⟩,.inr ⟨h₁,h₂⟩,.inr ⟨h₂,h₁⟩,.inl ⟨h₂,h₁⟩]

end KotzigPathExtension
