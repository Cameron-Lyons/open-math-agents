import research.KotzigBareBlocks
import research.KotzigPeelingGraph

/-! # Peeling the interiors of disjoint bare paths as leaf matchings -/
namespace KotzigBarePeeling
open SimpleGraph Finset KotzigWalkBlocks KotzigLeafPeeling
variable {A : Type*} [DecidableEq A] {m b : ℕ} {G : SimpleGraph A}

/-- Only internal positions need their neighbourhoods protected from
additional edges in the ambient induced forest. -/
structure Bare (G : SimpleGraph A) (S : Finset A) (m b : ℕ) extends Blocks G m b where
  mem : ∀ z, v z ∈ S
  only : ∀ i (a j c : Fin m), a.val+1=j.val → j.val+1=c.val →
    ∀ x ∈ S, G.Adj (v (i,j)) x → x=v (i,a) ∨ x=v (i,c)

open Classical in
def active {S : Finset A} (F : Bare G S m b) (k : ℕ) : Finset A :=
  S.filter (fun x => ∀ i j, F.v (i,j)=x → j.val=0 ∨ k ≤ j.val)

def column {S : Finset A} (F : Bare G S m b) (j : Fin m) := univ.image (fun i => F.v (i,j))

theorem at_vertex {S : Finset A} (F : Bare G S m b) (k : ℕ) (i : Fin b) (j : Fin m) :
    F.v (i,j) ∈ active F k ↔ j.val=0 ∨ k ≤ j.val := by
  classical
  constructor
  · intro h; exact (mem_filter.mp h).2 i j rfl
  · intro h; refine mem_filter.mpr ⟨F.mem _,?_⟩
    intro r t e; obtain rfl : t=j := congrArg Prod.snd (F.v.injective e); exact h

private theorem at_column {S : Finset A} (F : Bare G S m b) (i : Fin b) (j k : Fin m) :
    F.v (i,j) ∈ column F k ↔ j=k := by
  constructor
  · intro h; obtain ⟨_,_,e⟩ := mem_image.mp h; exact (congrArg Prod.snd (F.v.injective e)).symm
  · rintro rfl; exact mem_image_of_mem _ (mem_univ i)

private theorem transition {S : Finset A} (F : Bare G S m b) (j : Fin m) (nonzero : j.val ≠ 0) :
    active F j.val \ column F j = active F (j.val+1) := by
  classical
  ext x
  by_cases old : ∃ z, F.v z=x
  · obtain ⟨⟨i,t⟩,rfl⟩ := old
    rw [mem_sdiff,at_vertex,at_column,at_vertex]
    have eq : t=j ↔ t.val=j.val := Fin.ext_iff
    omega
  · have no (i) (t) : F.v (i,t)≠x := fun e => old ⟨_,e⟩
    simp [active,column,no]

private theorem one {S keep : Finset A} (F : Bare G S m b) (avoid : ∀ z, F.v z ∉ keep) (j : ℕ)
    (lo : 2 ≤ j) (hi : j+1 < m) :
    Restores G keep 1 (active F (j+1)) (active F j) := by
  classical
  let a : Fin m := ⟨j-1,by omega⟩
  let t : Fin m := ⟨j,by omega⟩
  let c : Fin m := ⟨j+1,hi⟩
  let Q := column F t
  have sub : Q ⊆ active F j := by
    intro x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact (at_vertex F j _ t).mpr (.inr le_rfl)
  have ex (x : Q) : ∃ i, F.v (i,t)=x.val := by simpa [Q,column] using x.property
  choose i pos using ex
  let parent : Q ↪ A := ⟨fun x => F.v (i x,c),fun x y eq => Subtype.ext ((pos x).symm.trans
    ((congrArg (fun z => F.v (z,t)) (congrArg Prod.fst (F.v.injective eq))).trans (pos y)))⟩
  have rest := transition F t (by dsimp [t]; omega)
  have stay (x : Q) : parent x ∈ active F j \ Q := by
    rw [show active F j \ Q = active F (j+1) from rest]
    exact (at_vertex F _ _ c).mpr (.inr le_rfl)
  have batch : Batch G (active F j) Q := by
    refine ⟨sub,parent,stay,fun x => ⟨sub x.property,(mem_sdiff.mp (stay x)).1,?_,?_⟩⟩
    · rw [← pos x]; exact F.chain _ t c rfl
    · intro z hz e; rw [← pos x] at e
      obtain eq|eq := F.only (i x) a t c (by dsimp [a,t]; omega) rfl _ (mem_filter.mp hz).1 e
      · rw [eq] at hz
        have low := (at_vertex F j _ a).mp hz
        dsimp [a] at low; omega
      · exact eq
  refine Restores.step (Q:=Q) (rest ▸ Restores.nil _) batch ?_
  apply Finset.disjoint_left.mpr; intro x mem h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact avoid _ mem

private theorem compose {Q R S keep : Finset A} {k l : ℕ} (a : Restores G keep k Q R) (b : Restores G keep l R S) :
    Restores G keep (k+l) Q S := by
  induction b with
  | nil => exact a
  | step _ batch clean ih => exact .step (ih a) batch clean

/-- After the middle pair has been removed from each path, all other
internal vertices can be peeled in m-4 simultaneous leaf-matchings. -/
theorem layers {S keep : Finset A} (F : Bare G S m b) (m4 : 4 ≤ m) (avoid : ∀ z, F.v z ∉ keep) :
    Restores G keep (m-4) (active F (m-1)) (active F 3) := by
  have build (k) (bound : 3+k < m) : Restores G keep k (active F (3+k)) (active F 3) := by
    induction k with
    | zero => exact .nil _
    | succ k ih =>
      have first := one F avoid (3+k) (by omega) (by omega)
      have tail := ih (by omega)
      simpa [Nat.add_comm 1 k,Nat.add_assoc] using compose first tail
  simpa only [show 3+(m-4)=m-1 by omega] using build (m-4) (by omega)

end KotzigBarePeeling


