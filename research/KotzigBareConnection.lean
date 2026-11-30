import research.KotzigBarePeeling
import research.KotzigPathExtension

/-! # The single short-path phase in the tree decomposition -/
namespace KotzigBareConnection
open Finset SimpleGraph KotzigBarePeeling KotzigPathExtension
variable {A : Type*} [DecidableEq A] {G : SimpleGraph A} {S : Finset A} {m b : ℕ}

/-- The graph recovered from the third cutoff adds exactly the specified
vertex-disjoint length-three paths. The isomorphism is pointwise on the core. -/
theorem reconnect (F : Bare G S m b) (m4 : 4 ≤ m) :
    ∃ (u v : Fin b → active F 3) (e : (↥(active F 3) ⊕ (Fin b × Bool)) ≃ S),
      (∀ i, u i ≠ v i) ∧ (∀ a, (e (.inl a)).val=a.val) ∧
      Function.Injective (fun z : Fin b × Bool => if z.2 then v z.1 else u z.1) ∧
      ∀ a b, G.Adj (e a).val (e b).val ↔ Joined (fun x y : active F 3 => G.Adj x.val y.val) u v a b := by
  classical
  let k₀ : Fin m := ⟨0,by omega⟩
  let k₁ : Fin m := ⟨1,by omega⟩
  let k₂ : Fin m := ⟨2,by omega⟩
  let k₃ : Fin m := ⟨3,by omega⟩
  let u (i : Fin b) : active F 3 := ⟨F.v (i,k₀),(at_vertex ..).mpr (.inl rfl)⟩
  let v (i : Fin b) : active F 3 := ⟨F.v (i,k₃),(at_vertex ..).mpr (.inr le_rfl)⟩
  let pos (z : Bool) := if z then k₂ else k₁
  have pint : Function.Injective pos := by
    intro x y eq; cases x <;> cases y <;> simp_all [pos,k₁,k₂]
  let old (x : active F 3) : S := ⟨x.val,(mem_filter.mp x.property).1⟩
  let new (z : Fin b × Bool) : S := ⟨F.v (z.1,pos z.2),F.mem _⟩
  let g := Sum.elim old new
  have sep (a : active F 3) (z : Fin b × Bool) : old a ≠ new z := by
    intro e
    have eq : a.val = F.v (z.1,pos z.2) := congrArg Subtype.val e
    have no := (at_vertex F 3 z.1 (pos z.2)).mp (eq ▸ a.property)
    cases k : z.2 <;> simp [pos,k₂,k₁,k] at no
  have inj : Function.Injective g := by
    intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : S => x.val) eq))
      | inr b => exact (sep a b eq).elim
    | inr a =>
      cases b with
      | inl b => exact (sep b a eq.symm).elim
      | inr z =>
        have same := F.v.injective (show F.v (a.1,pos a.2)=F.v (z.1,pos z.2) from congrArg Subtype.val eq)
        exact congrArg Sum.inr (Prod.ext (congrArg (fun z : Fin b × Fin m => z.1) same) (pint (congrArg (fun z : Fin b × Fin m => z.2) same)))
  have onto : Function.Surjective g := by
    intro a; by_cases inside : a.val ∈ active F 3
    · exact ⟨.inl ⟨a.val,inside⟩,Subtype.ext rfl⟩
    · have failure : ¬∀ i j, F.v (i,j)=a.val → j.val=0 ∨ 3 ≤ j.val :=
        fun h => inside (mem_filter.mpr ⟨a.property,h⟩)
      push Not at failure
      obtain ⟨i,j,eq,ne,lt⟩ := failure
      by_cases first : j.val=1
      · obtain rfl : j=k₁ := Fin.ext first
        exact ⟨.inr (i,false),Subtype.ext eq⟩
      · obtain rfl : j=k₂ := Fin.ext (by dsimp [k₂]; omega)
        exact ⟨.inr (i,true),Subtype.ext eq⟩
  let e := Equiv.ofBijective g ⟨inj,onto⟩
  let R (a b : active F 3) := G.Adj a.val b.val
  have sym {a b} : Joined R u v a b → Joined R u v b a := by
    rintro (⟨x,y,h,rfl,rfl⟩|⟨i,s,h⟩)
    · exact .inl ⟨y,x,h.symm,rfl,rfl⟩
    · exact .inr ⟨i,s,h.symm⟩
  have touch (i z a) (edge : G.Adj (e (.inr (i,z))).val (e a).val) : Joined R u v (.inr (i,z)) a := by
    cases z with
    | false =>
      obtain eq|eq := F.only i k₀ k₁ k₂ rfl rfl _ (e a).property edge
      · obtain rfl : a=.inl (u i) := e.injective (Subtype.ext eq)
        exact .inr ⟨i,.first,.inr rfl⟩
      · obtain rfl : a=.inr (i,true) := e.injective (Subtype.ext eq)
        exact .inr ⟨i,.middle,.inl rfl⟩
    | true =>
      obtain eq|eq := F.only i k₁ k₂ k₃ rfl rfl _ (e a).property edge
      · obtain rfl : a=.inr (i,false) := e.injective (Subtype.ext eq)
        exact .inr ⟨i,.middle,.inr rfl⟩
      · obtain rfl : a=.inl (v i) := e.injective (Subtype.ext eq)
        exact .inr ⟨i,.last,.inl rfl⟩
  have link (i s) : G.Adj (e (endpoints u v i s).1).val (e (endpoints u v i s).2).val := by
    cases s with
    | first => exact F.chain _ k₀ k₁ rfl
    | middle => exact F.chain _ k₁ k₂ rfl
    | last => exact F.chain _ k₂ k₃ rfl
  refine ⟨u,v,e,?_,fun _ => rfl,?_,fun a b => ⟨?_,?_⟩⟩
  · intro i eq
    have same := F.v.injective (show F.v (i,k₀)=F.v (i,k₃) from congrArg Subtype.val eq)
    have impossible := congrArg (fun x : Fin b × Fin m => x.2.val) same
    contradiction
  · rintro ⟨i,s⟩ ⟨j,t⟩ same
    have equal := congrArg Subtype.val same
    cases s <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at equal
    all_goals
      have indices := F.v.injective equal
      have first := congrArg Prod.fst indices
      change i=j at first
      have second := congrArg (fun z : Fin b × Fin m => z.2.val) indices
      dsimp [k₀,k₃] at second
      subst j
      first | rfl | omega
  · intro edge
    cases a with
    | inr a => exact touch a.1 a.2 _ edge
    | inl a =>
      cases b with
      | inl b => exact .inl ⟨a,b,edge,rfl,rfl⟩
      | inr b => exact sym (touch b.1 b.2 _ edge.symm)
  · rintro (⟨x,y,edge,rfl,rfl⟩|⟨i,s,h|h⟩)
    · exact edge
    · have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
      change a=_ at h₁; change b=_ at h₂; rw [h₁,h₂]; exact link i s
    · have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
      change b=_ at h₁; change a=_ at h₂; rw [h₁,h₂]; exact (link i s).symm

end KotzigBareConnection


