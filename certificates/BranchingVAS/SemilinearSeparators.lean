import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity

namespace BvasEncoding
open scoped Pointwise
open Set Finset

abbrev Component := List ℕ × List (List ℕ)

def coords (d : ℕ) (l : List ℕ) (i : Fin d) := l.getD i.val 0

def period (d : ℕ) (P : List (List ℕ)) (j : Fin P.length) := coords d P[j]

def component (d : ℕ) (b : Component) : Set (Fin d → ℕ) :=
  coords d b.1 +ᵥ (AddSubmonoid.closure (Set.range (period d b.2)) : Set (Fin d → ℕ))

def decoded (d : ℕ) (L : List Component) : Set (Fin d → ℕ) :=
  {x | ∃ b ∈ L, x ∈ component d b}

theorem component_coordinates {d : ℕ} (b : Component) (x : Fin d → ℕ) :
    x ∈ component d b ↔ ∃ c : Fin b.2.length → ℕ, ∀ i : Fin d,
      x i = b.1.getD i.val 0 + ∑ j : Fin b.2.length, c j * (b.2[j]).getD i.val 0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := AddSubmonoid.mem_closure_range_iff_of_fintype.mp hy
    exact ⟨c, fun i => by simp [coords,period,Finset.sum_apply,nsmul_eq_mul]⟩
  · rintro ⟨c,h⟩
    refine ⟨∑ j, c j • period d b.2 j, AddSubmonoid.mem_closure_range_iff_of_fintype.mpr ⟨c,rfl⟩, ?_⟩
    funext i
    simpa [coords,period,Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul] using (h i).symm

private theorem coords_ofFn {d : ℕ} (v : Fin d → ℕ) : coords d (List.ofFn v) = v := by
  funext i
  simp [coords, List.getD_eq_getElem?_getD, i.isLt]

private theorem range_of_periods {d : ℕ} (P : Finset (Fin d → ℕ)) :
    Set.range (period d (P.toList.map List.ofFn)) = (P : Set (Fin d → ℕ)) := by
  classical
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    have entry := List.getElem_mem (l := P.toList.map List.ofFn) j.isLt
    obtain ⟨v,hv,he⟩ := List.mem_map.mp entry
    change coords d ((P.toList.map List.ofFn)[j.val]) ∈ P
    rw [←he,coords_ofFn]
    simpa using hv
  · intro h
    have entry : List.ofFn x ∈ P.toList.map List.ofFn :=
      List.mem_map.mpr ⟨x,by simpa using h,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp entry
    exact ⟨j,by simpa [period,List.get_eq_getElem] using (congrArg (coords d) hj).trans (coords_ofFn x)⟩

theorem linear_code {d : ℕ} {s : Set (Fin d → ℕ)} (hs : IsLinearSet s) :
    ∃ b : Component, component d b = s := by
  classical
  obtain ⟨a,P,rfl⟩ := isLinearSet_iff.mp hs
  exact ⟨(List.ofFn a,P.toList.map List.ofFn), by simp [component,coords_ofFn,range_of_periods]⟩

theorem code_iff {d : ℕ} {s : Set (Fin d → ℕ)} :
    IsSemilinearSet s ↔ ∃ L : List Component, decoded d L = s := by
  classical
  constructor
  · intro hs
    obtain ⟨F,linear,rfl⟩ := isSemilinearSet_iff.mp hs
    choose f hf using fun t : F => linear_code (linear t.1 t.2)
    refine ⟨F.attach.toList.map f, ?_⟩
    ext x
    constructor
    · rintro ⟨b,hb,hx⟩
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
      exact Set.mem_sUnion.mpr ⟨t.1,t.2,hf t ▸ hx⟩
    · intro hx
      obtain ⟨t,ht,hx⟩ := Set.mem_sUnion.mp hx
      let t' : F := ⟨t,ht⟩
      exact ⟨f t',List.mem_map.mpr ⟨t',by simp,rfl⟩, (hf t').symm ▸ hx⟩
  · rintro ⟨L,rfl⟩
    have eq : decoded d L = ⋃ b ∈ (L.toFinset : Set Component), component d b := by
      ext x
      simp [decoded]
    rw [eq]
    apply IsSemilinearSet.biUnion L.toFinset.finite_toSet
    intro b _
    exact ((IsLinearSet.closure_of_finite (Set.finite_range (period d b.2))).vadd _).isSemilinearSet

theorem complement_code {d : ℕ} (L : List Component) :
    ∃ K : List Component, ∀ x : Fin d → ℕ, x ∈ decoded d K ↔ x ∉ decoded d L := by
  obtain ⟨K,hK⟩ := code_iff.mp ((code_iff.mpr ⟨L,rfl⟩).compl)
  exact ⟨K,fun x => by rw [hK]; rfl⟩

/-- Membership as written in the formal BVAS separator statement. -/
def intMember {d : ℕ} (L : List Component) (v : Fin d → ℤ) : Prop :=
  ∃ b ∈ L, ∃ c : Fin b.2.length → ℕ, ∀ i : Fin d,
    v i = (b.1.getD i.val 0 : ℤ) +
      ∑ j : Fin b.2.length, (c j : ℤ) * (((b.2[j]).getD i.val 0 : ℕ) : ℤ)

private theorem intMember_cast {d : ℕ} (L : List Component) (x : Fin d → ℕ) :
    intMember L (fun i => (x i : ℤ)) ↔ x ∈ decoded d L := by
  constructor
  · rintro ⟨b,hb,c,hc⟩
    refine ⟨b,hb,(component_coordinates b x).mpr ⟨c, fun i => ?_⟩⟩
    have hi := hc i
    change (x i : ℤ) = _ at hi
    exact_mod_cast hi
  · rintro ⟨b,hb,hx⟩
    obtain ⟨c,hc⟩ := (component_coordinates b x).mp hx
    refine ⟨b,hb,c,fun i => ?_⟩
    change (x i : ℤ) = _
    exact_mod_cast hc i

private theorem intMember_nonnegative {d : ℕ} {L : List Component} {v : Fin d → ℤ}
    (h : intMember L v) : 0 ≤ v := by
  obtain ⟨b,_,c,hc⟩ := h
  intro i
  change 0 ≤ v i
  rw [hc i]
  positivity

theorem integer_complement {d : ℕ} (L : List Component) :
    ∃ K : List Component, ∀ v : Fin d → ℤ, intMember K v ↔ 0 ≤ v ∧ ¬intMember L v := by
  obtain ⟨K, hK⟩ := complement_code (d := d) L
  refine ⟨K, fun v => ?_⟩
  by_cases pos : 0 ≤ v
  · let x : Fin d → ℕ := fun i => (v i).toNat
    have e : (fun i => (x i : ℤ)) = v := funext fun i => Int.toNat_of_nonneg (pos i)
    rw [←e, intMember_cast, hK, intMember_cast]
    exact (and_iff_right (e.symm ▸ pos)).symm
  · exact iff_of_false (fun h => pos (intMember_nonnegative h)) (fun h => pos h.1)

/-- Turn a backward separator for a nonnegative target into the forward certificate
used in the reachability reduction. Negative targets admit the entire orthant. -/
theorem forward_of_backward {d : ℕ} (ax un bin : List (Fin d → ℤ)) (t : Fin d → ℤ)
    (backward : 0 ≤ t → ∃ T : List Component, intMember T t ∧
      (∀ v ∈ ax, 0 ≤ v → ¬intMember T v) ∧
      (∀ v r, 0 ≤ v → r ∈ un → intMember T (v+r) → intMember T v) ∧
      (∀ v w r, 0 ≤ v → 0 ≤ w → r ∈ bin → intMember T (v+w+r) →
        intMember T v ∨ intMember T w)) :
    ∃ S : List Component,
      (∀ v ∈ ax, 0 ≤ v → intMember S v) ∧
      (∀ v r, intMember S v → r ∈ un → 0 ≤ v+r → intMember S (v+r)) ∧
      (∀ v w r, intMember S v → intMember S w → r ∈ bin → 0 ≤ v+w+r →
        intMember S (v+w+r)) ∧ ¬intMember S t := by
  obtain ⟨T,hit,base,one,two⟩ : ∃ T : List Component,
      (0 ≤ t → intMember T t) ∧
      (∀ v ∈ ax, 0 ≤ v → ¬intMember T v) ∧
      (∀ v r, 0 ≤ v → r ∈ un → intMember T (v+r) → intMember T v) ∧
      (∀ v w r, 0 ≤ v → 0 ≤ w → r ∈ bin → intMember T (v+w+r) →
        intMember T v ∨ intMember T w) := by
    by_cases positive : 0 ≤ t
    · obtain ⟨T,hit,base,one,two⟩ := backward positive
      exact ⟨T,fun _ => hit,base,one,two⟩
    · exact ⟨[],by simpa [intMember] using positive,by simp [intMember],by simp [intMember],by simp [intMember]⟩
  obtain ⟨S,hS⟩ := integer_complement (d := d) T
  refine ⟨S,fun v hv hpos => (hS v).mpr ⟨hpos,base v hv hpos⟩,?_,?_,?_⟩
  · intro v r hv hr hpos
    obtain ⟨vpos,hv⟩ := (hS v).mp hv
    exact (hS _).mpr ⟨hpos,fun h => hv (one v r vpos hr h)⟩
  · intro v w r hv hw hr hpos
    obtain ⟨vpos,hv⟩ := (hS v).mp hv
    obtain ⟨wpos,hw⟩ := (hS w).mp hw
    exact (hS _).mpr ⟨hpos,fun h => (two v w r vpos wpos hr h).elim hv hw⟩
  · intro ht
    obtain ⟨positive,negative⟩ := (hS t).mp ht
    exact negative (hit positive)

end BvasEncoding
#print axioms BvasEncoding.forward_of_backward
