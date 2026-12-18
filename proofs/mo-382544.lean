import OMAStatements.S_mo_382544

namespace OMA.S_mo_382544

open FirstOrder FirstOrder.Language Filter

universe u v w

variable {L : Language.{u,v}} {P K : Set (Str.{u,v,w} L)} {A : Str.{u,v,w} L}

theorem relative_iff (sub : K ⊆ P) : ¬Extra P K ↔ Relative P K := by
  constructor
  · intro h
    refine ⟨Common K,fun A ha => ⟨fun ak => ⟨fun _ hφ => hφ A ak⟩,?_⟩⟩
    intro am
    by_contra an
    exact h ⟨A,ha,an,am⟩
  · rintro ⟨T,h⟩ ⟨B,bp,bk,bm⟩
    apply bk
    refine (h B bp).mpr ⟨fun φ hφ => bm.realize_of_mem φ ?_⟩
    exact fun C ck => ((h C (sub ck)).mp ck).realize_of_mem φ hφ

open Classical in
noncomputable def diagram (A : Str L) (F : Finset L.Sentence) : L.Sentence :=
  Formula.iInf (fun φ : F => if A ⊨ φ.val then φ.val else φ.val.not)

theorem diagram_spec (A B : Str L) (F : Finset L.Sentence) :
    B ⊨ diagram A F ↔ ∀ φ ∈ F, A ⊨ φ ↔ B ⊨ φ := by
  classical
  unfold diagram Sentence.Realize
  rw [Formula.realize_iInf]
  change (∀ φ : F, B ⊨ (if A ⊨ φ.val then φ.val else φ.val.not)) ↔
    ∀ φ ∈ F, A ⊨ φ ↔ B ⊨ φ
  simp only [Subtype.forall]
  refine forall_congr' fun φ => forall_congr' fun _ => ?_
  by_cases h : A ⊨ φ <;> simp [h]

theorem finite_iff : A ⊨ Common K ↔ Approximated K A := by
  classical
  constructor
  · intro h F
    by_contra bad
    have neg : (diagram A F).not ∈ Common K := by
      intro B hb
      rw [Sentence.realize_not,diagram_spec]
      exact fun p => bad ⟨B,hb,p⟩
    exact (Sentence.realize_not A).mp (h.realize_of_mem _ neg)
      ((diagram_spec A A F).mpr fun _ _ => Iff.rfl)
  · intro h
    refine ⟨fun φ hφ => ?_⟩
    obtain ⟨B,hb,hf⟩ := h {φ}
    exact (hf φ (Finset.mem_singleton_self _)).mpr (hφ B hb)

end OMA.S_mo_382544

namespace OMA.S_mo_382544

open FirstOrder FirstOrder.Language Filter

universe u v w

variable {L : Language.{u,v}} {P K : Set (Str.{u,v,w} L)} {A : Str.{u,v,w} L}

theorem ultrafilter_iff {U : Ultrafilter (Finset L.Sentence)}
    (hU : (U : Filter (Finset L.Sentence)) ≤ atTop) : A ⊨ Common K ↔ Ultra K A U := by
  classical
  constructor
  · intro h
    choose f hf he using (finite_iff.mp h)
    refine ⟨f,hf,elementarilyEquivalent_iff.mpr fun φ => ?_⟩
    rw [Ultraproduct.sentence_realize]
    have large := (eventually_finset_mem_atTop φ).filter_mono hU
    constructor
    · exact fun p => large.mono fun F hF => (he F φ hF).mp p
    · intro ev
      obtain ⟨F,hF,hp⟩ := (large.and ev).exists
      exact (he F φ hF).mpr hp
  · rintro ⟨f,hf,e⟩
    refine ⟨fun φ hφ => (elementarilyEquivalent_iff.mp e φ).mpr ?_⟩
    rw [Ultraproduct.sentence_realize]
    exact Eventually.of_forall fun F => hφ _ (hf F)

theorem sequence_iff [Countable L.Symbols] : A ⊨ Common K ↔ LimitOf K A := by
  classical
  constructor
  · intro h
    let _ : Nonempty L.Sentence := ⟨⊤⟩
    obtain ⟨s,hs⟩ := exists_surjective_nat L.Sentence
    let F := fun n => (Finset.range (n+1)).image s
    choose f hf he using fun n => (finite_iff.mp h) (F n)
    refine ⟨f,hf,fun φ => ?_⟩
    obtain ⟨i,rfl⟩ := hs φ
    exact (eventually_ge_atTop i).mono fun n hn =>
      he n _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),rfl⟩)
  · rintro ⟨f,hf,he⟩
    refine ⟨fun φ hφ => ?_⟩
    obtain ⟨n,hn⟩ := (he φ).exists
    exact hn.mpr (hφ _ (hf n))

theorem criteria (sub : K ⊆ P) : Tests P K := by
  refine ⟨relative_iff sub,?_,fun U hu => ?_,fun hc => ?_⟩
  · simp only [Extra,finite_iff]
  · simp only [Extra,ultrafilter_iff hu]
  · simp only [Extra,sequence_iff]

end OMA.S_mo_382544

namespace OMA.S_mo_382544

open FirstOrder FirstOrder.Language Filter
open Nat.Partrec (Code)

def atValue (a : Option ℕ) {n : ℕ} (φ : tags.BoundedFormula Empty n)
    (v : Empty → Unit) (x : Fin n → Unit) :=
  @BoundedFormula.Realize tags Unit (values a) _ _ φ v x

theorem stable {n : ℕ} (φ : tags.BoundedFormula Empty n) :
    ∀ᶠ k in (atTop : Filter ℕ), ∀ v x, atValue none φ v x ↔ atValue (some k) φ v x := by
  induction φ with
  | falsum => exact Eventually.of_forall fun _ _ _ => Iff.rfl
  | equal t s =>
    refine Eventually.of_forall fun _ _ _ => ?_
    simp only [atValue,BoundedFormula.Realize]
  | rel R ts =>
    change ℕ at R
    refine (eventually_gt_atTop R).mono fun k h _ _ => ?_
    change (none : Option ℕ) = some R ↔ some k = some R
    simp [h.ne']
  | imp p q ih jh =>
    exact (ih.and jh).mono fun _ h v x => imp_congr (h.1 v x) (h.2 v x)
  | all p ih =>
    refine ih.mono fun k h v x => ?_
    simp only [atValue,BoundedFormula.Realize]
    exact forall_congr' fun _ => h _ _

theorem convergence (φ : tags.Sentence) :
    ∀ᶠ k in (atTop : Filter ℕ), point none ⊨ φ ↔ point (some k) ⊨ φ :=
  (stable φ).mono fun _ h => h default default

theorem at_one (a : Option ℕ) : point a ∈ one :=
  show Subsingleton Unit from inferInstance

theorem different (k : ℕ) : ¬(point none ≅[tags] point (some k)) := by
  intro e
  let φ : tags.Sentence := BoundedFormula.rel (l := 0) k Fin.elim0
  have h := elementarilyEquivalent_iff.mp e φ
  change ((none : Option ℕ) = some k ↔ some k = some k) at h
  cases h.mpr rfl

theorem noStop {c : Code} (h : ¬(Code.eval c 0).Dom) : Extra one (Family c) := by
  refine ⟨point none,at_one _,?_,?_⟩
  · rintro ⟨_,k,_,e⟩
    exact different k e
  · refine ⟨fun φ hφ => ?_⟩
    obtain ⟨k,hk⟩ := (convergence φ).exists
    have no : Code.evaln k c 0 = none := by
      cases eq : Code.evaln k c 0 with
      | none => rfl
      | some x => exact (h (Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound eq⟩)).elim
    exact hk.mpr (hφ _ ⟨at_one _,k,no,rfl⟩)

end OMA.S_mo_382544

namespace OMA.S_mo_382544

open FirstOrder FirstOrder.Language Filter
open Nat.Partrec (Code)

theorem stopped {c : Code} (h : (Code.eval c 0).Dom) : ¬Extra one (Family c) := by
  classical
  rintro ⟨A,ha,out,models⟩
  obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
  obtain ⟨b,hb⟩ := Code.evaln_complete.mp hx
  have distinguish (k : ℕ) : ∃ φ : tags.Sentence, Code.evaln k c 0 = none →
      ¬(A ⊨ φ ↔ point (some k) ⊨ φ) := by
    by_cases hk : Code.evaln k c 0 = none
    · have hn : ¬(A ≅[tags] point (some k)) := fun e => out ⟨ha,k,hk,e⟩
      rw [elementarilyEquivalent_iff] at hn
      obtain ⟨φ,hφ⟩ := not_forall.mp hn
      exact ⟨φ,fun _ => hφ⟩
    · exact ⟨⊤,fun he => (hk he).elim⟩
  choose f hf using distinguish
  obtain ⟨B,⟨_,k,hk,e⟩,agr⟩ := finite_iff.mp models ((Finset.range b).image f)
  have lt : k < b := by
    by_contra! le
    have hm := Code.evaln_mono le hb
    rw [hk] at hm
    cases hm
  exact hf k hk ((agr (f k) (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr lt,rfl⟩)).trans
    (elementarilyEquivalent_iff.mp e _))

theorem outsider_iff (c : Code) : Extra one (Family c) ↔ ¬(Code.eval c 0).Dom :=
  ⟨fun e h => stopped h e,noStop⟩

theorem notRE : ¬REPred fun c : Code => Extra one (Family c) :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq outsider_iff)

theorem notDecidable : ¬ComputablePred fun c : Code => Relative one (Family c) := by
  intro h
  apply ComputablePred.halting_problem 0
  refine h.of_eq fun c => ?_
  have sub : Family c ⊆ one := fun _ hb => hb.1
  rw [← relative_iff sub,outsider_iff,not_not]

end OMA.S_mo_382544

open FirstOrder Filter OMA.S_mo_382544
open Nat.Partrec (Code)

theorem OMA.solution : type_of% @OMA.S_mo_382544.main := by
  exact ⟨fun _ _ _ sub => criteria sub,outsider_iff,notRE,notDecidable⟩
