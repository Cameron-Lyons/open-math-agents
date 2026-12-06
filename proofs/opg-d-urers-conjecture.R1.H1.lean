import OMAReductions.R_opg_d_urers_conjecture_R1

/-!
# Non-Overlapping Edge Unfoldings of All 4-Vertex and 5-Vertex Convex 3-Polytopes (`opg-d-urers-conjecture.R1.H1`)

We prove that every convexly irreducible set `S : Finset E3` with `4 ≤ S.card ≤ 5` and
`(interior (convexHull ℝ (S : Set E3))).Nonempty` admits a non-overlapping edge unfolding
into `ℝ²`.

Proof overview:
1. **Geometric primitives**: Planar `2D` signed-area (`det2`), `3D` Gram-determinant angle
   bounds (`angle_sum_lt_two_pi`, `spherical_triangle_lt`), convex 4-cone angle-sum bound
   (`quad_cone_angle_sum_lt_two_pi`), monotonic open-sector disjointness for 3- and 4-cones
   (`disjoint_open_sector_chain_4`), and Law-of-Cosines distance growth under planar unfolding
   (`dist_lt_of_unfolded_angle`).
2. **Tetrahedra (`S.card = 4`)**: Star unfolding from the base facet across its three edges;
   the dual graph is `K_{1,3}`, and pairwise disjointness follows from half-plane separation
   and `3D` vertex-cone bounds at the three base vertices.
3. **Radon classification for `S.card = 5`**: An affine dependence among 5 points in `ℝ³`
   with convex irreducibility splits into strictly two combinatorial types:
   - **Quadrilateral pyramids** (`(2,2)` Radon partition + apex): explicit H-representation by
     5 facet functionals classifies all 5 facets and 4 base edges. Unfolding all 4 triangular
     flaps outward across the 4 base edges yields dual tree `K_{1,4}`; base-vs-flap pairs are
     separated by base-edge half-planes, adjacent flaps by `3D` vertex cones, and opposite
     flaps either by parallel disjoint half-planes or by a `3D` cone at the intersection of
     the two opposite base-edge lines.
   - **Triangular bipyramids** (`(2,3)` Radon partition): explicit H-representation by 6 facet
     functionals classifies all 6 triangular facets and 5 uncut edges of the star cut at one
     equatorial vertex (double-star dual tree across the opposite equator edge). Thirteen of
     the fifteen facet pairs are separated by the four unfolded vertex cones (two 3-cones and
     two 4-cones), and the remaining two opposite pairs are strictly separated by the
     perpendicular bisectors of the unfolded images of the cut vertex via the Law of Cosines.
-/
open Set
open scoped Topology
open OMA.S_opg_d_urers_conjecture
namespace OMA.P_opg_d_urers_conjecture_R1_H1
private lemma snz {G : Type*} [AddGroup G] {a b : G} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h
/- ## Planar 2D geometry and 3D spherical angle bounds -/
private def det2 (a b : E2) : ℝ := a 0*b 1 - a 1*b 0
private def rot90 (a : E2) : E2 := WithLp.toLp 2 ![-(a 1),a 0]
private def refl2 (a : E2) : E2 := WithLp.toLp 2 ![a 0,-(a 1)]
private lemma inner_e2 (a b : E2) : inner ℝ a b=a 0*b 0+a 1*b 1 := by
 rw [PiLp.inner_apply,Fin.sum_univ_two]
 simp only [RCLike.inner_apply,conj_trivial]
 ring
private lemma norm_sq_e2 (a : E2) : ‖a‖^2=a 0^2+a 1^2 := by
 rw [← real_inner_self_eq_norm_sq,inner_e2]
 ring
private lemma inner_rot90_self (a : E2) : inner ℝ a (rot90 a)=0 := by
 rw [inner_e2];simp [rot90];ring
private lemma inner_rot90_left (a b : E2) : inner ℝ (rot90 a) b=det2 a b := by
 rw [inner_e2];simp [rot90,det2];ring
private lemma inner_rot90_right (a b : E2) : inner ℝ a (rot90 b)=-det2 a b := by
 rw [inner_e2];simp [rot90,det2];ring
private lemma inner_rot90_rot90 (a b : E2) : inner ℝ (rot90 a) (rot90 b)=inner ℝ a b := by
 rw [inner_e2,inner_e2];simp [rot90];ring
private lemma norm_rot90 (a : E2) : ‖rot90 a‖=‖a‖ := by
 have hsq : ‖rot90 a‖^2=‖a‖^2 := by rw [norm_sq_e2,norm_sq_e2];simp [rot90];ring
 nlinarith [norm_nonneg (rot90 a),norm_nonneg a]
private lemma det2_symm (a b : E2) : det2 b a=-det2 a b := by unfold det2;ring
private lemma det2_add_right (a b c : E2) : det2 a (b+c)=det2 a b+det2 a c := by unfold det2;simp;ring
private lemma det2_add_left (a b c : E2) : det2 (a+b) c=det2 a c+det2 b c := by unfold det2;simp;ring
private lemma det2_smul_right (a : E2) (c : ℝ) (b : E2) : det2 a (c•b)=c*det2 a b := by unfold det2;simp;ring
private lemma det2_smul_left (c : ℝ) (a b : E2) : det2 (c•a) b=c*det2 a b := by unfold det2;simp;ring
private lemma det2_self (a : E2) : det2 a a=0 := by unfold det2;ring
private lemma det2_rot90_right (a b : E2) : det2 a (rot90 b)=inner ℝ a b := by rw [inner_e2];simp [det2,rot90]
private lemma det2_rot90_left (a b : E2) : det2 (rot90 a) b=-inner ℝ a b := by
 rw [det2_symm,det2_rot90_right,real_inner_comm]
private lemma e2_decomp {u : E2} (hu : ‖u‖=1) (x : E2) :
   x=inner ℝ u x•u+det2 u x•rot90 u := by
 have hsq : u 0^2+u 1^2=1 := by
   have := norm_sq_e2 u;rw [hu,one_pow] at this;linarith
 ext i
 fin_cases i
 · simp [inner_e2,det2,rot90];linear_combination -x 0*hsq
 · simp [inner_e2,det2,rot90];linear_combination -x 1*hsq
private lemma inner_sq_add_det2_sq {u x : E2} (hu : ‖u‖=1) :
   (inner ℝ u x)^2+(det2 u x)^2=‖x‖^2 := by
 have hsq : u 0^2+u 1^2=1 := by
   have := norm_sq_e2 u;rw [hu,one_pow] at this;linarith
 rw [inner_e2,det2,norm_sq_e2];nlinarith
private lemma refl2_inner (a b : E2) : inner ℝ (refl2 a) (refl2 b)=inner ℝ a b := by
 rw [inner_e2,inner_e2];simp [refl2]
private lemma refl2_det2 (a b : E2) : det2 (refl2 a) (refl2 b)=-det2 a b := by
 simp [det2,refl2];ring
private lemma refl2_norm (a : E2) : ‖refl2 a‖=‖a‖ := by
 have hsq : ‖refl2 a‖^2=‖a‖^2 := by rw [norm_sq_e2,norm_sq_e2];simp [refl2]
 nlinarith [norm_nonneg (refl2 a),norm_nonneg a]
private lemma refl2_add (a b : E2) : refl2 (a+b)=refl2 a+refl2 b := by
 ext i;fin_cases i <;> simp [refl2] <;> ring
private lemma refl2_smul (c : ℝ) (a : E2) : refl2 (c•a)=c•refl2 a := by
 ext i;fin_cases i <;> simp [refl2]
private lemma norm_unit_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
   ‖‖v‖⁻¹•v‖=1 := by
 have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
 rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
private lemma inner_of_dist {P1 Q1 R1 : E3} {p1 q1 r1 : E2}
   (h1 : dist p1 q1=dist P1 Q1) (h2 : dist r1 q1=dist R1 Q1) (h3 : dist p1 r1=dist P1 R1) :
   inner ℝ (p1 - q1) (r1 - q1)=inner ℝ (P1 - Q1) (R1 - Q1) := by
 have h2d := norm_sub_sq_real (p1 - q1) (r1 - q1)
 have h3d := norm_sub_sq_real (P1 - Q1) (R1 - Q1)
 rw [sub_sub_sub_cancel_right] at h2d h3d
 simp only [dist_eq_norm] at h1 h2 h3
 rw [h1,h2,h3] at h2d
 linarith
private lemma gram_det_pos_of_linearIndependent {U V W : E3}
   (hU : ‖U‖=1) (hV : ‖V‖=1) (hW : ‖W‖=1)
   (hli : LinearIndependent ℝ ![U,V,W]) :
   let a := inner ℝ U V
   let b := inner ℝ U W
   let c := inner ℝ V W
   |a| < 1 /\ |b| < 1 /\ |c| < 1 /\ 0 < 1+2*a*b*c - a^2 - b^2 - c^2 := by
 intro a b c
 have hUU : inner ℝ U U=1 := by rw [real_inner_self_eq_norm_sq,hU,one_pow]
 have hVV : inner ℝ V V=1 := by rw [real_inner_self_eq_norm_sq,hV,one_pow]
 have hWW : inner ℝ W W=1 := by rw [real_inner_self_eq_norm_sq,hW,one_pow]
 have hpair : ∀ (i j : Fin 3),i ≠ j →
     |inner ℝ (![U,V,W] i) (![U,V,W] j)| < 1 := by
   intro i j hij
   have hni : ‖![U,V,W] i‖=1 := by fin_cases i <;> assumption
   have hnj : ‖![U,V,W] j‖=1 := by fin_cases j <;> assumption
   have hle : |inner ℝ (![U,V,W] i) (![U,V,W] j)| <= 1 := by
     have h := abs_real_inner_le_norm (![U,V,W] i) (![U,V,W] j)
     rwa [hni,hnj,mul_one] at h
   rcases lt_or_eq_of_le hle with hlt | heq
   · exact hlt
   · exfalso
     set t : ℝ := inner ℝ (![U,V,W] i) (![U,V,W] j)
     have ht2 : t^2=1 := by
       have : |t|^2=1 := by rw [heq,one_pow]
       rwa [sq_abs] at this
     have hdiff0 : ‖![U,V,W] j - t•![U,V,W] i‖^2=0 := by
       have hcomm : inner ℝ (![U,V,W] j) (![U,V,W] i)=t := real_inner_comm _ _
       rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
         inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
       simp only [conj_trivial]
       rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hni,hnj,one_pow,hcomm]
       change 1 - t*t - (t*t - t*(t*1))=0
       linear_combination -ht2
     have hvec0 : ![U,V,W] j - t•![U,V,W] i=0 :=
       norm_eq_zero.mp (by nlinarith [norm_nonneg (![U,V,W] j - t•![U,V,W] i)])
     let f : Fin 3 -> ℝ := fun k => if k=j then 1 else if k=i then -t else 0
     have hsum : ∑ k : Fin 3,f k•![U,V,W] k=0 := by
       have h1 : ∑ k : Fin 3,f k•![U,V,W] k =
           (1 : ℝ)•![U,V,W] j+(-t)•![U,V,W] i := by
         rw [Fin.sum_univ_three]
         fin_cases i <;> fin_cases j <;> simp_all [f] <;> abel
       rw [h1,one_smul,neg_smul,← sub_eq_add_neg]
       exact hvec0
     have hf0 := Fintype.linearIndependent_iff.mp hli f hsum j
     simp [f] at hf0
 have ha : |a| < 1 := hpair 0 1 (by decide)
 have hb : |b| < 1 := hpair 0 2 (by decide)
 have hc : |c| < 1 := hpair 1 2 (by decide)
 have h1a2 : 0 < 1 - a^2 := by
   have : a^2 < 1 := by
     have h1 : |a|^2 < 1^2 := sq_lt_sq' (by linarith [abs_nonneg a]) ha
     simpa [sq_abs] using h1
   linarith
 set lam : ℝ := (c - a*b) / (1 - a^2)
 let Z : E3 := W - b•U - lam•(V - a•U)
 have hZ_ne : Z ≠ 0 := by
   intro hZ0
   let f : Fin 3 -> ℝ := ![lam*a - b,-lam,1]
   have hsum : ∑ k : Fin 3,f k•![U,V,W] k=0 := by
     rw [Fin.sum_univ_three]
     change (lam*a - b)•U+(-lam)•V+(1 : ℝ)•W=0
     rw [one_smul]
     have hrew : (lam*a - b)•U+(-lam)•V+W=Z := by
       dsimp only [Z];rw [smul_sub,sub_smul,neg_smul,mul_smul];abel
     rw [hrew,hZ0]
   have hf2 := Fintype.linearIndependent_iff.mp hli f hsum 2
   simp [f] at hf2
 have hZ_pos : 0 < inner ℝ Z Z := by
   rw [real_inner_self_eq_norm_sq]
   exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hZ_ne)
 have hWU : inner ℝ W U=b := real_inner_comm _ _
 have hVU : inner ℝ V U=a := real_inner_comm _ _
 have hWV : inner ℝ W V=c := real_inner_comm _ _
 have hZU : inner ℝ Z U=0 := by
   dsimp only [Z]
   rw [inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_sub_left,
     inner_smul_left]
   simp only [conj_trivial,hWU,hVU,hUU];ring
 have hZV : inner ℝ Z V=0 := by
   dsimp only [Z]
   rw [inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_sub_left,
     inner_smul_left]
   simp only [conj_trivial,hWV,hVV]
   change c - b*a - lam*(1 - a*a)=0
   dsimp only [lam];field_simp [h1a2.ne'];ring
 have hZZ : inner ℝ Z Z=(1+2*a*b*c - a^2 - b^2 - c^2) / (1 - a^2) := by
   have h1 : inner ℝ Z Z=inner ℝ Z W := by
     conv_lhs => rhs;dsimp only [Z]
     rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
       inner_sub_right,inner_smul_right,hZU,hZV];ring
   rw [h1]
   dsimp only [Z]
   rw [inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_sub_left,
     inner_smul_left]
   simp only [conj_trivial,hWW]
   change 1 - b*b - lam*(c - a*b)=_
   dsimp only [lam];field_simp [h1a2.ne'];ring
 have hnum_pos : 0 < 1+2*a*b*c - a^2 - b^2 - c^2 := by
   rw [hZZ,div_pos_iff_of_pos_right h1a2] at hZ_pos;exact hZ_pos
 exact ⟨ha,hb,hc,hnum_pos⟩
private lemma angle_bounds_of_gram {a b c : ℝ}
   (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1)
   (hdet : 0 < 1+2*a*b*c - a^2 - b^2 - c^2) :
   let α := Real.arccos a
   let β := Real.arccos b
   let γ := Real.arccos c
   0 < α /\ α < Real.pi /\ 0 < β /\ β < Real.pi /\ 0 < γ /\ γ < Real.pi ∧
     α+β+γ < 2*Real.pi /\ α < β+γ := by
 intro α β γ
 have ha' := abs_lt.mp ha
 have hb' := abs_lt.mp hb
 have hc' := abs_lt.mp hc
 have hα0 : 0 < α := Real.arccos_pos.mpr ha'.2
 have hαπ : α < Real.pi := Real.arccos_lt_pi.mpr ha'.1
 have hβ0 : 0 < β := Real.arccos_pos.mpr hb'.2
 have hβπ : β < Real.pi := Real.arccos_lt_pi.mpr hb'.1
 have hγ0 : 0 < γ := Real.arccos_pos.mpr hc'.2
 have hγπ : γ < Real.pi := Real.arccos_lt_pi.mpr hc'.1
 have hca : Real.cos α=a := Real.cos_arccos ha'.1.le ha'.2.le
 have hcb : Real.cos β=b := Real.cos_arccos hb'.1.le hb'.2.le
 have hcc : Real.cos γ=c := Real.cos_arccos hc'.1.le hc'.2.le
 have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
 have hsc : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
 have hprod : 0 < (Real.cos (β - γ) - Real.cos α)*(Real.cos α - Real.cos (β+γ)) := by
   rw [Real.cos_sub,Real.cos_add]
   have hs1 := Real.sin_sq_add_cos_sq β
   have hs2 := Real.sin_sq_add_cos_sq γ
   rw [hcb] at hs1;rw [hcc] at hs2;rw [hca,hcb,hcc]
   nlinarith
 have hdiff : Real.cos (β+γ) < Real.cos (β - γ) := by
   rw [Real.cos_sub,Real.cos_add];nlinarith [mul_pos hsb hsc]
 have hcos_lt : Real.cos (β+γ) < Real.cos α := by
   by_contra hle;push Not at hle
   nlinarith
 have hsum : α+β+γ < 2*Real.pi := by
   by_cases hbc : β+γ <= Real.pi
   · linarith
   · push Not at hbc
     have hmem1 : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hα0.le,hαπ.le⟩
     have hmem2 : 2*Real.pi - (β+γ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith,by linarith⟩
     have hlt_cos : Real.cos (2*Real.pi - (β+γ)) < Real.cos α := by
       rwa [Real.cos_two_pi_sub]
     have hlt_ang : α < 2*Real.pi - (β+γ) := by
       by_contra hge;push Not at hge
       have := Real.strictAntiOn_cos.antitoneOn hmem2 hmem1 hge
       linarith
     linarith
 have htri : α < β+γ := by
   by_cases hbc : β+γ <= Real.pi
   · by_contra hge;push Not at hge
     have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith,hbc⟩ ⟨hα0.le,hαπ.le⟩ hge
     linarith
   · linarith
 exact ⟨hα0,hαπ,hβ0,hβπ,hγ0,hγπ,hsum,htri⟩
private lemma spherical_angle_tri_lt {U V W : E3}
   (hU : ‖U‖=1) (hV : ‖V‖=1) (hW : ‖W‖=1)
   (hli : LinearIndependent ℝ ![U,V,W]) :
   Real.arccos (inner ℝ U W) < Real.arccos (inner ℝ U V)+Real.arccos (inner ℝ V W) := by
 have hli' : LinearIndependent ℝ ![U,W,V] := by
   let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
   have hcomp := hli.comp σ σ.injective
   have heq : ![U,V,W] ∘ σ=![U,W,V] := by
     ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]
   rwa [heq] at hcomp
 obtain ⟨ha,hb,hc,hdet⟩ := gram_det_pos_of_linearIndependent hU hW hV hli'
 have hbnd := angle_bounds_of_gram ha hb hc hdet
 have hcomm : inner ℝ W V=inner ℝ V W := real_inner_comm _ _
 rw [hcomm] at hbnd
 exact hbnd.2.2.2.2.2.2.2
private lemma angle_add_of_pos_comb {A B : E3} {s t : ℝ}
   (hA : ‖A‖=1) (hB : ‖B‖=1) (hli : LinearIndependent ℝ ![A,B])
   (hs : 0 < s) (ht : 0 < t) :
   let C := ‖s•A+t•B‖⁻¹•(s•A+t•B)
   Real.arccos (inner ℝ A C)+Real.arccos (inner ℝ C B)=Real.arccos (inner ℝ A B) := by
 intro C
 have hAB_ne : s•A+t•B ≠ 0 := by
   intro h0
   have hsum : ∑ k : Fin 2,(![s,t] k)•(![A,B] k)=0 := by
     rw [Fin.sum_univ_two];simpa using h0
   have hs0 := Fintype.linearIndependent_iff.mp hli ![s,t] hsum 0
   simp at hs0;linarith
 have hC : ‖C‖=1 := norm_unit_vec hAB_ne
 have hAA : inner ℝ A A=1 := by rw [real_inner_self_eq_norm_sq,hA,one_pow]
 have hBB : inner ℝ B B=1 := by rw [real_inner_self_eq_norm_sq,hB,one_pow]
 have hab_lt : |inner ℝ A B| < 1 := by
   have hle : |inner ℝ A B| <= 1 := by
     have h := abs_real_inner_le_norm A B;rwa [hA,hB,mul_one] at h
   rcases lt_or_eq_of_le hle with hlt | heq
   · exact hlt
   · exfalso
     set c := inner ℝ A B
     have hc2 : c^2=1 := by
       have h1 : |c|^2=1 := by rw [heq,one_pow]
       rwa [sq_abs] at h1
     have hBA : inner ℝ B A=c := real_inner_comm A B
     have hsq : ‖B - c•A‖^2=0 := by
       rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
         inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
       simp only [conj_trivial,hAA,hBB,hBA]
       change 1 - c*c - (c*c - c*(c*1))=0
       linear_combination -hc2
     have h0 : B - c•A=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (B - c•A)])
     have hsum : ∑ k : Fin 2,(![-c,1] k)•(![A,B] k)=0 := by
       rw [Fin.sum_univ_two];simp [neg_smul];rw [← sub_eq_neg_add];exact h0
     have h10 := Fintype.linearIndependent_iff.mp hli ![-c,1] hsum 1
     simp at h10
 have hab' := abs_lt.mp hab_lt
 set θ := Real.arccos (inner ℝ A B)
 have hθ0 : 0 < θ := Real.arccos_pos.mpr hab'.2
 have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hab'.1
 have hcosθ : Real.cos θ=inner ℝ A B := Real.cos_arccos hab'.1.le hab'.2.le
 have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
 set W : E3 := B - Real.cos θ•A
 have hW_norm_sq : ‖W‖^2=Real.sin θ^2 := by
   have hBA : inner ℝ B A=Real.cos θ := by rw [real_inner_comm,hcosθ]
   have hAB' : inner ℝ A B=Real.cos θ := hcosθ.symm
   rw [← real_inner_self_eq_norm_sq]
   dsimp only [W]
   rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_left,inner_smul_right,
     inner_smul_left,inner_smul_right]
   simp only [conj_trivial,hAA,hBB,hBA,hAB']
   nlinarith [Real.sin_sq_add_cos_sq θ]
 have hW_norm : ‖W‖=Real.sin θ := by nlinarith [norm_nonneg W,hsinθ]
 set E : E3 := (Real.sin θ)⁻¹•W
 have hAE : inner ℝ A E=0 := by
   dsimp only [E,W]
   rw [inner_smul_right,inner_sub_right,inner_smul_right,hAA,← hcosθ]
   simp
 have hEE : inner ℝ E E=1 := by
   rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hsinθ.le),
     hW_norm,inv_mul_cancel₀ hsinθ.ne',one_pow]
 have hB_eq : B=Real.cos θ•A+Real.sin θ•E := by
   dsimp only [E,W]
   rw [smul_inv_smul₀ hsinθ.ne'];abel
 set L : ℝ := ‖s•A+t•B‖
 have hL_pos : 0 < L := norm_pos_iff.mpr hAB_ne
 set x : ℝ := (s+t*Real.cos θ) / L
 set y : ℝ := (t*Real.sin θ) / L
 have hEA : inner ℝ E A=0 := by rw [real_inner_comm];exact hAE
 have hC_eq : C=x•A+y•E := by
   have hAB : s•A+t•B=(s+t*Real.cos θ)•A+(t*Real.sin θ)•E := by
     rw [hB_eq,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]
   change L⁻¹•(s•A+t•B)=x•A+y•E
   rw [hAB,smul_add,smul_smul,smul_smul]
   simp only [x,y,div_eq_inv_mul]
 have hAC : inner ℝ A C=x := by
   rw [hC_eq,inner_add_right,inner_smul_right,inner_smul_right,hAA,hAE];ring
 have hCB : inner ℝ C B=x*Real.cos θ+y*Real.sin θ := by
   rw [hC_eq,hB_eq]
   simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
     conj_trivial,hAA,hEE,hAE,hEA]
   ring
 have hxy_sq : x^2+y^2=1 := by
   have h1 : inner ℝ C C=1 := by rw [real_inner_self_eq_norm_sq,hC,one_pow]
   rw [hC_eq] at h1
   simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
     conj_trivial,hAA,hEE,hAE,hEA] at h1
   nlinarith only [h1]
 have hy_pos : 0 < y := div_pos (mul_pos ht hsinθ) hL_pos
 have hx_lt : |x| < 1 := by
   have h2 : x^2 < 1 := by nlinarith only [hxy_sq,hy_pos]
   rw [abs_lt];constructor <;> nlinarith only [h2]
 have hx' := abs_lt.mp hx_lt
 set φ := Real.arccos x
 have hφ0 : 0 < φ := Real.arccos_pos.mpr hx'.2
 have hφπ : φ < Real.pi := Real.arccos_lt_pi.mpr hx'.1
 have hcosφ : Real.cos φ=x := Real.cos_arccos hx'.1.le hx'.2.le
 have hsinφ : Real.sin φ=y := by
   have hsq := Real.sin_sq_add_cos_sq φ
   have hsp : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
   rw [hcosφ] at hsq
   nlinarith only [hsq,hxy_sq,hsp,hy_pos]
 have hφ_lt_θ : φ < θ := by
   have hsin_sub : 0 < Real.sin (θ - φ) := by
     rw [Real.sin_sub,hcosφ,hsinφ]
     dsimp only [x,y]
     have : Real.sin θ*((s+t*Real.cos θ) / L) - Real.cos θ*(t*Real.sin θ / L) =
         (s*Real.sin θ) / L := by ring
     rw [this]
     exact div_pos (mul_pos hs hsinθ) hL_pos
   by_contra hge;push Not at hge
   have h1 : 0 <= φ - θ := by linarith
   have h2 : φ - θ <= Real.pi := by linarith
   have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
   have h4 : Real.sin (θ - φ)=-Real.sin (φ - θ) := by
     rw [← Real.sin_neg];congr 1;ring
   linarith
 have hCB_cos : inner ℝ C B=Real.cos (θ - φ) := by
   rw [hCB,Real.cos_sub,hcosφ,hsinφ];ring
 rw [hAC,hCB_cos,Real.arccos_cos (by linarith) (by linarith)]
 dsimp only [φ]
 ring
private lemma linearIndependent_unit_3 {A B C : E3} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
   (hli : LinearIndependent ℝ ![A,B,C]) :
   LinearIndependent ℝ ![‖A‖⁻¹•A,‖B‖⁻¹•B,‖C‖⁻¹•C] := by
 have hn1 : ‖A‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hA)
 have hn2 : ‖B‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hB)
 have hn3 : ‖C‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hC)
 rw [Fintype.linearIndependent_iff] at hli ⊢
 intro g hg k
 have hg' : ∑ j : Fin 3,(g j*![‖A‖⁻¹,‖B‖⁻¹,‖C‖⁻¹] j)•![A,B,C] j=0 := by
   rw [← hg];refine Finset.sum_congr rfl fun j _ => ?_;fin_cases j <;> simp [mul_smul]
 have h0 := hli _ hg' k
 fin_cases k
 · exact (mul_eq_zero.mp h0).resolve_right hn1
 · exact (mul_eq_zero.mp h0).resolve_right hn2
 · exact (mul_eq_zero.mp h0).resolve_right hn3
private lemma quad_cone_core {A B C D Q : E3}
   (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : C ≠ 0) (hD0 : D ≠ 0) (hQ0 : Q ≠ 0)
   (hli1 : LinearIndependent ℝ ![A,B,Q])
   (hli2 : LinearIndependent ℝ ![C,D,Q])
   (hCcomb : ∃ s t : ℝ,0 < s /\ 0 < t /\ C=s•A+t•Q)
   (hDcomb : ∃ s t : ℝ,0 < s /\ 0 < t /\ D=s•B+t•Q) :
   let uA := ‖A‖⁻¹•A
   let uB := ‖B‖⁻¹•B
   let uC := ‖C‖⁻¹•C
   let uD := ‖D‖⁻¹•D
   Real.arccos (inner ℝ uA uC)+Real.arccos (inner ℝ uC uD) +
     Real.arccos (inner ℝ uD uB)+Real.arccos (inner ℝ uB uA) < 2*Real.pi := by
 rcases hCcomb with ⟨s1_,t1,hs1_,ht1,hCeq⟩
 rcases hDcomb with ⟨s2_,t2,hs2_,ht2_,hDeq⟩
 intro uA uB uC uD
 set uQ := ‖Q‖⁻¹•Q
 have huA : ‖uA‖=1 := norm_unit_vec hA0
 have huB : ‖uB‖=1 := norm_unit_vec hB0
 have huC : ‖uC‖=1 := norm_unit_vec hC0
 have huD : ‖uD‖=1 := norm_unit_vec hD0
 have huQ : ‖uQ‖=1 := norm_unit_vec hQ0
 have hli1u : LinearIndependent ℝ ![uA,uB,uQ] := linearIndependent_unit_3 hA0 hB0 hQ0 hli1
 have hli2u : LinearIndependent ℝ ![uC,uD,uQ] := linearIndependent_unit_3 hC0 hD0 hQ0 hli2
 have hliAQ : LinearIndependent ℝ ![uA,uQ] := by
   let f : Fin 2 -> Fin 3 := ![0,2]
   have hcomp := hli1u.comp f (by intro i j h;fin_cases i <;> fin_cases j <;> simp [f] at h ⊢)
   have heq : ![uA,uB,uQ] ∘ f=![uA,uQ] := by ext i;fin_cases i <;> simp [f]
   rwa [heq] at hcomp
 have hliBQ : LinearIndependent ℝ ![uB,uQ] := by
   let f : Fin 2 -> Fin 3 := ![1,2]
   have hcomp := hli1u.comp f (by intro i j h;fin_cases i <;> fin_cases j <;> simp [f] at h ⊢)
   have heq : ![uA,uB,uQ] ∘ f=![uB,uQ] := by ext i;fin_cases i <;> simp [f]
   rwa [heq] at hcomp
 have hC_pos : uC=‖(s1_*‖A‖)•uA+(t1*‖Q‖)•uQ‖⁻¹•((s1_*‖A‖)•uA+(t1*‖Q‖)•uQ) := by
   have h1 : (s1_*‖A‖)•uA+(t1*‖Q‖)•uQ=C := by
     dsimp only [uA,uQ]
     rw [mul_smul,mul_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hA0),
       smul_inv_smul₀ (norm_ne_zero_iff.mpr hQ0),hCeq]
   rw [h1]
 have hD_pos : uD=‖(s2_*‖B‖)•uB+(t2*‖Q‖)•uQ‖⁻¹•((s2_*‖B‖)•uB+(t2*‖Q‖)•uQ) := by
   have h1 : (s2_*‖B‖)•uB+(t2*‖Q‖)•uQ=D := by
     dsimp only [uB,uQ]
     rw [mul_smul,mul_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hB0),
       smul_inv_smul₀ (norm_ne_zero_iff.mpr hQ0),hDeq]
   rw [h1]
 have hadd1 := angle_add_of_pos_comb huA huQ hliAQ
   (mul_pos hs1_ (norm_pos_iff.mpr hA0)) (mul_pos ht1 (norm_pos_iff.mpr hQ0))
 rw [← hC_pos] at hadd1
 have hadd2 := angle_add_of_pos_comb huB huQ hliBQ
   (mul_pos hs2_ (norm_pos_iff.mpr hB0)) (mul_pos ht2_ (norm_pos_iff.mpr hQ0))
 rw [← hD_pos] at hadd2
 have hliCQD : LinearIndependent ℝ ![uC,uQ,uD] := by
   let σ : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
   have hcomp := hli2u.comp σ σ.injective
   have heq : ![uC,uD,uQ] ∘ σ=![uC,uQ,uD] := by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]
   rwa [heq] at hcomp
 have htri := spherical_angle_tri_lt huC huQ huD hliCQD
 obtain ⟨ha1,hb1,hc1,hdet1⟩ := gram_det_pos_of_linearIndependent huA huB huQ hli1u
 have hsum1 := (angle_bounds_of_gram ha1 hb1 hc1 hdet1).2.2.2.2.2.2.1
 rw [real_inner_comm uD uQ] at htri
 rw [real_inner_comm uA uB,real_inner_comm uB uD]
 linarith
private lemma quad_cone_angle_sum_lt_two_pi {O q0_ q1_ q2_ q3_ : E3} {a b : ℝ}
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hq2_ : q2_ - q0_=a•(q1_ - q0_)+b•(q3_ - q0_))
   (hli : LinearIndependent ℝ ![q0_ - O,q1_ - q0_,q3_ - q0_]) :
   let u0_ := ‖q0_ - O‖⁻¹•(q0_ - O)
   let u1_ := ‖q1_ - O‖⁻¹•(q1_ - O)
   let u2_ := ‖q2_ - O‖⁻¹•(q2_ - O)
   let u3 := ‖q3_ - O‖⁻¹•(q3_ - O)
   Real.arccos (inner ℝ u0_ u1_)+Real.arccos (inner ℝ u1_ u2_) +
     Real.arccos (inner ℝ u2_ u3)+Real.arccos (inner ℝ u3 u0_) < 2*Real.pi := by
 intro u0_ u1_ u2_ u3
 set e0 : E3 := q0_ - O
 set e1 : E3 := q1_ - q0_
 set e2 : E3 := q3_ - q0_
 have hli_coeff : ∀ (r0_ r1_ r2_ : ℝ),r0_•e0+r1_•e1+r2_•e2=0 -> r0_=0 /\ r1_=0 /\ r2_=0 := by
   intro r0_ r1_ r2_ h
   have hsum : ∑ k : Fin 3,(![r0_,r1_,r2_] k)•(![e0,e1,e2] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r0_,r1_,r2_] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r0_,r1_,r2_] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r0_,r1_,r2_] hsum 2⟩
 have hli_mat : ∀ (M : Fin 3 -> Fin 3 -> ℝ),
     (∀ c0_ c1_ c2_ : ℝ,
       (c0_*M 0 0+c1_*M 1 0+c2_*M 2 0=0 ∧
        c0_*M 0 1+c1_*M 1 1+c2_*M 2 1=0 ∧
        c0_*M 0 2+c1_*M 1 2+c2_*M 2 2=0) -> c0_=0 /\ c1_=0 /\ c2_=0) →
     LinearIndependent ℝ ![M 0 0•e0+M 0 1•e1+M 0 2•e2,
       M 1 0•e0+M 1 1•e1+M 1 2•e2,
       M 2 0•e0+M 2 1•e1+M 2 2•e2] := by
   intro M hdet
   rw [Fintype.linearIndependent_iff]
   intro g hg
   rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hrew : (g 0*M 0 0+g 1*M 1 0+g 2*M 2 0)•e0 +
       (g 0*M 0 1+g 1*M 1 1+g 2*M 2 1)•e1 +
       (g 0*M 0 2+g 1*M 1 2+g 2*M 2 2)•e2=0 := by
     rw [← hg];simp only [add_smul,smul_add,mul_smul];abel
   have ⟨h0,h1,h2⟩ := hdet (g 0) (g 1) (g 2) (hli_coeff _ _ _ hrew)
   intro k;fin_cases k <;> assumption
 have hne_comb : ∀ {r0_ r1_ r2_ : ℝ},(r0_ ≠ 0 \/ r1_ ≠ 0 \/ r2_ ≠ 0) →
     r0_•e0+r1_•e1+r2_•e2 ≠ 0 := by
   intro r0_ r1_ r2_ hor h0
   have ⟨h0,h1,h2⟩ := hli_coeff r0_ r1_ r2_ h0
   rcases hor with h | h | h <;> exact h (by assumption)
 have hq0_eq : q0_ - O=(1 : ℝ)•e0+(0 : ℝ)•e1+(0 : ℝ)•e2 := by simp [e0]
 have hq1_eq : q1_ - O=(1 : ℝ)•e0+(1 : ℝ)•e1+(0 : ℝ)•e2 := by simp [e0,e1]
 have hq3_eq : q3_ - O=(1 : ℝ)•e0+(0 : ℝ)•e1+(1 : ℝ)•e2 := by simp [e0,e2]
 have hq2_eq : q2_ - O=(1 : ℝ)•e0+a•e1+b•e2 := by
   have : q2_ - O=(q0_ - O)+(q2_ - q0_) := by abel
   rw [this,hq2_];simp [e0,e1,e2];abel
 have hq0_ne : q0_ - O ≠ 0 := by rw [hq0_eq];exact hne_comb (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
 have hq1_ne : q1_ - O ≠ 0 := by rw [hq1_eq];exact hne_comb (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
 have hq2_ne : q2_ - O ≠ 0 := by rw [hq2_eq];exact hne_comb (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
 have hq3_ne : q3_ - O ≠ 0 := by rw [hq3_eq];exact hne_comb (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
 rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
 · -- Subcase b < 1: Q=e0+(a/(1-b)) e1
   set k : ℝ := a / (1 - b)
   have h1b : 0 < 1 - b := by linarith
   have hk_gt : 1 < k := by rw [one_lt_div h1b];linarith
   set Q : E3 := (1 : ℝ)•e0+k•e1+(0 : ℝ)•e2
   have hQ_ne : Q ≠ 0 := hne_comb (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
   have hli1 : LinearIndependent ℝ ![q0_ - O,q3_ - O,Q] := by
     rw [hq0_eq,hq3_eq]
     exact hli_mat ![![1,0,0],![1,0,1],![1,k,0]] fun c0_ c1_ c2_ ⟨h0,h1,h2⟩ => by
       simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
       have hc2 : c2_=0 := by nlinarith
       have hc1 : c1_=0 := by linarith
       exact ⟨by linarith,hc1,hc2⟩
   have hli2 : LinearIndependent ℝ ![q1_ - O,q2_ - O,Q] := by
     rw [hq1_eq,hq2_eq]
     exact hli_mat ![![1,1,0],![1,a,b],![1,k,0]] fun c0_ c1_ c2_ ⟨h0,h1,h2⟩ => by
       simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
       have hc1 : c1_=0 := by nlinarith
       have hc2 : c2_=0 := by nlinarith
       exact ⟨by linarith,hc1,hc2⟩
   have hC_comb : ∃ s t : ℝ,0 < s /\ 0 < t /\ q1_ - O=s•(q0_ - O)+t•Q := by
     refine ⟨1 - k⁻¹,k⁻¹,by rw [sub_pos,inv_lt_one_iff₀];exact Or.inr hk_gt,
       inv_pos.mpr (by linarith),?_⟩
     rw [hq1_eq,hq0_eq]
     dsimp only [Q]
     simp only [zero_smul,add_zero,one_smul,smul_add,smul_smul]
     rw [inv_mul_cancel₀ (by linarith : k ≠ 0),one_smul,← add_assoc,← add_smul]
     simp
   have hD_comb : ∃ s t : ℝ,0 < s /\ 0 < t /\ q2_ - O=s•(q3_ - O)+t•Q := by
     refine ⟨b,1 - b,hb,h1b,?_⟩
     rw [hq2_eq,hq3_eq]
     dsimp only [Q]
     simp only [zero_smul,add_zero,one_smul,smul_add,smul_smul]
     have hmul : (1 - b)*k=a := mul_div_cancel₀ a h1b.ne'
     rw [hmul]
     have : b•e0+b•e2+((1 - b)•e0+a•e1)=(b+(1 - b))•e0+a•e1+b•e2 := by
       rw [add_smul];abel
     rw [this];simp
   exact quad_cone_core hq0_ne hq3_ne hq1_ne hq2_ne hQ_ne hli1 hli2 hC_comb hD_comb
 · -- Subcase b=1: parallel sides,Q=e1
   set Q : E3 := (0 : ℝ)•e0+(1 : ℝ)•e1+(0 : ℝ)•e2
   have hQ_ne : Q ≠ 0 := hne_comb (Or.inr (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)))
   have hli1 : LinearIndependent ℝ ![q0_ - O,q3_ - O,Q] := by
     rw [hq0_eq,hq3_eq]
     exact hli_mat ![![1,0,0],![1,0,1],![0,1,0]] fun c0_ c1_ c2_ ⟨h0,h1,h2⟩ => by
       simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
       exact ⟨by linarith,by linarith,by linarith⟩
   have hli2 : LinearIndependent ℝ ![q1_ - O,q2_ - O,Q] := by
     rw [hq1_eq,hq2_eq]
     exact hli_mat ![![1,1,0],![1,a,1],![0,1,0]] fun c0_ c1_ c2_ ⟨h0,h1,h2⟩ => by
       simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
       have hc1 : c1_=0 := by linarith
       have hc0 : c0_=0 := by linarith
       exact ⟨hc0,hc1,by rw [hc0,hc1] at h1;linarith⟩
   have hC_comb : ∃ s t : ℝ,0 < s /\ 0 < t /\ q1_ - O=s•(q0_ - O)+t•Q := by
     refine ⟨1,1,one_pos,one_pos,?_⟩
     rw [hq1_eq,hq0_eq];dsimp only [Q];simp
   have hD_comb : ∃ s t : ℝ,0 < s /\ 0 < t /\ q2_ - O=s•(q3_ - O)+t•Q := by
     refine ⟨1,a,one_pos,ha,?_⟩
     rw [hq2_eq,hq3_eq];dsimp only [Q];simp;abel
   exact quad_cone_core hq0_ne hq3_ne hq1_ne hq2_ne hQ_ne hli1 hli2 hC_comb hD_comb
 · -- Subcase b > 1: Q=e0 - (a/(b-1)) e1;q0 in (q1,Q) and q3 in (q2,Q)
   set k : ℝ := a / (b - 1)
   have hb1 : 0 < b - 1 := by linarith
   have hk_pos : 0 < k := div_pos ha hb1
   set Q : E3 := (1 : ℝ)•e0+(-k)•e1+(0 : ℝ)•e2
   have hQ_ne : Q ≠ 0 := hne_comb (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
   have hli1 : LinearIndependent ℝ ![q1_ - O,q2_ - O,Q] := by
     rw [hq1_eq,hq2_eq]
     exact hli_mat ![![1,1,0],![1,a,b],![1,-k,0]] fun c0_ c1_ c2_ ⟨h0,h1,h2⟩ => by
       simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
       have hc1 : c1_=0 := by nlinarith
       have hc2 : c2_=0 := by nlinarith
       exact ⟨by linarith,hc1,hc2⟩
   have hli2 : LinearIndependent ℝ ![q0_ - O,q3_ - O,Q] := by
     rw [hq0_eq,hq3_eq]
     exact hli_mat ![![1,0,0],![1,0,1],![1,-k,0]] fun c0_ c1_ c2_ ⟨h0,h1,h2⟩ => by
       simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
       have hc2 : c2_=0 := by nlinarith
       have hc1 : c1_=0 := by linarith
       exact ⟨by linarith,hc1,hc2⟩
   have hC_comb : ∃ s t : ℝ,0 < s /\ 0 < t /\ q0_ - O=s•(q1_ - O)+t•Q := by
     have hd : 0 < a+b - 1 := by linarith
     refine ⟨a / (a+b - 1),(b - 1) / (a+b - 1),div_pos ha hd,div_pos hb1 hd,?_⟩
     rw [hq0_eq,hq1_eq]
     dsimp only [Q]
     simp only [zero_smul,add_zero,one_smul,smul_add,smul_smul]
     have h1 : (b - 1) / (a+b - 1)*(-k)=-(a / (a+b - 1)) := by
       dsimp only [k];field_simp [hb1.ne',hd.ne']
     rw [h1,neg_smul]
     have h2 : (a / (a+b - 1))•e0+(a / (a+b - 1))•e1 +
         (((b - 1) / (a+b - 1))•e0+-((a / (a+b - 1))•e1)) =
         (a / (a+b - 1)+(b - 1) / (a+b - 1))•e0 := by
       rw [add_smul];abel
     rw [h2,← add_div,show a+(b - 1)=a+b - 1 by ring,div_self hd.ne',one_smul]
   have hD_comb : ∃ s t : ℝ,0 < s /\ 0 < t /\ q3_ - O=s•(q2_ - O)+t•Q := by
     refine ⟨1 / b,(b - 1) / b,div_pos one_pos hb,div_pos hb1 hb,?_⟩
     rw [hq3_eq,hq2_eq]
     dsimp only [Q]
     simp only [zero_smul,add_zero,one_smul,smul_add,smul_smul]
     have h1 : (b - 1) / b*(-k)=-(1 / b*a) := by
       dsimp only [k];field_simp [hb1.ne',hb.ne']
     have h2 : 1 / b*b=1 := by field_simp [hb.ne']
     rw [h1,h2,one_smul,neg_smul]
     have h3 : (1 / b)•e0+(1 / b*a)•e1+e2+(((b - 1) / b)•e0+-((1 / b*a)•e1)) =
         (1 / b+(b - 1) / b)•e0+e2 := by
       rw [add_smul];abel
     rw [h3,← add_div,show 1+(b - 1)=b by ring,div_self hb.ne',one_smul]
   have hres := quad_cone_core hq1_ne hq2_ne hq0_ne hq3_ne hQ_ne hli1 hli2 hC_comb hD_comb
   dsimp only at hres
   change Real.arccos (inner ℝ u1_ u0_)+Real.arccos (inner ℝ u0_ u3) +
     Real.arccos (inner ℝ u3 u2_)+Real.arccos (inner ℝ u2_ u1_) < 2*Real.pi at hres
   rw [real_inner_comm u0_ u1_,real_inner_comm u3 u0_,real_inner_comm u2_ u3,
     real_inner_comm u1_ u2_] at hres
   linarith
private lemma cos_ne_one_of_pos_of_lt_two_pi {δ : ℝ} (h0 : 0 < δ) (h2π : δ < 2*Real.pi) :
   Real.cos δ ≠ 1 := by
 intro heq
 by_cases hle : δ <= Real.pi
 · have hlt := Real.strictAntiOn_cos ⟨le_refl 0,Real.pi_pos.le⟩ ⟨h0.le,hle⟩ h0
   rw [Real.cos_zero,heq] at hlt;linarith
 · push Not at hle
   have hpos : 0 < 2*Real.pi - δ := by linarith
   have hltπ : 2*Real.pi - δ < Real.pi := by linarith
   have hlt := Real.strictAntiOn_cos ⟨le_refl 0,Real.pi_pos.le⟩ ⟨hpos.le,hltπ.le⟩ hpos
   rw [Real.cos_zero,Real.cos_two_pi_sub,heq] at hlt;linarith
private lemma cos_lt_cos_of_unfolded {γ θ : ℝ}
   (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (hθ0 : 0 < θ) (hθ2π : θ < 2*Real.pi)
   (h1 : γ < θ) (h2 : γ < 2*Real.pi - θ) :
   Real.cos θ < Real.cos γ := by
 by_cases hle : θ <= Real.pi
 · exact Real.strictAntiOn_cos ⟨hγ0.le,hγπ.le⟩ ⟨hθ0.le,hle⟩ h1
 · push Not at hle
   have h := Real.strictAntiOn_cos ⟨hγ0.le,hγπ.le⟩ ⟨by linarith,by linarith⟩ h2
   rwa [Real.cos_two_pi_sub] at h
/- ## Monotonic planar ray chains: disjoint open sectors and unfolded inner products -/
private noncomputable def rotFrom (w0 : E2) (θ : ℝ) : E2 :=
 Real.cos θ•w0+Real.sin θ•rot90 w0
private lemma rotFrom_inner {w0 : E2} (hw0_ : ‖w0‖=1) (θ1 θ2 : ℝ) :
   inner ℝ (rotFrom w0 θ1) (rotFrom w0 θ2)=Real.cos (θ1 - θ2) := by
 have hw1 : inner ℝ w0 w0=1 := by rw [real_inner_self_eq_norm_sq,hw0_,one_pow]
 have hr1 : inner ℝ (rot90 w0) (rot90 w0)=1 := by rw [inner_rot90_rot90,hw1]
 have horth : inner ℝ (rot90 w0) w0=0 := by rw [real_inner_comm];exact inner_rot90_self w0
 dsimp only [rotFrom]
 rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_left,inner_smul_right,
   inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
   inner_smul_left,inner_smul_right]
 simp only [conj_trivial,hw1,hr1,inner_rot90_self,horth,Real.cos_sub]
 ring
private lemma rotFrom_det {w0 : E2} (hw0_ : ‖w0‖=1) (θ1 θ2 : ℝ) :
   det2 (rotFrom w0 θ1) (rotFrom w0 θ2)=Real.sin (θ2 - θ1) := by
 have hw1 : inner ℝ w0 w0=1 := by rw [real_inner_self_eq_norm_sq,hw0_,one_pow]
 dsimp only [rotFrom]
 rw [det2_add_left,det2_add_right,det2_add_right,det2_smul_left,det2_smul_right,
   det2_smul_left,det2_smul_right,det2_smul_left,det2_smul_right,
   det2_smul_left,det2_smul_right,det2_self,det2_self,det2_rot90_right,det2_rot90_left,
   hw1,Real.sin_sub]
 ring
private lemma rotFrom_norm {w0 : E2} (hw0_ : ‖w0‖=1) (θ : ℝ) : ‖rotFrom w0 θ‖=1 := by
 have hsq : ‖rotFrom w0 θ‖^2=1 := by
   rw [← real_inner_self_eq_norm_sq,rotFrom_inner hw0_,sub_self,Real.cos_zero]
 nlinarith [norm_nonneg (rotFrom w0 θ)]
private lemma rotFrom_step {w0 b : E2} {θ ψ : ℝ}
   (hw0_ : ‖w0‖=1) (hb : ‖b‖=1) (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi)
   (hin : inner ℝ (rotFrom w0 θ) b=Real.cos ψ) (hdt : 0 < det2 (rotFrom w0 θ) b) :
   b=rotFrom w0 (θ+ψ) := by
 have hsq := inner_sq_add_det2_sq (u := rotFrom w0 θ) (x := b) (rotFrom_norm hw0_ θ)
 rw [hb,one_pow,hin] at hsq
 have hs := Real.sin_sq_add_cos_sq ψ
 have hsp : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ
 have hdet_eq : det2 (rotFrom w0 θ) b=Real.sin ψ := by nlinarith
 have h1 := e2_decomp (rotFrom_norm hw0_ θ) b
 have h2 := e2_decomp (rotFrom_norm hw0_ θ) (rotFrom w0 (θ+ψ))
 rw [h1,h2,hin,hdet_eq,rotFrom_inner hw0_,rotFrom_det hw0_]
 have hsub1 : θ - (θ+ψ)=-ψ := by ring
 have hsub2 : θ+ψ - θ=ψ := by ring
 rw [hsub1,Real.cos_neg,hsub2]
private lemma open_cone_angle_pos {w0 p : E2} {θ ψ c1_ c2_ : ℝ}
   (hw0_ : ‖w0‖=1) (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi) (hc1_ : 0 < c1_) (hc2_ : 0 < c2_)
   (hp_eq : p=c1_•rotFrom w0 θ+c2_•rotFrom w0 (θ+ψ)) :
   p ≠ 0 /\ ∃ ω : ℝ,0 < ω /\ ω < ψ /\ ‖p‖⁻¹•p=rotFrom w0 (θ+ω) := by
 have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ
 have hd1p : 0 < det2 (rotFrom w0 θ) p := by
   rw [hp_eq,det2_add_right,det2_smul_right,det2_smul_right,det2_self,mul_zero,zero_add,
     rotFrom_det hw0_,add_sub_cancel_left]
   exact mul_pos hc2_ hsψ
 have hp_ne : p ≠ 0 := by intro h0;rw [h0] at hd1p;simp [det2] at hd1p
 have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
 set q : E2 := ‖p‖⁻¹•p
 have hq_norm : ‖q‖=1 := norm_unit_vec hp_ne
 have hd1 : 0 < det2 (rotFrom w0 θ) q := by
   dsimp only [q];rw [det2_smul_right];exact mul_pos (inv_pos.mpr hp_pos) hd1p
 have hd2 : 0 < det2 q (rotFrom w0 (θ+ψ)) := by
   have h1 : det2 p (rotFrom w0 (θ+ψ))=c1_*Real.sin ψ := by
     rw [hp_eq,det2_add_left,det2_smul_left,det2_smul_left,
       det2_self,mul_zero,add_zero,rotFrom_det hw0_,add_sub_cancel_left]
   dsimp only [q]
   rw [det2_smul_left,h1]
   exact mul_pos (inv_pos.mpr hp_pos) (mul_pos hc1_ hsψ)
 have hsq := inner_sq_add_det2_sq (u := rotFrom w0 θ) (x := q) (rotFrom_norm hw0_ θ)
 rw [hq_norm,one_pow] at hsq
 have hin_lt : |inner ℝ (rotFrom w0 θ) q| < 1 := by
   have hlt : (inner ℝ (rotFrom w0 θ) q)^2 < 1 := by nlinarith only [hsq,hd1]
   rw [abs_lt];constructor <;> nlinarith only [hlt]
 have hin' := abs_lt.mp hin_lt
 set ω : ℝ := Real.arccos (inner ℝ (rotFrom w0 θ) q)
 have hω0 : 0 < ω := Real.arccos_pos.mpr hin'.2
 have hωπ : ω < Real.pi := Real.arccos_lt_pi.mpr hin'.1
 have hcosω : inner ℝ (rotFrom w0 θ) q=Real.cos ω := (Real.cos_arccos hin'.1.le hin'.2.le).symm
 have hq_eq : q=rotFrom w0 (θ+ω) := rotFrom_step hw0_ hq_norm hω0 hωπ hcosω hd1
 have hsin_pos : 0 < Real.sin (ψ - ω) := by
   rw [hq_eq,rotFrom_det hw0_] at hd2
   have : θ+ψ - (θ+ω)=ψ - ω := by ring
   rwa [this] at hd2
 have hω_lt : ω < ψ := by
   by_contra hge;push Not at hge
   have hsn : Real.sin (ψ - ω) <= 0 := by
     have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 <= -(ψ - ω)) (by linarith)
     rw [Real.sin_neg] at h3;linarith
   linarith
 exact ⟨hp_ne,ω,hω0,hω_lt,hq_eq⟩
private lemma disjoint_rot_sectors {w0 : E2} {θ1 ψ1 θ2 ψ2 : ℝ}
   (hw0_ : ‖w0‖=1) (hψ10 : 0 < ψ1) (hψ1π : ψ1 < Real.pi)
   (hψ20 : 0 < ψ2) (hψ2π : ψ2 < Real.pi)
   (hle : θ1+ψ1 <= θ2) (hlt2π : θ2+ψ2 - θ1 <= 2*Real.pi) :
   ∀ s1_ r1_ s2_ r2_ : ℝ,0 < s1_ -> 0 < r1_ -> 0 < s2_ -> 0 < r2_ →
     s1_•rotFrom w0 θ1+r1_•rotFrom w0 (θ1+ψ1) ≠
     s2_•rotFrom w0 θ2+r2_•rotFrom w0 (θ2+ψ2) := by
 intro s1_ r1_ s2_ r2_ hs1_ hr1_ hs2_ hr2_ heq
 set p := s1_•rotFrom w0 θ1+r1_•rotFrom w0 (θ1+ψ1)
 obtain ⟨hp_ne,ω1,hω10,hω1ψ,hq1⟩ := open_cone_angle_pos hw0_ hψ10 hψ1π hs1_ hr1_ rfl
 obtain ⟨_,ω2,hω20,hω2ψ,hq2⟩ := open_cone_angle_pos hw0_ hψ20 hψ2π hs2_ hr2_ heq
 have hq_norm : ‖‖p‖⁻¹•p‖=1 := norm_unit_vec hp_ne
 have hcos1 : Real.cos ((θ2+ω2) - (θ1+ω1))=1 := by
   have h1 : inner ℝ (rotFrom w0 (θ2+ω2)) (rotFrom w0 (θ1+ω1))=1 := by
     rw [← hq2,← hq1,real_inner_self_eq_norm_sq,hq_norm,one_pow]
   rwa [rotFrom_inner hw0_] at h1
 exact cos_ne_one_of_pos_of_lt_two_pi (by linarith) (by linarith) hcos1
private lemma disjoint_open_cones_3d {U V W : E3} {u v w1 w2_ : E2}
   (hU : ‖U‖=1) (hV : ‖V‖=1) (hW : ‖W‖=1)
   (hli : LinearIndependent ℝ ![U,V,W])
   (hu : ‖u‖=1) (hv : ‖v‖=1) (hw1_ : ‖w1‖=1) (hw2 : ‖w2_‖=1)
   (huv : inner ℝ u v=inner ℝ U V)
   (huw1 : inner ℝ u w1=inner ℝ U W)
   (hvw2 : inner ℝ v w2_=inner ℝ V W)
   (hduv : det2 u v ≠ 0)
   (hopp1 : det2 u v*det2 u w1 < 0)
   (hopp2 : 0 < det2 u v*det2 v w2_) :
   ∀ s r s' r' : ℝ,0 < s -> 0 < r -> 0 < s' -> 0 < r' →
     s•u+r•w1 ≠ s'•v+r'•w2_ := by
 obtain ⟨ha,hb,hc,hdet⟩ := gram_det_pos_of_linearIndependent hU hV hW hli
 obtain ⟨hα0,hαπ,hβ0,hβπ,hγ0,hγπ,hsum,_⟩ := angle_bounds_of_gram ha hb hc hdet
 set α := Real.arccos (inner ℝ U V)
 set β := Real.arccos (inner ℝ U W)
 set γ := Real.arccos (inner ℝ V W)
 have hca : inner ℝ u v=Real.cos α := by rw [huv,Real.cos_arccos (abs_lt.mp ha).1.le (abs_lt.mp ha).2.le]
 have hcb : inner ℝ u w1=Real.cos β := by rw [huw1,Real.cos_arccos (abs_lt.mp hb).1.le (abs_lt.mp hb).2.le]
 have hcc : inner ℝ v w2_=Real.cos γ := by rw [hvw2,Real.cos_arccos (abs_lt.mp hc).1.le (abs_lt.mp hc).2.le]
 have hpos_case : ∀ {u' v' w1' w2' : E2},
     ‖u'‖=1 -> ‖v'‖=1 -> ‖w1'‖=1 -> ‖w2'‖=1 →
     inner ℝ u' v'=Real.cos α -> inner ℝ u' w1'=Real.cos β -> inner ℝ v' w2'=Real.cos γ →
     0 < det2 u' v' -> det2 u' w1' < 0 -> 0 < det2 v' w2' →
     ∀ s r s' r' : ℝ,0 < s -> 0 < r -> 0 < s' -> 0 < r' →
       s•u'+r•w1' ≠ s'•v'+r'•w2' := by
   intro u' v' w1' w2' hu' hv' hw1'_ hw2' huv' huw1' hvw2' hd1 hd2 hd3 s r s' r' hs hr hs' hr' heq
   have hw0 : w1'=rotFrom w1' 0 := by simp [rotFrom]
   have hu_eq : u'=rotFrom w1' β := by
     have h1 : inner ℝ (rotFrom w1' 0) u'=Real.cos β := by rw [← hw0,real_inner_comm,huw1']
     have h2 : 0 < det2 (rotFrom w1' 0) u' := by rw [← hw0,det2_symm];linarith
     simpa [zero_add] using rotFrom_step hw1'_ hu' hβ0 hβπ h1 h2
   have hv_eq : v'=rotFrom w1' (β+α) := by
     rw [hu_eq] at huv' hd1;exact rotFrom_step hw1'_ hv' hα0 hαπ huv' hd1
   have hw2_eq : w2'=rotFrom w1' (β+α+γ) := by
     rw [hv_eq] at hvw2' hd3;exact rotFrom_step hw1'_ hw2' hγ0 hγπ hvw2' hd3
   have heq' : r•rotFrom w1' 0+s•rotFrom w1' (0+β) =
       s'•rotFrom w1' (β+α)+r'•rotFrom w1' (β+α+γ) := by
     rw [← hw0,zero_add,← hu_eq,← hv_eq,← hw2_eq,add_comm,heq]
   exact disjoint_rot_sectors hw1'_ hβ0 hβπ hγ0 hγπ (by linarith) (by linarith) r s s' r' hr hs hs' hr' heq'
 rcases lt_or_gt_of_ne hduv with hneg | hpos
 · intro s r s' r' hs hr hs' hr' heq
   have hreq : s•refl2 u+r•refl2 w1=s'•refl2 v+r'•refl2 w2_ := by
     simpa only [refl2_add,refl2_smul] using congrArg refl2 heq
   exact hpos_case (by rwa [refl2_norm]) (by rwa [refl2_norm]) (by rwa [refl2_norm]) (by rwa [refl2_norm])
     (by rwa [refl2_inner]) (by rwa [refl2_inner]) (by rwa [refl2_inner])
     (by rw [refl2_det2];linarith) (by rw [refl2_det2];nlinarith) (by rw [refl2_det2];nlinarith)
     s r s' r' hs hr hs' hr' hreq
 · exact hpos_case hu hv hw1_ hw2 hca hcb hcc hpos (by nlinarith) (by nlinarith)
/- ## Isometric facet embeddings and outward normals -/
private noncomputable def frameMap (p q s : E3) (p2 q2 n2 : E2) : E3 -> E2 :=
 let u1 : E3 := ‖q - p‖⁻¹•(q - p)
 let w : E3 := (s - p) - inner ℝ (s - p) u1•u1
 let u2 : E3 := ‖w‖⁻¹•w
 let e1 : E2 := ‖q2 - p2‖⁻¹•(q2 - p2)
 fun x => p2+inner ℝ (x - p) u1•e1+inner ℝ (x - p) u2•n2
private lemma frameMap_props {p q s : E3} {p2 q2 n2 : E2}
   (hpq : q ≠ p)
   (hnoncol : (s - p) - inner ℝ (s - p) (‖q - p‖⁻¹•(q - p))•(‖q - p‖⁻¹•(q - p)) ≠ 0)
   (hdist : ‖q2 - p2‖=‖q - p‖)
   (hn2_norm : ‖n2‖=1)
   (hn2_orth : inner ℝ (‖q2 - p2‖⁻¹•(q2 - p2)) n2=0) :
   let φ := frameMap p q s p2 q2 n2
   φ p=p2 ∧
   φ q=q2 ∧
   0 < inner ℝ (φ s - p2) n2 ∧
   (∀ x y : E3,x ∈ affineSpan ℝ ({p,q,s} : Set E3) →
     y ∈ affineSpan ℝ ({p,q,s} : Set E3) -> dist (φ x) (φ y)=dist x y) ∧
   (∀ a b c : ℝ,a+b+c=1 →
     φ (a•p+b•q+c•s)=a•φ p+b•φ q+c•φ s) := by
 intro φ
 set u1 : E3 := ‖q - p‖⁻¹•(q - p)
 set w : E3 := (s - p) - inner ℝ (s - p) u1•u1
 set u2 : E3 := ‖w‖⁻¹•w
 set e1 : E2 := ‖q2 - p2‖⁻¹•(q2 - p2)
 have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (snz hpq)
 have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hnoncol
 have hu1_norm : ‖u1‖=1 := norm_unit_vec (snz hpq)
 have hu2_norm : ‖u2‖=1 := norm_unit_vec hnoncol
 have he1_norm : ‖e1‖=1 := norm_unit_vec (norm_pos_iff.mp (hdist ▸ hqp_pos))
 have hu11 : inner ℝ u1 u1=1 := by rw [real_inner_self_eq_norm_sq,hu1_norm,one_pow]
 have hu22 : inner ℝ u2 u2=1 := by rw [real_inner_self_eq_norm_sq,hu2_norm,one_pow]
 have he11 : inner ℝ e1 e1=1 := by rw [real_inner_self_eq_norm_sq,he1_norm,one_pow]
 have hn22 : inner ℝ n2 n2=1 := by rw [real_inner_self_eq_norm_sq,hn2_norm,one_pow]
 have hwu1 : inner ℝ w u1=0 := by
   dsimp only [w];rw [inner_sub_left,inner_smul_left];simp only [conj_trivial,hu11,mul_one,sub_self]
 have hu12 : inner ℝ u2 u1=0 := by
   dsimp only [u2];rw [inner_smul_left];simp only [conj_trivial,hwu1,mul_zero]
 have hu12' : inner ℝ u1 u2=0 := by rw [real_inner_comm];exact hu12
 have hn2_orth' : inner ℝ n2 e1=0 := by rw [real_inner_comm];exact hn2_orth
 have hφ_def : ∀ z : E3,φ z=p2+inner ℝ (z - p) u1•e1+inner ℝ (z - p) u2•n2 := fun _ => rfl
 have hφp : φ p=p2 := by rw [hφ_def];simp
 have hφq : φ q=q2 := by
   have h1 : inner ℝ (q - p) u1=‖q - p‖ := by
     dsimp only [u1];rw [inner_smul_right,real_inner_self_eq_norm_sq];field_simp [hqp_pos.ne']
   have h2 : inner ℝ (q - p) u2=0 := by
     have : q - p=‖q - p‖•u1 := by dsimp only [u1];rw [smul_inv_smul₀ hqp_pos.ne']
     rw [this,inner_smul_left,hu12'];simp
   rw [hφ_def,h1,h2,zero_smul,add_zero,← hdist]
   dsimp only [e1];rw [smul_inv_smul₀ (hdist ▸ hqp_pos.ne'),add_sub_cancel]
 have hφs_n2 : 0 < inner ℝ (φ s - p2) n2 := by
   have he1_orth : inner ℝ e1 n2=0 := hn2_orth
   have hsub : φ s - p2=inner ℝ (s - p) u1•e1+inner ℝ (s - p) u2•n2 := by rw [hφ_def];abel
   rw [hsub]
   simp only [inner_add_left,inner_smul_left,conj_trivial,he1_orth,hn22,mul_zero,mul_one,zero_add]
   have hsu2 : inner ℝ (s - p) u2=‖w‖ := by
     have hsp : s - p=w+inner ℝ (s - p) u1•u1 := by dsimp only [w];abel
     rw [hsp,inner_add_left,inner_smul_left]
     simp only [conj_trivial,hu12',mul_zero,add_zero]
     dsimp only [u2];rw [inner_smul_right,real_inner_self_eq_norm_sq];field_simp [hw_pos.ne']
   rw [hsu2];exact hw_pos
 have hisom : ∀ x y : E3,x ∈ affineSpan ℝ ({p,q,s} : Set E3) →
     y ∈ affineSpan ℝ ({p,q,s} : Set E3) -> dist (φ x) (φ y)=dist x y := by
   intro x y hx hy
   have hxy_dir : x - y ∈ Submodule.span ℝ ({u1,u2} : Set E3) := by
     have hmem : x -ᵥ y ∈ (affineSpan ℝ ({p,q,s} : Set E3)).direction :=
       AffineSubspace.vsub_mem_direction hx hy
     rw [direction_affineSpan,vsub_eq_sub] at hmem
     have hle : vectorSpan ℝ ({p,q,s} : Set E3) <= Submodule.span ℝ ({u1,u2} : Set E3) := by
       rw [vectorSpan_def,Submodule.span_le]
       rintro _ ⟨a,ha,b,hb,rfl⟩
       change a -ᵥ b ∈ Submodule.span ℝ ({u1,u2} : Set E3)
       rw [vsub_eq_sub]
       have hu1_mem : u1 ∈ Submodule.span ℝ ({u1,u2} : Set E3) := Submodule.subset_span (Set.mem_insert _ _)
       have hu2_mem : u2 ∈ Submodule.span ℝ ({u1,u2} : Set E3) :=
         Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
       have hpt : ∀ z ∈ ({p,q,s} : Set E3),z - p ∈ Submodule.span ℝ ({u1,u2} : Set E3) := by
         intro z hz
         rcases hz with hzp | hzq | hzs
         · rw [hzp,sub_self];exact Submodule.zero_mem _
         · rw [hzq];have : q - p=‖q - p‖•u1 := by dsimp only [u1];rw [smul_inv_smul₀ hqp_pos.ne']
           rw [this];exact Submodule.smul_mem _ _ hu1_mem
         · rw [hzs];have : s - p=‖w‖•u2+inner ℝ (s - p) u1•u1 := by
             dsimp only [u2];rw [smul_inv_smul₀ hw_pos.ne'];dsimp only [w];abel
           rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu2_mem) (Submodule.smul_mem _ _ hu1_mem)
       have : a - b=(a - p) - (b - p) := by abel
       rw [this];exact Submodule.sub_mem _ (hpt a ha) (hpt b hb)
     exact hle hmem
   have hdecomp : x - y=inner ℝ (x - y) u1•u1+inner ℝ (x - y) u2•u2 := by
     rw [Submodule.mem_span_pair] at hxy_dir
     rcases hxy_dir with ⟨c1,c2,hce⟩
     have hproj : ∀ (a b : E3) (k1 k2 : ℝ),inner ℝ a a=1 -> inner ℝ b a=0 →
         inner ℝ (k1•a+k2•b) a=k1 := by
       intro a b k1 k2 haa hba
       rw [inner_add_left,inner_smul_left,inner_smul_left];simp only [conj_trivial,haa,hba];ring
     have hc1 : inner ℝ (c1•u1+c2•u2) u1=c1 := hproj u1 u2 c1 c2 hu11 hu12
     have hc2 : inner ℝ (c1•u1+c2•u2) u2=c2 := by rw [add_comm];exact hproj u2 u1 c2 c1 hu22 hu12'
     rw [← hce,hc1,hc2]
   have hφdiff : φ x - φ y=inner ℝ (x - y) u1•e1+inner ℝ (x - y) u2•n2 := by
     rw [hφ_def x,hφ_def y]
     have h1 : inner ℝ (x - p) u1 - inner ℝ (y - p) u1=inner ℝ (x - y) u1 := by
       rw [← inner_sub_left];congr 1;abel
     have h2 : inner ℝ (x - p) u2 - inner ℝ (y - p) u2=inner ℝ (x - y) u2 := by
       rw [← inner_sub_left];congr 1;abel
     rw [← h1,← h2,sub_smul,sub_smul];abel
   have hsq : dist (φ x) (φ y)^2=dist x y^2 := by
     rw [dist_eq_norm,dist_eq_norm,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hφdiff]
     conv_rhs => rw [hdecomp]
     have hcomb : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
         (a b : F) (c1 c2 : ℝ),inner ℝ a a=1 -> inner ℝ b b=1 -> inner ℝ a b=0 →
         inner ℝ (c1•a+c2•b) (c1•a+c2•b)=c1^2+c2^2 := by
       intro F _ _ a b c1 c2 haa hbb hab
       have hba : inner ℝ b a=0 := by rw [real_inner_comm];exact hab
       rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_left,inner_smul_right,
         inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
         inner_smul_left,inner_smul_right]
       simp only [conj_trivial,haa,hbb,hab,hba];ring
     rw [hcomb e1 n2 _ _ he11 hn22 hn2_orth,hcomb u1 u2 _ _ hu11 hu22 hu12']
   nlinarith [dist_nonneg (x := φ x) (y := φ y),dist_nonneg (x := x) (y := y)]
 have haff : ∀ a b c : ℝ,a+b+c=1 →
     φ (a•p+b•q+c•s)=a•φ p+b•φ q+c•φ s := by
   intro a b c habc
   have hsub : (a•p+b•q+c•s) - p=a•(p - p)+b•(q - p)+c•(s - p) := by
     calc (a•p+b•q+c•s) - p
        =(a•p+b•q+c•s) - (a+b+c)•p := by rw [habc,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub,smul_sub];abel
   rw [hφ_def,hφ_def p,hφ_def q,hφ_def s,hsub,
     inner_add_left,inner_add_left,inner_add_left,inner_add_left]
   simp only [inner_smul_left,conj_trivial,add_smul,mul_smul,smul_add]
   have hp2 : p2=a•p2+b•p2+c•p2 := by rw [← add_smul,← add_smul,habc,one_smul]
   conv_lhs => rw [hp2]
   abel
 exact ⟨hφp,hφq,hφs_n2,hisom,haff⟩
private lemma frameMap_aff_linear {p q s : E3} {p2 q2 n2 : E2}
   (x y : E3) (t : ℝ) :
   frameMap p q s p2 q2 n2 ((1 - t)•x+t•y) =
     (1 - t)•frameMap p q s p2 q2 n2 x+t•frameMap p q s p2 q2 n2 y := by
 unfold frameMap
 have hsub : ((1 - t)•x+t•y) - p=(1 - t)•(x - p)+t•(y - p) := by module
 rw [hsub]
 simp only [inner_add_left,inner_smul_left,conj_trivial]
 module
private lemma frameMap_eq_on_edge {p q s1_ s2_ : E3} {p2 q2 n1_ n2_ : E2}
   (hpq : q ≠ p) {x : E3} (hx : ∃ t : ℝ,x=(1 - t)•p+t•q) :
   frameMap p q s1_ p2 q2 n1_ x=frameMap p q s2_ p2 q2 n2_ x := by
 rcases hx with ⟨t,rfl⟩
 set u1 : E3 := ‖q - p‖⁻¹•(q - p)
 have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (snz hpq)
 have hu11 : inner ℝ u1 u1=1 := by
   rw [real_inner_self_eq_norm_sq,norm_unit_vec (snz hpq),one_pow]
 have hdiff : ((1 - t)•p+t•q) - p=(t*‖q - p‖)•u1 := by
   have : ((1 - t)•p+t•q) - p=t•(q - p) := by rw [sub_smul,one_smul,smul_sub];abel
   rw [this];dsimp only [u1];rw [mul_smul,smul_inv_smul₀ hqp_pos.ne']
 have horth : ∀ s : E3,
     inner ℝ (((1 - t)•p+t•q) - p)
       (‖(s - p) - inner ℝ (s - p) u1•u1‖⁻¹•((s - p) - inner ℝ (s - p) u1•u1))=0 := by
   intro s
   have hinner0 : inner ℝ u1 ((s - p) - inner ℝ (s - p) u1•u1)=0 := by
     rw [inner_sub_right,inner_smul_right,real_inner_comm (s - p) u1,hu11];ring
   rw [hdiff,inner_smul_left,inner_smul_right,hinner0];simp
 change p2+inner ℝ (((1 - t)•p+t•q) - p) u1•(‖q2 - p2‖⁻¹•(q2 - p2)) +
     inner ℝ (((1 - t)•p+t•q) - p)
       (‖(s1_ - p) - inner ℝ (s1_ - p) u1•u1‖⁻¹•((s1_ - p) - inner ℝ (s1_ - p) u1•u1))•n1_ =
   p2+inner ℝ (((1 - t)•p+t•q) - p) u1•(‖q2 - p2‖⁻¹•(q2 - p2)) +
     inner ℝ (((1 - t)•p+t•q) - p)
       (‖(s2_ - p) - inner ℝ (s2_ - p) u1•u1‖⁻¹•((s2_ - p) - inner ℝ (s2_ - p) u1•u1))•n2_
 rw [horth s1_,horth s2_,zero_smul,zero_smul]
private noncomputable def outwardNormal (p2 q2 r2 : E2) : E2 :=
 let e1 : E2 := ‖q2 - p2‖⁻¹•(q2 - p2)
 let n : E2 := rot90 e1
 if inner ℝ (r2 - p2) n < 0 then n else -n
private lemma outwardNormal_props {p2 q2 r2 : E2} (hpq : q2 ≠ p2)
   (hdet : det2 (q2 - p2) (r2 - p2) ≠ 0) :
   let n := outwardNormal p2 q2 r2
   ‖n‖=1 ∧
   inner ℝ (‖q2 - p2‖⁻¹•(q2 - p2)) n=0 ∧
   inner ℝ (r2 - p2) n < 0 := by
 set e1 : E2 := ‖q2 - p2‖⁻¹•(q2 - p2)
 have hqp_pos : 0 < ‖q2 - p2‖ := norm_pos_iff.mpr (snz hpq)
 have he1_norm : ‖e1‖=1 := norm_unit_vec (snz hpq)
 have hrn_ne : inner ℝ (r2 - p2) (rot90 e1) ≠ 0 := by
   rw [real_inner_comm,inner_rot90_left,det2_smul_left]
   exact mul_ne_zero (inv_ne_zero hqp_pos.ne') hdet
 dsimp only [outwardNormal]
 split_ifs with hlt
 · exact ⟨by rw [norm_rot90,he1_norm],inner_rot90_self e1,hlt⟩
 · refine ⟨by rw [norm_neg,norm_rot90,he1_norm],
     by rw [inner_neg_right,inner_rot90_self,neg_zero],?_⟩
   rw [inner_neg_right]
   have hgt : 0 < inner ℝ (r2 - p2) (rot90 e1) := lt_of_le_of_ne (not_lt.mp hlt) hrn_ne.symm
   linarith
private lemma det2_mul_sign_of_outwardNormal {p2 q2 r2 d2 : E2}
   (hpq : q2 ≠ p2) (hdet : det2 (q2 - p2) (r2 - p2) ≠ 0)
   (hd : 0 < inner ℝ (d2 - p2) (outwardNormal p2 q2 r2)) :
   det2 (q2 - p2) (r2 - p2)*det2 (q2 - p2) (d2 - p2) < 0 := by
 have hqp_pos : 0 < ‖q2 - p2‖ := norm_pos_iff.mpr (snz hpq)
 set e1 : E2 := ‖q2 - p2‖⁻¹•(q2 - p2)
 have hrel : ∀ z : E2,inner ℝ z (rot90 e1)=‖q2 - p2‖⁻¹*det2 (q2 - p2) z := fun z => by
   rw [real_inner_comm,inner_rot90_left,det2_smul_left]
 dsimp only [outwardNormal] at hd
 split_ifs at hd with hlt
 · rw [hrel] at hlt hd
   have hr : det2 (q2 - p2) (r2 - p2) < 0 := by
     by_contra h;push Not at h;linarith [mul_nonneg (inv_nonneg.mpr hqp_pos.le) h]
   have hd' : 0 < det2 (q2 - p2) (d2 - p2) := by
     by_contra h;push Not at h;linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hqp_pos.le) h]
   exact mul_neg_of_neg_of_pos hr hd'
 · rw [inner_neg_right,hrel] at hd
   rw [hrel] at hlt
   have hr : 0 < det2 (q2 - p2) (r2 - p2) := by
     have hge : 0 <= ‖q2 - p2‖⁻¹*det2 (q2 - p2) (r2 - p2) := not_lt.mp hlt
     have hnn : 0 <= det2 (q2 - p2) (r2 - p2) := by
       by_contra h;push Not at h;linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hqp_pos) h]
     exact lt_of_le_of_ne hnn hdet.symm
   have hd' : det2 (q2 - p2) (d2 - p2) < 0 := by
     by_contra h;push Not at h;linarith [mul_nonneg (inv_nonneg.mpr hqp_pos.le) h]
   exact mul_neg_of_pos_of_neg hr hd'
private lemma noncollinear_of_li2 {p q s : E3} (hli : LinearIndependent ℝ ![q - p,s - p]) :
   (s - p) - inner ℝ (s - p) (‖q - p‖⁻¹•(q - p))•(‖q - p‖⁻¹•(q - p)) ≠ 0 := by
 intro h0
 have hmem : s - p =
     (inner ℝ (s - p) (‖q - p‖⁻¹•(q - p))*‖q - p‖⁻¹)•(q - p) := by
   have h1 := sub_eq_zero.mp h0;rwa [smul_smul] at h1
 set c := inner ℝ (s - p) (‖q - p‖⁻¹•(q - p))*‖q - p‖⁻¹
 have hsum : ∑ m : Fin 2,(![-c,(1 : ℝ)] m)•(![q - p,s - p] m)=0 := by
   rw [Fin.sum_univ_two]
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,neg_smul]
   rw [hmem];dsimp only [c];abel
 have h10 := Fintype.linearIndependent_iff.mp hli ![-c,1] hsum 1
 simp at h10
private lemma open_triangle_disjoint_base_flap {p2 q2 r2 d2 : E2}
   (hpq : q2 ≠ p2) (hdet : det2 (q2 - p2) (r2 - p2) ≠ 0)
   (hd : 0 < inner ℝ (d2 - p2) (outwardNormal p2 q2 r2)) :
   ∀ (x y : E2),
     (∃ a b c : ℝ,0 < a /\ 0 < b /\ 0 < c /\ a+b+c=1 /\ x=a•p2+b•q2+c•r2) →
     (∃ a' b' c' : ℝ,0 < a' /\ 0 < b' /\ 0 < c' /\ a'+b'+c'=1 /\ y=a'•p2+b'•q2+c'•d2) →
     x ≠ y := by
 obtain ⟨_,horth,hrneg⟩ := outwardNormal_props hpq hdet
 set n := outwardNormal p2 q2 r2
 have hqp_pos : 0 < ‖q2 - p2‖ := norm_pos_iff.mpr (snz hpq)
 have hqn : inner ℝ (q2 - p2) n=0 := by
   have : q2 - p2=‖q2 - p2‖•(‖q2 - p2‖⁻¹•(q2 - p2)) := by rw [smul_inv_smul₀ hqp_pos.ne']
   rw [this,inner_smul_left];simp [horth]
 rintro x y ⟨a,b,c,-,-,hc,habc,rfl⟩ ⟨a',b',c',-,-,hc',habc',rfl⟩ heq
 have hx : inner ℝ ((a•p2+b•q2+c•r2) - p2) n=c*inner ℝ (r2 - p2) n := by
   have hsub : (a•p2+b•q2+c•r2) - p2=b•(q2 - p2)+c•(r2 - p2) := by
     calc (a•p2+b•q2+c•r2) - p2
        =(a•p2+b•q2+c•r2) - (a+b+c)•p2 := by rw [habc,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [hsub,inner_add_left,inner_smul_left,inner_smul_left]
   simp only [conj_trivial,hqn,mul_zero,zero_add]
 have hy : inner ℝ ((a'•p2+b'•q2+c'•d2) - p2) n=c'*inner ℝ (d2 - p2) n := by
   have hsub : (a'•p2+b'•q2+c'•d2) - p2=b'•(q2 - p2)+c'•(d2 - p2) := by
     calc (a'•p2+b'•q2+c'•d2) - p2
        =(a'•p2+b'•q2+c'•d2) - (a'+b'+c')•p2 := by rw [habc',one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [hsub,inner_add_left,inner_smul_left,inner_smul_left]
   simp only [conj_trivial,hqn,mul_zero,zero_add]
 have hlt : inner ℝ ((a•p2+b•q2+c•r2) - p2) n < 0 := by rw [hx];exact mul_neg_of_pos_of_neg hc hrneg
 have hgt : 0 < inner ℝ ((a'•p2+b'•q2+c'•d2) - p2) n := by rw [hy];exact mul_pos hc' hd
 rw [heq] at hlt;linarith
private lemma open_triangle_disjoint_flaps {A B C D3 : E3} {a b c d1 d2 : E2}
   (hli : LinearIndependent ℝ ![‖A - B‖⁻¹•(A - B),‖C - B‖⁻¹•(C - B),‖D3 - B‖⁻¹•(D3 - B)])
   (hBA : A ≠ B) (hBC : C ≠ B) (hBD : D3 ≠ B)
   (hba : a ≠ b) (hbc : c ≠ b) (hbd1 : d1 ≠ b) (hbd2 : d2 ≠ b)
   (hdistA : dist a b=dist A B) (hdistC : dist c b=dist C B)
   (hdistAC : dist a c=dist A C)
   (hdistD1 : dist d1 b=dist D3 B) (hdistAD1 : dist a d1=dist A D3)
   (hdistD2 : dist d2 b=dist D3 B) (hdistCD2 : dist c d2=dist C D3)
   (hdet : det2 (a - b) (c - b) ≠ 0)
   (hopp1 : det2 (a - b) (c - b)*det2 (a - b) (d1 - b) < 0)
   (hopp2 : det2 (c - b) (a - b)*det2 (c - b) (d2 - b) < 0) :
   ∀ (x y : E2),
     (∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ x=s•a+t•b+r•d1) →
     (∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•c+t'•b+r'•d2) →
     x ≠ y := by
 set U : E3 := ‖A - B‖⁻¹•(A - B)
 set V : E3 := ‖C - B‖⁻¹•(C - B)
 set W : E3 := ‖D3 - B‖⁻¹•(D3 - B)
 set u : E2 := ‖a - b‖⁻¹•(a - b)
 set v : E2 := ‖c - b‖⁻¹•(c - b)
 set w1 : E2 := ‖d1 - b‖⁻¹•(d1 - b)
 set w2_ : E2 := ‖d2 - b‖⁻¹•(d2 - b)
 have habp : 0 < ‖a - b‖ := norm_pos_iff.mpr (snz hba)
 have hcbp : 0 < ‖c - b‖ := norm_pos_iff.mpr (snz hbc)
 have hd1p : 0 < ‖d1 - b‖ := norm_pos_iff.mpr (snz hbd1)
 have hd2p : 0 < ‖d2 - b‖ := norm_pos_iff.mpr (snz hbd2)
 have hna : ‖a - b‖=‖A - B‖ := by simpa [dist_eq_norm] using hdistA
 have hnc : ‖c - b‖=‖C - B‖ := by simpa [dist_eq_norm] using hdistC
 have hnd1 : ‖d1 - b‖=‖D3 - B‖ := by simpa [dist_eq_norm] using hdistD1
 have hnd2 : ‖d2 - b‖=‖D3 - B‖ := by simpa [dist_eq_norm] using hdistD2
 have huv : inner ℝ u v=inner ℝ U V := by
   dsimp only [u,v,U,V]
   rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
   simp only [conj_trivial,hna,hnc,inner_of_dist hdistA hdistC hdistAC]
 have huw1 : inner ℝ u w1=inner ℝ U W := by
   dsimp only [u,w1,U,W]
   rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
   simp only [conj_trivial,hna,hnd1,inner_of_dist hdistA hdistD1 hdistAD1]
 have hvw2 : inner ℝ v w2_=inner ℝ V W := by
   dsimp only [v,w2_,V,W]
   rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
   simp only [conj_trivial,hnc,hnd2,inner_of_dist hdistC hdistD2 hdistCD2]
 have hduv : det2 u v ≠ 0 := by
   dsimp only [u,v];rw [det2_smul_left,det2_smul_right]
   exact mul_ne_zero (inv_ne_zero habp.ne') (mul_ne_zero (inv_ne_zero hcbp.ne') hdet)
 have hopp1' : det2 u v*det2 u w1 < 0 := by
   dsimp only [u,v,w1];rw [det2_smul_left,det2_smul_right,det2_smul_left,det2_smul_right]
   have hfac : 0 < ‖a - b‖⁻¹*‖c - b‖⁻¹*(‖a - b‖⁻¹*‖d1 - b‖⁻¹) := by positivity
   have : ‖a - b‖⁻¹*(‖c - b‖⁻¹*det2 (a - b) (c - b)) *
       (‖a - b‖⁻¹*(‖d1 - b‖⁻¹*det2 (a - b) (d1 - b))) =
       (‖a - b‖⁻¹*‖c - b‖⁻¹*(‖a - b‖⁻¹*‖d1 - b‖⁻¹)) *
         (det2 (a - b) (c - b)*det2 (a - b) (d1 - b)) := by ring
   rw [this];exact mul_neg_of_pos_of_neg hfac hopp1
 have hopp2' : 0 < det2 u v*det2 v w2_ := by
   dsimp only [u,v,w2_];rw [det2_smul_left,det2_smul_right,det2_smul_left,det2_smul_right]
   have hfac : 0 < ‖a - b‖⁻¹*‖c - b‖⁻¹*(‖c - b‖⁻¹*‖d2 - b‖⁻¹) := by positivity
   have hneg : det2 (a - b) (c - b)=-det2 (c - b) (a - b) := by rw [det2_symm]
   have : ‖a - b‖⁻¹*(‖c - b‖⁻¹*det2 (a - b) (c - b)) *
       (‖c - b‖⁻¹*(‖d2 - b‖⁻¹*det2 (c - b) (d2 - b))) =
       (‖a - b‖⁻¹*‖c - b‖⁻¹*(‖c - b‖⁻¹*‖d2 - b‖⁻¹)) *
         (-(det2 (c - b) (a - b)*det2 (c - b) (d2 - b))) := by rw [hneg];ring
   rw [this];exact mul_pos hfac (by linarith)
 rintro x y ⟨s,t,r,hs,_,hr,hstr,rfl⟩ ⟨s',t',r',hs',_,hr',hstr',rfl⟩ heq
 have hsub1 : (s•a+t•b+r•d1) - b=(s*‖a - b‖)•u+(r*‖d1 - b‖)•w1 := by
   have h1 : (s•a+t•b+r•d1) - b=s•(a - b)+r•(d1 - b) := by
     calc (s•a+t•b+r•d1) - b
        =(s•a+t•b+r•d1) - (s+t+r)•b := by rw [hstr,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [h1];dsimp only [u,w1]
   rw [mul_smul,mul_smul,smul_inv_smul₀ habp.ne',smul_inv_smul₀ hd1p.ne']
 have hsub2 : (s'•c+t'•b+r'•d2) - b=(s'*‖c - b‖)•v+(r'*‖d2 - b‖)•w2_ := by
   have h1 : (s'•c+t'•b+r'•d2) - b=s'•(c - b)+r'•(d2 - b) := by
     calc (s'•c+t'•b+r'•d2) - b
        =(s'•c+t'•b+r'•d2) - (s'+t'+r')•b := by rw [hstr',one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [h1];dsimp only [v,w2_]
   rw [mul_smul,mul_smul,smul_inv_smul₀ hcbp.ne',smul_inv_smul₀ hd2p.ne']
 exact disjoint_open_cones_3d (norm_unit_vec (snz hBA))
   (norm_unit_vec (snz hBC)) (norm_unit_vec (snz hBD)) hli
   (norm_unit_vec (snz hba)) (norm_unit_vec (snz hbc))
   (norm_unit_vec (snz hbd1)) (norm_unit_vec (snz hbd2))
   huv huw1 hvw2 hduv hopp1' hopp2'
   (s*‖a - b‖) (r*‖d1 - b‖) (s'*‖c - b‖) (r'*‖d2 - b‖)
   (mul_pos hs habp) (mul_pos hr hd1p) (mul_pos hs' hcbp) (mul_pos hr' hd2p)
   (by rw [← hsub1,← hsub2,heq])
/- ## General exposed-face classification and finite dual-tree helpers -/
private lemma exposed_eq_convexHull_filter {n : ℕ} {v : Fin n -> E3} {F : Set E3}
   (hexp : IsExposed ℝ (convexHull ℝ (Set.range v)) F) (hne : F.Nonempty) :
   ∃ (L : E3 →L[ℝ] ℝ) (M : ℝ),
     (∀ i : Fin n,L (v i) <= M) ∧
     (Finset.univ.filter (fun i : Fin n => L (v i)=M)).Nonempty ∧
     F=convexHull ℝ (v '' (Finset.univ.filter (fun i : Fin n => L (v i)=M) : Set (Fin n))) := by
 classical
 obtain ⟨L,hL⟩ := hexp hne
 have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
   by_contra hemp
   rw [Finset.not_nonempty_iff_eq_empty] at hemp
   have hrange : Set.range v=∅ := by
     ext x;simp only [Set.mem_range,Set.mem_empty_iff_false,iff_false,not_exists]
     intro i;exact absurd (Finset.mem_univ i) (by rw [hemp];simp)
   rw [hrange,convexHull_empty] at hL
   have : F=∅ := by rw [hL];simp
   exact Set.not_nonempty_empty (this ▸ hne)
 let vals : Finset ℝ := Finset.univ.image (fun i : Fin n => L (v i))
 have hvals_ne : vals.Nonempty := hne_univ.image _
 let M : ℝ := vals.max' hvals_ne
 let I : Finset (Fin n) := Finset.univ.filter (fun i => L (v i)=M)
 have hI_ne : I.Nonempty := by
   obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
   exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
 have hle_M : ∀ i : Fin n,L (v i) <= M := fun i =>
   Finset.le_max' vals (L (v i)) (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
 have hL_le : ∀ x ∈ convexHull ℝ (Set.range v),L x <= M := by
   have hsub : convexHull ℝ (Set.range v) ⊆ {x : E3 | L x <= M} := by
     refine convexHull_min ?_ ?_
     · rintro _ ⟨i,rfl⟩;exact hle_M i
     · intro x hx y hy a b ha hb hab
       change L (a•x+b•y) <= M
       rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
       have h1 : a*L x+b*L y <= a*M+b*M :=
         add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
       linarith [show a*M+b*M=M by rw [← add_mul,hab,one_mul]]
   exact fun x hx => hsub hx
 have hmax_iff : ∀ x ∈ convexHull ℝ (Set.range v),
     (∀ y ∈ convexHull ℝ (Set.range v),L y <= L x) ↔ L x=M := by
   intro x hx
   constructor
   · intro hmax
     apply le_antisymm (hL_le x hx)
     obtain ⟨i0,hi0⟩ := hI_ne
     rw [← (Finset.mem_filter.mp hi0).2]
     exact hmax (v i0) (subset_convexHull ℝ _ ⟨i0,rfl⟩)
   · intro heq y hy;rw [heq];exact hL_le y hy
 refine ⟨L,M,hle_M,hI_ne,?_⟩
 rw [hL]
 ext x
 simp only [Set.mem_ofPred_eq]
 constructor
 · rintro ⟨hx,hmax⟩
   have hLx : L x=M := (hmax_iff x hx).mp hmax
   rw [convexHull_eq] at hx
   rcases hx with ⟨ι,t,w,z,hw0,hw1,hz,rfl⟩
   have hsubI : ∀ j ∈ t,w j ≠ 0 -> z j ∈ v '' (I : Set (Fin n)) := by
     intro j hj hwj
     have hwpos : 0 < w j := lt_of_le_of_ne (hw0 j hj) (Ne.symm hwj)
     rcases hz j hj with ⟨i,hi_eq⟩
     refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩,hi_eq⟩
     by_contra hneM
     have hlt : L (v i) < M := lt_of_le_of_ne (hle_M i) hneM
     have hL_sum : L (t.centerMass w z)=∑ k ∈ t,w k*L (z k) := by
       rw [Finset.centerMass_eq_of_sum_1 _ _ hw1,map_sum]
       refine Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul]
     have hstrict : ∑ k ∈ t,w k*L (z k) < ∑ k ∈ t,w k*M := by
       refine Finset.sum_lt_sum (fun k hk => ?_) ⟨j,hj,?_⟩
       · rcases hz k hk with ⟨ik,hik⟩
         rw [← hik]
         exact mul_le_mul_of_nonneg_left (hle_M ik) (hw0 k hk)
       · rw [← hi_eq];exact mul_lt_mul_of_pos_left hlt hwpos
     rw [← hL_sum,← Finset.sum_mul,hw1,one_mul,hLx] at hstrict
     linarith
   let t' := t.filter (fun j => w j ≠ 0)
   have hw1' : ∑ j ∈ t',w j=1 := by
     rw [← hw1]
     refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
     simp only [t',Finset.mem_filter,not_and,not_not] at hnot
     exact hnot hj
   have hcm_eq : t.centerMass w z=t'.centerMass w z := by
     rw [Finset.centerMass_eq_of_sum_1 _ _ hw1,Finset.centerMass_eq_of_sum_1 _ _ hw1']
     symm
     refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
     simp only [t',Finset.mem_filter,not_and,not_not] at hnot
     rw [hnot hj,zero_smul]
   rw [hcm_eq]
   exact (convex_convexHull ℝ _).centerMass_mem (fun j hj => hw0 j (Finset.mem_of_mem_filter j hj))
     (by rw [hw1'];exact zero_lt_one)
     (fun j hj => subset_convexHull ℝ _ (hsubI j (Finset.mem_of_mem_filter j hj) (Finset.mem_filter.mp hj).2))
 · intro hx
   have hxP : x ∈ convexHull ℝ (Set.range v) :=
     convexHull_mono (by rintro _ ⟨i,_,rfl⟩;exact ⟨i,rfl⟩) hx
   refine ⟨hxP,(hmax_iff x hxP).mpr ?_⟩
   have hsub : convexHull ℝ (v '' (I : Set (Fin n))) ⊆ {y : E3 | L y=M} := by
     refine convexHull_min ?_ ?_
     · rintro _ ⟨i,hi,rfl⟩;exact (Finset.mem_filter.mp hi).2
     · intro y hy z hz a b _ _ hab
       change L (a•y+b•z)=M
       rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,show L y=M from hy,
         show L z=M from hz,← add_mul,hab,one_mul]
   exact hsub hx
private lemma star_graph_isTree_fin {n : ℕ} (c : Fin n) :
   (SimpleGraph.fromRel (fun a b : Fin n => (a=c /\ b ≠ c) \/ (b=c /\ a ≠ c))).IsTree := by
 haveI : Nonempty (Fin n) := ⟨c⟩
 let G := SimpleGraph.fromRel (fun a b : Fin n => (a=c /\ b ≠ c) \/ (b=c /\ a ≠ c))
 have hadj : ∀ a b : Fin n,G.Adj a b ↔ (a=c /\ b ≠ c) \/ (b=c /\ a ≠ c) := by
   intro a b;rw [SimpleGraph.fromRel_adj]
   constructor
   · rintro ⟨_,h | h⟩;exact h;exact h.symm
   · rintro (⟨rfl,hne⟩ | ⟨rfl,hne⟩)
     · exact ⟨hne.symm,Or.inl (Or.inl ⟨rfl,hne⟩)⟩
     · exact ⟨hne,Or.inl (Or.inr ⟨rfl,hne⟩)⟩
 refine ⟨⟨fun a b => ?_⟩,fun u p hp => ?_⟩
 · have htoc : ∀ x : Fin n,G.Reachable x c := fun x => by
     by_cases hx : x=c
     · rw [hx]
     · exact SimpleGraph.Adj.reachable ((hadj x c).mpr (Or.inr ⟨rfl,hx⟩))
   exact (htoc a).trans (htoc b).symm
 · have hlen : 3 <= p.length := hp.three_le_length
   cases p with
   | nil => simp at hlen
   | @cons u v _ h1 p1 =>
     cases p1 with
     | nil => simp at hlen
     | @cons _ w _ h2 p2 =>
       cases p2 with
       | nil => simp at hlen
       | @cons _ z _ h3 p3 =>
         have hnodup : (v :: w :: z :: p3.support.tail).Nodup := by
           simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
         rcases (hadj u v).mp h1 with ⟨huc,hvc⟩ | ⟨hvc,huc⟩
         · subst u
           rcases (hadj v w).mp h2 with ⟨h,_⟩ | ⟨hwc,_⟩
           · exact hvc h
           · subst w
             have hmemc : c ∈ z :: p3.support.tail := by
               have hlast := SimpleGraph.Walk.end_mem_support p3
               simpa [SimpleGraph.Walk.support_cons] using hlast
             exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 hmemc
         · subst v
           rcases (hadj c w).mp h2 with ⟨_,hwc⟩ | ⟨_,hcc⟩
           · rcases (hadj w z).mp h3 with ⟨h,_⟩ | ⟨hzc,_⟩
             · exact hwc h
             · subst z
               exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem w List.mem_cons_self)
           · exact absurd rfl hcc
private lemma double_star_isTree_fin6 :
   (SimpleGraph.fromRel (fun a b : Fin 6 =>
     (a=0 /\ (b=1 \/ b=2 \/ b=3)) \/ (b=0 /\ (a=1 \/ a=2 \/ a=3)) ∨
     (a=3 /\ (b=4 \/ b=5)) \/ (b=3 /\ (a=4 \/ a=5)))).IsTree := by
 let R : Fin 6 -> Fin 6 -> Prop := fun a b =>
   (a=0 /\ (b=1 \/ b=2 \/ b=3)) \/ (b=0 /\ (a=1 \/ a=2 \/ a=3)) ∨
   (a=3 /\ (b=4 \/ b=5)) \/ (b=3 /\ (a=4 \/ a=5))
 let G := SimpleGraph.fromRel R
 have hadj : ∀ a b : Fin 6,G.Adj a b ↔ R a b := by
   intro a b;rw [SimpleGraph.fromRel_adj]
   fin_cases a <;> fin_cases b <;> simp [R]
 have h03 : G.Adj 0 3 := (hadj 0 3).mpr (by simp [R])
 refine ⟨⟨fun a b => ?_⟩,fun u p hp => ?_⟩
 · have hto0 : ∀ x : Fin 6,G.Reachable x 0 := fun x => by
     fin_cases x
     · exact SimpleGraph.Reachable.refl 0
     · exact SimpleGraph.Adj.reachable ((hadj 1 0).mpr (by simp [R]))
     · exact SimpleGraph.Adj.reachable ((hadj 2 0).mpr (by simp [R]))
     · exact SimpleGraph.Adj.reachable h03.symm
     · exact (SimpleGraph.Adj.reachable ((hadj 4 3).mpr (by simp [R]))).trans (SimpleGraph.Adj.reachable h03.symm)
     · exact (SimpleGraph.Adj.reachable ((hadj 5 3).mpr (by simp [R]))).trans (SimpleGraph.Adj.reachable h03.symm)
   exact (hto0 a).trans (hto0 b).symm
 · -- No cycle of length >= 3 in a double star: every internal vertex has 2 distinct neighbors,so must be 0 or 3
   have hmid_hub : ∀ a b c : Fin 6,G.Adj a b -> G.Adj b c -> a ≠ c -> b=0 \/ b=3 := by
     intro a b c h1 h2 hne
     rw [hadj] at h1 h2
     fin_cases b <;> fin_cases a <;> fin_cases c <;> simp [R] at h1 h2 hne ⊢
   have hlen : 3 <= p.length := hp.three_le_length
   have he_nodup := hp.edges_nodup
   cases p with
   | nil => simp at hlen
   | @cons u v _ h1 p1 =>
     cases p1 with
     | nil => simp at hlen
     | @cons _ w _ h2 p2 =>
       cases p2 with
       | nil => simp at hlen
       | @cons _ z _ h3 p3 =>
         simp only [SimpleGraph.Walk.edges_cons,List.nodup_cons,List.mem_cons,not_or] at he_nodup
         have huw : u ≠ w := fun h => by
           subst h;exact he_nodup.1.1 Sym2.eq_swap
         have hvz : v ≠ z := fun h => by
           subst h;exact he_nodup.2.1.1 Sym2.eq_swap
         have hv_hub : v=0 \/ v=3 := hmid_hub u v w h1 h2 huw
         have hw_hub : w=0 \/ w=3 := hmid_hub v w z h2 h3 hvz
         have hvw_ne : v ≠ w := h2.ne
         cases p3 with
         | nil =>
           have h3' : G.Adj w u := h3
           rw [hadj] at h1 h3'
           rcases hv_hub with rfl | rfl <;> rcases hw_hub with rfl | rfl
           · exact absurd rfl hvw_ne
           · fin_cases u <;> simp [R] at h1 h3'
           · fin_cases u <;> simp [R] at h1 h3'
           · exact absurd rfl hvw_ne
         | @cons _ t _ h4 p4 =>
           simp only [SimpleGraph.Walk.edges_cons,List.nodup_cons,List.mem_cons,not_or] at he_nodup
           have hwt : w ≠ t := fun h => by
             subst h;exact he_nodup.2.2.1.1 Sym2.eq_swap
           have hz_hub : z=0 \/ z=3 := hmid_hub w z t h3 h4 hwt
           have hwz_ne : w ≠ z := h3.ne
           rcases hv_hub with rfl | rfl <;> rcases hw_hub with rfl | rfl <;> rcases hz_hub with rfl | rfl <;>
             first | exact absurd rfl hvw_ne | exact absurd rfl hwz_ne | exact absurd rfl hvz
/- ## Chain-of-sectors helpers for 3-cones and 4-cones -/
private lemma chain4_props {u0_ u1_ u2_ u3 u4 : E2} {α1 α2 α3 α4 : ℝ}
   (hu0_ : ‖u0_‖=1) (hu1_ : ‖u1_‖=1) (hu2_ : ‖u2_‖=1) (hu3 : ‖u3‖=1) (hu4 : ‖u4‖=1)
   (hα10 : 0 < α1) (hα1π : α1 < Real.pi)
   (hα20 : 0 < α2) (hα2π : α2 < Real.pi)
   (hα30 : 0 < α3) (hα3π : α3 < Real.pi)
   (hα40 : 0 < α4) (hα4π : α4 < Real.pi)
   (hsum : α1+α2+α3+α4 < 2*Real.pi)
   (h01 : inner ℝ u0_ u1_=Real.cos α1)
   (h12 : inner ℝ u1_ u2_=Real.cos α2)
   (h23 : inner ℝ u2_ u3=Real.cos α3)
   (h34 : inner ℝ u3 u4=Real.cos α4)
   (hd : (0 < det2 u0_ u1_ /\ 0 < det2 u1_ u2_ /\ 0 < det2 u2_ u3 /\ 0 < det2 u3 u4) ∨
         (det2 u0_ u1_ < 0 /\ det2 u1_ u2_ < 0 /\ det2 u2_ u3 < 0 /\ det2 u3 u4 < 0)) :
   (∀ i j : Fin 4,i ≠ j →
     ∀ s r s' r' : ℝ,0 < s -> 0 < r -> 0 < s' -> 0 < r' →
       s•(![u0_,u1_,u2_,u3] i)+r•(![u1_,u2_,u3,u4] i) ≠
       s'•(![u0_,u1_,u2_,u3] j)+r'•(![u1_,u2_,u3,u4] j)) ∧
   inner ℝ u1_ u4=Real.cos (α2+α3+α4) ∧
   inner ℝ u0_ u3=Real.cos (α1+α2+α3) := by
 have hpos : ∀ {v0_ v1_ v2_ v3_ v4_ : E2},
     ‖v0_‖=1 -> ‖v1_‖=1 -> ‖v2_‖=1 -> ‖v3_‖=1 -> ‖v4_‖=1 →
     inner ℝ v0_ v1_=Real.cos α1 -> inner ℝ v1_ v2_=Real.cos α2 →
     inner ℝ v2_ v3_=Real.cos α3 -> inner ℝ v3_ v4_=Real.cos α4 →
     0 < det2 v0_ v1_ -> 0 < det2 v1_ v2_ -> 0 < det2 v2_ v3_ -> 0 < det2 v3_ v4_ →
     (∀ i j : Fin 4,i ≠ j →
       ∀ s r s' r' : ℝ,0 < s -> 0 < r -> 0 < s' -> 0 < r' →
         s•(![v0_,v1_,v2_,v3_] i)+r•(![v1_,v2_,v3_,v4_] i) ≠
         s'•(![v0_,v1_,v2_,v3_] j)+r'•(![v1_,v2_,v3_,v4_] j)) ∧
     inner ℝ v1_ v4_=Real.cos (α2+α3+α4) ∧
     inner ℝ v0_ v3_=Real.cos (α1+α2+α3) := by
   intro v0_ v1_ v2_ v3_ v4_ hv0_ hv1_ hv2_ hv3_ hv4_ hi01 hi12 hi23 hi34 hd01 hd12 hd23 hd34
   have hv0_eq : v0_=rotFrom v0_ 0 := by simp [rotFrom]
   have hv1_eq : v1_=rotFrom v0_ α1 := by
     rw [hv0_eq] at hi01 hd01;simpa [zero_add] using rotFrom_step hv0_ hv1_ hα10 hα1π hi01 hd01
   have hv2_eq : v2_=rotFrom v0_ (α1+α2) := by
     rw [hv1_eq] at hi12 hd12;exact rotFrom_step hv0_ hv2_ hα20 hα2π hi12 hd12
   have hv3_eq : v3_=rotFrom v0_ (α1+α2+α3) := by
     rw [hv2_eq] at hi23 hd23;exact rotFrom_step hv0_ hv3_ hα30 hα3π hi23 hd23
   have hv4_eq : v4_=rotFrom v0_ (α1+α2+α3+α4) := by
     rw [hv3_eq] at hi34 hd34;exact rotFrom_step hv0_ hv4_ hα40 hα4π hi34 hd34
   refine ⟨?_,?_,?_⟩
   · intro i j hij s r s' r' hs hr hs' hr' heq
     have hlt : ∀ {a b : Fin 4},a < b →
         ∀ s1_ r1_ s2_ r2_ : ℝ,0 < s1_ -> 0 < r1_ -> 0 < s2_ -> 0 < r2_ →
           s1_•(![v0_,v1_,v2_,v3_] a)+r1_•(![v1_,v2_,v3_,v4_] a) ≠
           s2_•(![v0_,v1_,v2_,v3_] b)+r2_•(![v1_,v2_,v3_,v4_] b) := by
       intro a b hab s1_ r1_ s2_ r2_ hs1_ hr1_ hs2_ hr2_ h
       let θ : Fin 4 -> ℝ := ![0,α1,α1+α2,α1+α2+α3]
       let ψ : Fin 4 -> ℝ := ![α1,α2,α3,α4]
       have hA : ![v0_,v1_,v2_,v3_] a=rotFrom v0_ (θ a) := by
         fin_cases a
         · exact hv0_eq
         · exact hv1_eq
         · exact hv2_eq
         · exact hv3_eq
       have hA' : ![v1_,v2_,v3_,v4_] a=rotFrom v0_ (θ a+ψ a) := by
         fin_cases a
         · simpa [θ,ψ] using hv1_eq
         · exact hv2_eq
         · exact hv3_eq
         · exact hv4_eq
       have hB : ![v0_,v1_,v2_,v3_] b=rotFrom v0_ (θ b) := by
         fin_cases b
         · exact hv0_eq
         · exact hv1_eq
         · exact hv2_eq
         · exact hv3_eq
       have hB' : ![v1_,v2_,v3_,v4_] b=rotFrom v0_ (θ b+ψ b) := by
         fin_cases b
         · simpa [θ,ψ] using hv1_eq
         · exact hv2_eq
         · exact hv3_eq
         · exact hv4_eq
       rw [hA,hA',hB,hB'] at h
       have hψa0 : 0 < ψ a := by fin_cases a <;> simp [ψ,hα10,hα20,hα30,hα40]
       have hψaπ : ψ a < Real.pi := by fin_cases a <;> simp [ψ,hα1π,hα2π,hα3π,hα4π]
       have hψb0 : 0 < ψ b := by fin_cases b <;> simp [ψ,hα10,hα20,hα30,hα40]
       have hψbπ : ψ b < Real.pi := by fin_cases b <;> simp [ψ,hα1π,hα2π,hα3π,hα4π]
       have hle : θ a+ψ a <= θ b := by
         fin_cases a <;> fin_cases b <;> simp [θ,ψ] at hab ⊢ <;> linarith
       have h2π : θ b+ψ b - θ a <= 2*Real.pi := by
         fin_cases a <;> fin_cases b <;> simp [θ,ψ] at hab ⊢ <;> linarith
       exact disjoint_rot_sectors hv0_ hψa0 hψaπ hψb0 hψbπ hle h2π s1_ r1_ s2_ r2_ hs1_ hr1_ hs2_ hr2_ h
     rcases lt_or_gt_of_ne hij with hab | hba
     · exact hlt hab s r s' r' hs hr hs' hr' heq
     · exact hlt hba s' r' s r hs' hr' hs hr heq.symm
   · rw [hv1_eq,hv4_eq,rotFrom_inner hv0_]
     have : α1 - (α1+α2+α3+α4)=-(α2+α3+α4) := by ring
     rw [this,Real.cos_neg]
   · rw [hv0_eq,hv3_eq,rotFrom_inner hv0_]
     have : 0 - (α1+α2+α3)=-(α1+α2+α3) := by ring
     rw [this,Real.cos_neg]
 rcases hd with ⟨hd01,hd12,hd23,hd34⟩ | ⟨hd01,hd12,hd23,hd34⟩
 · exact hpos hu0_ hu1_ hu2_ hu3 hu4 h01 h12 h23 h34 hd01 hd12 hd23 hd34
 · have h := hpos (by rw [refl2_norm];exact hu0_) (by rw [refl2_norm];exact hu1_)
     (by rw [refl2_norm];exact hu2_) (by rw [refl2_norm];exact hu3) (by rw [refl2_norm];exact hu4)
     (by rw [refl2_inner];exact h01) (by rw [refl2_inner];exact h12)
     (by rw [refl2_inner];exact h23) (by rw [refl2_inner];exact h34)
     (by rw [refl2_det2];linarith) (by rw [refl2_det2];linarith)
     (by rw [refl2_det2];linarith) (by rw [refl2_det2];linarith)
   refine ⟨?_,by have h1 := h.2.1;rwa [refl2_inner] at h1,by have h2 := h.2.2;rwa [refl2_inner] at h2⟩
   intro i j hij s r s' r' hs hr hs' hr' heq
   have hreq := congrArg refl2 heq
   simp only [refl2_add,refl2_smul] at hreq
   have h1 : refl2 (![u0_,u1_,u2_,u3] i)=![refl2 u0_,refl2 u1_,refl2 u2_,refl2 u3] i := by
     fin_cases i <;> rfl
   have h2 : refl2 (![u1_,u2_,u3,u4] i)=![refl2 u1_,refl2 u2_,refl2 u3,refl2 u4] i := by
     fin_cases i <;> rfl
   have h3 : refl2 (![u0_,u1_,u2_,u3] j)=![refl2 u0_,refl2 u1_,refl2 u2_,refl2 u3] j := by
     fin_cases j <;> rfl
   have h4 : refl2 (![u1_,u2_,u3,u4] j)=![refl2 u1_,refl2 u2_,refl2 u3,refl2 u4] j := by
     fin_cases j <;> rfl
   rw [h1,h2,h3,h4] at hreq
   exact h.1 i j hij s r s' r' hs hr hs' hr' hreq
private lemma chain2_inner_cos {u0_ u1_ u2_ : E2} {α1 α2 : ℝ}
   (hu0_ : ‖u0_‖=1) (hu1_ : ‖u1_‖=1) (hu2_ : ‖u2_‖=1)
   (hα10 : 0 < α1) (hα1π : α1 < Real.pi)
   (hα20 : 0 < α2) (hα2π : α2 < Real.pi)
   (h01 : inner ℝ u0_ u1_=Real.cos α1)
   (h12 : inner ℝ u1_ u2_=Real.cos α2)
   (hd : (0 < det2 u0_ u1_ /\ 0 < det2 u1_ u2_) \/ (det2 u0_ u1_ < 0 /\ det2 u1_ u2_ < 0)) :
   inner ℝ u0_ u2_=Real.cos (α1+α2) := by
 have hpos : ∀ {v0_ v1_ v2_ : E2},‖v0_‖=1 -> ‖v1_‖=1 -> ‖v2_‖=1 →
     inner ℝ v0_ v1_=Real.cos α1 -> inner ℝ v1_ v2_=Real.cos α2 →
     0 < det2 v0_ v1_ -> 0 < det2 v1_ v2_ -> inner ℝ v0_ v2_=Real.cos (α1+α2) := by
   intro v0_ v1_ v2_ hv0_ hv1_ hv2_ hi01 hi12 hd01 hd12
   have hv0 : v0_=rotFrom v0_ 0 := by simp [rotFrom]
   have hv1 : v1_=rotFrom v0_ α1 := by
     rw [hv0] at hi01 hd01;simpa [zero_add] using rotFrom_step hv0_ hv1_ hα10 hα1π hi01 hd01
   have hv2 : v2_=rotFrom v0_ (α1+α2) := by
     rw [hv1] at hi12 hd12;exact rotFrom_step hv0_ hv2_ hα20 hα2π hi12 hd12
   rw [hv0,hv2,rotFrom_inner hv0_,zero_sub,Real.cos_neg]
 rcases hd with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · exact hpos hu0_ hu1_ hu2_ h01 h12 h1 h2
 · have := hpos (by rw [refl2_norm];exact hu0_) (by rw [refl2_norm];exact hu1_)
     (by rw [refl2_norm];exact hu2_) (by rw [refl2_inner];exact h01) (by rw [refl2_inner];exact h12)
     (by rw [refl2_det2];linarith) (by rw [refl2_det2];linarith)
   rwa [refl2_inner] at this
private lemma dist_sq_lt_of_cos_lt {o p q : E2} {O P Q : E3} {γ θ : ℝ}
   (hpo : p ≠ o) (hqo : q ≠ o)
   (hdp : ‖p - o‖=‖P - O‖) (hdq : ‖q - o‖=‖Q - O‖)
   (hinner2 : inner ℝ (‖p - o‖⁻¹•(p - o)) (‖q - o‖⁻¹•(q - o))=Real.cos θ)
   (hinner3 : inner ℝ (‖P - O‖⁻¹•(P - O)) (‖Q - O‖⁻¹•(Q - O))=Real.cos γ)
   (hcos_lt : Real.cos θ < Real.cos γ) :
   ‖P - Q‖^2 < ‖p - q‖^2 := by
 have hp_pos : 0 < ‖p - o‖ := norm_pos_iff.mpr (snz hpo)
 have hq_pos : 0 < ‖q - o‖ := norm_pos_iff.mpr (snz hqo)
 have hP_pos : 0 < ‖P - O‖ := hdp ▸ hp_pos
 have hQ_pos : 0 < ‖Q - O‖ := hdq ▸ hq_pos
 have hin2 : inner ℝ (p - o) (q - o)=‖p - o‖*‖q - o‖*Real.cos θ := by
   rw [← hinner2,inner_smul_left,inner_smul_right];simp only [conj_trivial]
   field_simp [hp_pos.ne',hq_pos.ne']
 have hin3 : inner ℝ (P - O) (Q - O)=‖P - O‖*‖Q - O‖*Real.cos γ := by
   rw [← hinner3,inner_smul_left,inner_smul_right];simp only [conj_trivial]
   field_simp [hP_pos.ne',hQ_pos.ne']
 have h2d := norm_sub_sq_real (p - o) (q - o)
 have h3d := norm_sub_sq_real (P - O) (Q - O)
 rw [sub_sub_sub_cancel_right] at h2d h3d
 rw [h2d,h3d,hin2,hin3,hdp,hdq]
 nlinarith [mul_pos hP_pos hQ_pos]
/- ## Part 2: Tetrahedra (`S.card=4`) -/
private lemma affineIndependent_of_card_four_interior {v : Fin 4 -> E3}
   (hint : (interior (convexHull ℝ (Set.range v))).Nonempty) :
   AffineIndependent ℝ v := by
 obtain ⟨c,hc⟩ := hint
 let d : Fin 3 -> E3 := fun i => v i.succ - v 0
 let W : Submodule ℝ E3 := Submodule.span ℝ (Set.range d)
 have hverts_sub : Set.range v ⊆ {x : E3 | x - v 0 ∈ W} := by
   rintro _ ⟨j,rfl⟩;change v j - v 0 ∈ W
   refine Fin.cases (by rw [sub_self];exact W.zero_mem) (fun i => Submodule.subset_span ⟨i,rfl⟩) j
 have hconv : Convex ℝ {x : E3 | x - v 0 ∈ W} := by
   intro x hx y hy a b _ _ hab;change (a•x+b•y) - v 0 ∈ W
   have heq : (a•x+b•y) - v 0=a•(x - v 0)+b•(y - v 0) := by
     calc (a•x+b•y) - v 0=(a•x+b•y) - (a+b)•v 0 := by rw [hab,one_smul]
       _=_ := by rw [add_smul,smul_sub,smul_sub];abel
   rw [heq];exact W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
 have hhull_sub : convexHull ℝ (Set.range v) ⊆ {x : E3 | x - v 0 ∈ W} := convexHull_min hverts_sub hconv
 obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
 have hc_mem : c - v 0 ∈ W := hhull_sub (hball (Metric.mem_ball_self hr))
 have hW_top : W=⊤ := by
   rw [Submodule.eq_top_iff']
   intro u
   let t : ℝ := r / (2*(‖u‖+1))
   have hdenom : 0 < 2*(‖u‖+1) := by positivity
   have ht_pos : 0 < t := div_pos hr hdenom
   have hdist : dist (c+t•u) c < r := by
     rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht_pos.le]
     dsimp only [t];rw [div_mul_eq_mul_div,div_lt_iff₀ hdenom];nlinarith [norm_nonneg u]
   have hcu : (c+t•u) - v 0 ∈ W := hhull_sub (hball (Metric.mem_ball.mpr hdist))
   have htu : t•u ∈ W := by
     have : ((c+t•u) - v 0) - (c - v 0)=t•u := by abel
     rw [← this];exact W.sub_mem hcu hc_mem
   rw [← inv_smul_smul₀ ht_pos.ne' u];exact W.smul_mem t⁻¹ htu
 have hli : LinearIndependent ℝ d :=
   linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hW_top.symm) (by simp [E3])
 rw [affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin 4)]
 have heq : (fun i : {x : Fin 4 // x ≠ 0} => v i -ᵥ v 0) =
     d ∘ (fun i : {x : Fin 4 // x ≠ 0} => i.1.pred i.2) := by
   ext ⟨i,hi⟩;simp [d,vsub_eq_sub,Fin.succ_pred]
 rw [heq]
 exact hli.comp _ (fun ⟨a,ha⟩ ⟨b,hb⟩ h => Subtype.ext (by
   have := congrArg Fin.succ h;simpa [Fin.succ_pred] using this))
private lemma linearIndependent_edges_at {v : Fin 4 -> E3} (haff : AffineIndependent ℝ v)
   (i0 i1 i2 i3 : Fin 4) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
   (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
   LinearIndependent ℝ ![v i1 - v i0,v i2 - v i0,v i3 - v i0] := by
 have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v i0).mp haff
 let e : Fin 3 -> {x : Fin 4 // x ≠ i0} := ![⟨i1,h01.symm⟩,⟨i2,h02.symm⟩,⟨i3,h03.symm⟩]
 have he_inj : Function.Injective e := fun a b hab => by
   fin_cases a <;> fin_cases b <;> simp [e,h12,h12.symm,h13,h13.symm,h23,h23.symm] at hab ⊢
 have hcomp := hli.comp e he_inj
 have hfun : (fun x : {x : Fin 4 // x ≠ i0} => v x -ᵥ v i0) ∘ e =
     ![v i1 - v i0,v i2 - v i0,v i3 - v i0] := by
   ext k;fin_cases k <;> simp [e,vsub_eq_sub]
 rwa [hfun] at hcomp
private structure SimplexData (v : Fin 4 -> E3) where
 bary : E3 -> Fin 4 -> ℝ
 lin : Fin 4 -> (E3 →L[ℝ] ℝ)
 const : Fin 4 -> ℝ
 bary_eq : ∀ x i,bary x i=lin i x+const i
 bary_sum : ∀ x,∑ i : Fin 4,bary x i=1
 bary_repr : ∀ x,∑ i : Fin 4,bary x i•v i=x
 bary_vert : ∀ i j : Fin 4,bary (v i) j=if i=j then 1 else 0
private noncomputable def mkSimplexData {v : Fin 4 -> E3} (haff : AffineIndependent ℝ v) :
   SimplexData v := by
 have hli := linearIndependent_edges_at haff 0 1 2 3 (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 let B : Module.Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
 let coord : Fin 3 -> (E3 →L[ℝ] ℝ) := fun j => (B.coord j).toContinuousLinearMap
 let lin : Fin 4 -> (E3 →L[ℝ] ℝ) := fun i => Fin.cases (-(coord 0+coord 1+coord 2)) coord i
 let const : Fin 4 -> ℝ := fun i =>
   Fin.cases (1+(coord 0 (v 0)+coord 1 (v 0)+coord 2 (v 0))) (fun j => -coord j (v 0)) i
 let bary : E3 -> Fin 4 -> ℝ := fun x i => lin i x+const i
 have hbary_succ : ∀ (x : E3) (j : Fin 3),bary x j.succ=B.repr (x - v 0) j := fun x j => by
   dsimp only [bary,lin,const,coord]
   simp only [Fin.cases_succ,LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,
     map_sub,Finsupp.sub_apply];ring
 have hbary_zero : ∀ x : E3,bary x 0=1 - (bary x 1+bary x 2+bary x 3) := fun x => by
   change bary x 0=1 - (bary x (Fin.succ 0)+bary x (Fin.succ 1)+bary x (Fin.succ 2))
   dsimp only [bary,lin,const,coord]
   simp only [Fin.cases_zero,Fin.cases_succ,neg_apply,add_apply];ring
 refine ⟨bary,lin,const,fun _ _ => rfl,?_,?_,?_⟩
 · intro x;rw [Fin.sum_univ_four,hbary_zero x];ring
 · intro x
   rw [Fin.sum_univ_four,hbary_zero x]
   have hsum3 : (B.repr (x - v 0) 0)•(v 1 - v 0)+(B.repr (x - v 0) 1)•(v 2 - v 0) +
       (B.repr (x - v 0) 2)•(v 3 - v 0)=x - v 0 := by
     have htot := B.sum_repr (x - v 0);rw [Fin.sum_univ_three] at htot
     have hB0 : B 0=v 1 - v 0 := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
     have hB1 : B 1=v 2 - v 0 := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
     have hB2 : B 2=v 3 - v 0 := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
     rwa [hB0,hB1,hB2] at htot
   rw [show bary x 1=B.repr (x - v 0) 0 from hbary_succ x 0,
     show bary x 2=B.repr (x - v 0) 1 from hbary_succ x 1,
     show bary x 3=B.repr (x - v 0) 2 from hbary_succ x 2]
   have halg : (1 - (B.repr (x - v 0) 0+B.repr (x - v 0) 1+B.repr (x - v 0) 2))•v 0 +
       B.repr (x - v 0) 0•v 1+B.repr (x - v 0) 1•v 2+B.repr (x - v 0) 2•v 3 =
       v 0+(B.repr (x - v 0) 0•(v 1 - v 0)+B.repr (x - v 0) 1•(v 2 - v 0) +
         B.repr (x - v 0) 2•(v 3 - v 0)) := by
     rw [sub_smul,one_smul,add_smul,add_smul,smul_sub,smul_sub,smul_sub];abel
   rw [halg,hsum3,add_sub_cancel]
 · intro i j
   have hrepr0 : ∀ k : Fin 3,B.repr (v 0 - v 0) k=0 := fun k => by rw [sub_self,map_zero];rfl
   have hrepr_s : ∀ (a b : Fin 3),B.repr (v a.succ - v 0) b=if a=b then 1 else 0 := fun a b => by
     have hBa : v a.succ - v 0=B a := by fin_cases a <;> simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
     rw [hBa,B.repr_self,Finsupp.single_apply]
   refine Fin.cases ?_ (fun a => ?_) i
   · refine Fin.cases ?_ (fun b => ?_) j
     · rw [hbary_zero,show bary (v 0) 1=B.repr (v 0 - v 0) 0 from hbary_succ (v 0) 0,
         show bary (v 0) 2=B.repr (v 0 - v 0) 1 from hbary_succ (v 0) 1,
         show bary (v 0) 3=B.repr (v 0 - v 0) 2 from hbary_succ (v 0) 2];simp [hrepr0]
     · rw [hbary_succ,hrepr0,if_neg (Fin.succ_ne_zero b).symm]
   · refine Fin.cases ?_ (fun b => ?_) j
     · rw [hbary_zero,show bary (v a.succ) 1=B.repr (v a.succ - v 0) 0 from hbary_succ (v a.succ) 0,
         show bary (v a.succ) 2=B.repr (v a.succ - v 0) 1 from hbary_succ (v a.succ) 1,
         show bary (v a.succ) 3=B.repr (v a.succ - v 0) 2 from hbary_succ (v a.succ) 2,
         hrepr_s,hrepr_s,hrepr_s,if_neg (Fin.succ_ne_zero a)]
       fin_cases a <;> simp
     · rw [hbary_succ,hrepr_s];simp [Fin.succ_inj]
private lemma mem_convexHull_iff_bary {v : Fin 4 -> E3} (D : SimplexData v) (x : E3) :
   x ∈ convexHull ℝ (Set.range v) ↔ ∀ i : Fin 4,0 <= D.bary x i := by
 constructor
 · intro hx
   have hsub : convexHull ℝ (Set.range v) ⊆ {y : E3 | ∀ i : Fin 4,0 <= D.bary y i} := by
     refine convexHull_min (by rintro _ ⟨j,rfl⟩ i;rw [D.bary_vert];split_ifs <;> norm_num) ?_
     intro y hy z hz a b ha hb hab i
     change 0 <= D.bary (a•y+b•z) i
     rw [D.bary_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
     have hyi : 0 <= D.lin i y+D.const i := by simpa [D.bary_eq] using hy i
     have hzi : 0 <= D.lin i z+D.const i := by simpa [D.bary_eq] using hz i
     have : a*D.lin i y+b*D.lin i z+D.const i =
         a*(D.lin i y+D.const i)+b*(D.lin i z+D.const i) := by
       calc a*D.lin i y+b*D.lin i z+D.const i
          =a*D.lin i y+b*D.lin i z+(a+b)*D.const i := by rw [hab,one_mul]
         _=_ := by ring
     rw [this];nlinarith
   exact hsub hx
 · intro hnn
   have hcm := (convex_convexHull ℝ (Set.range v)).sum_mem (t := (Finset.univ : Finset (Fin 4)))
     (w := fun i => D.bary x i) (z := v) (fun i _ => hnn i) (D.bary_sum x)
     (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)
   rwa [D.bary_repr x] at hcm
private def face {v : Fin 4 -> E3} (D : SimplexData v) (I : Finset (Fin 4)) : Set E3 :=
 {x | x ∈ convexHull ℝ (Set.range v) /\ ∀ i ∉ I,D.bary x i=0}
private lemma face_eq_of_isExposed {v : Fin 4 -> E3} (D : SimplexData v) {F : Set E3}
   (hexp : IsExposed ℝ (convexHull ℝ (Set.range v)) F) (hne : F.Nonempty) :
   ∃ I : Finset (Fin 4),I.Nonempty /\ F=face D I := by
 obtain ⟨L,M,hle_M,hI_ne,hF⟩ := exposed_eq_convexHull_filter hexp hne
 let I : Finset (Fin 4) := Finset.univ.filter (fun i => L (v i)=M)
 refine ⟨I,hI_ne,?_⟩
 rw [hF]
 ext x
 constructor
 · intro hx
   have hxP : x ∈ convexHull ℝ (Set.range v) :=
     convexHull_mono (by rintro _ ⟨i,_,rfl⟩;exact ⟨i,rfl⟩) hx
   refine ⟨hxP,fun i hi => ?_⟩
   have hsub : convexHull ℝ (v '' (I : Set (Fin 4))) ⊆ {y : E3 | D.bary y i=0} := by
     refine convexHull_min ?_ ?_
     · rintro _ ⟨j,hj,rfl⟩
       change D.bary (v j) i=0;rw [D.bary_vert]
       have hji : j ≠ i := fun h => hi (h ▸ hj)
       simp [hji]
     · intro y hy z hz a b _ _ hab
       change D.bary (a•y+b•z) i=0
       rw [D.bary_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
       have hy0 : D.lin i y+D.const i=0 := by simpa [D.bary_eq] using hy
       have hz0 : D.lin i z+D.const i=0 := by simpa [D.bary_eq] using hz
       calc a*D.lin i y+b*D.lin i z+D.const i
          =a*D.lin i y+b*D.lin i z+(a+b)*D.const i := by rw [hab,one_mul]
         _=a*(D.lin i y+D.const i)+b*(D.lin i z+D.const i) := by ring
         _=0 := by rw [hy0,hz0];ring
   exact hsub hx
 · rintro ⟨hxP,hzero⟩
   have hnn := (mem_convexHull_iff_bary D x).mp hxP
   have hsumI : ∑ i ∈ I,D.bary x i=1 := by
     rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi)];exact D.bary_sum x
   have hreprI : ∑ i ∈ I,D.bary x i•v i=x := by
     rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hzero i hi,zero_smul])]
     exact D.bary_repr x
   have hcm := (convex_convexHull ℝ (v '' (I : Set (Fin 4)))).sum_mem (t := I)
     (w := fun i => D.bary x i) (z := v) (fun i _ => hnn i) hsumI
     (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
   rwa [hreprI] at hcm
private lemma isExposed_face {v : Fin 4 -> E3} (D : SimplexData v) {I : Finset (Fin 4)}
   (hI : I.Nonempty) : IsExposed ℝ (convexHull ℝ (Set.range v)) (face D I) := by
 intro _
 let L : E3 →L[ℝ] ℝ := ∑ i ∈ I,D.lin i
 let C : ℝ := ∑ i ∈ I,D.const i
 have hLC : ∀ x : E3,L x+C=∑ i ∈ I,D.bary x i := fun x => by
   simp only [L,C,FunLike.coe_sum,Finset.sum_apply,← Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun i _ => (D.bary_eq x i).symm
 have hL_le : ∀ x ∈ convexHull ℝ (Set.range v),L x <= 1 - C := fun x hx => by
   have hnn := (mem_convexHull_iff_bary D x).mp hx
   have hsub : ∑ i ∈ I,D.bary x i <= ∑ i : Fin 4,D.bary x i := Finset.sum_le_univ_sum_of_nonneg hnn
   rw [D.bary_sum] at hsub;linarith [hLC x]
 obtain ⟨i0,hi0⟩ := hI
 have hLi0 : L (v i0)=1 - C := by
   have h := hLC (v i0)
   have hsum : ∑ i ∈ I,D.bary (v i0) i=1 := by
     rw [Finset.sum_eq_single i0]
     · rw [D.bary_vert];simp
     · intro b _ hbi;rw [D.bary_vert];simp [hbi.symm]
     · intro hnot;exact absurd hi0 hnot
   linarith
 refine ⟨L,?_⟩
 ext x;simp only [Set.mem_ofPred_eq,face]
 constructor
 · rintro ⟨hx,hzero⟩
   refine ⟨hx,fun y hy => ?_⟩
   have hsum : ∑ i ∈ I,D.bary x i=∑ i : Fin 4,D.bary x i :=
     Finset.sum_subset (Finset.subset_univ I) fun i _ hi => hzero i hi
   rw [D.bary_sum] at hsum
   have hLx : L x=1 - C := by linarith [hLC x]
   rw [hLx];exact hL_le y hy
 · rintro ⟨hx,hmax⟩
   refine ⟨hx,fun i hi => ?_⟩
   have hLx : L x=1 - C := le_antisymm (hL_le x hx) (by
     rw [← hLi0];exact hmax (v i0) (subset_convexHull ℝ _ ⟨i0,rfl⟩))
   have hnn := (mem_convexHull_iff_bary D x).mp hx
   have hsumI : ∑ j ∈ I,D.bary x j=1 := by linarith [hLC x]
   have hsum_compl : ∑ j ∈ Iᶜ,D.bary x j=0 := by
     have htot := Finset.sum_add_sum_compl I (fun j => D.bary x j)
     rw [D.bary_sum,hsumI] at htot;linarith
   exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hsum_compl i (Finset.mem_compl.mpr hi)
private lemma mem_face_vert {v : Fin 4 -> E3} (D : SimplexData v) {I : Finset (Fin 4)}
   {i : Fin 4} (hi : i ∈ I) : v i ∈ face D I := by
 refine ⟨subset_convexHull ℝ _ ⟨i,rfl⟩,fun j hj => ?_⟩
 rw [D.bary_vert];simp [show i ≠ j from fun h => hj (h ▸ hi)]
private lemma face_nonempty {v : Fin 4 -> E3} (D : SimplexData v) {I : Finset (Fin 4)}
   (hI : I.Nonempty) : (face D I).Nonempty := by obtain ⟨i,hi⟩ := hI;exact ⟨v i,mem_face_vert D hi⟩
private lemma finrank_vectorSpan_face {v : Fin 4 -> E3} (haff : AffineIndependent ℝ v)
   (D : SimplexData v) {I : Finset (Fin 4)} (hI : I.Nonempty) :
   Module.finrank ℝ (vectorSpan ℝ (face D I))=I.card - 1 := by
 obtain ⟨i0,hi0⟩ := hI
 let J : Finset (Fin 4) := I.erase i0
 let f : J -> E3 := fun j => v j.1 - v i0
 have hli : LinearIndependent ℝ f := by
   have h := (affineIndependent_iff_linearIndependent_vsub ℝ v i0).mp haff
   exact h.comp (fun j : J => ⟨j.1,(Finset.mem_erase.mp j.2).1⟩) fun a b hab =>
     Subtype.ext (by simpa using congrArg Subtype.val hab)
 have hspan_eq : vectorSpan ℝ (face D I)=Submodule.span ℝ (Set.range f) := by
   apply le_antisymm
   · rw [vectorSpan_def,Submodule.span_le]
     rintro _ ⟨x,hx,y,hy,rfl⟩;change x -ᵥ y ∈ Submodule.span ℝ (Set.range f);rw [vsub_eq_sub]
     have hdecomp : ∀ z ∈ face D I,z - v i0 ∈ Submodule.span ℝ (Set.range f) := fun z hz => by
       have hsumI : ∑ i ∈ I,D.bary z i=1 := by
         rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hz.2 i hi)];exact D.bary_sum z
       have hreprI : ∑ i ∈ I,D.bary z i•v i=z := by
         rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hz.2 i hi,zero_smul])]
         exact D.bary_repr z
       have hdiff : z - v i0=∑ i ∈ J,D.bary z i•(v i - v i0) := by
         have h1 : z - v i0=∑ i ∈ I,D.bary z i•(v i - v i0) := by
           simp only [smul_sub,Finset.sum_sub_distrib,hreprI,← Finset.sum_smul,hsumI,one_smul]
         rw [h1,← Finset.add_sum_erase _ _ hi0,sub_self,smul_zero,zero_add]
       rw [hdiff]
       exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
     have : x - y=(x - v i0) - (y - v i0) := by abel
     rw [this];exact Submodule.sub_mem _ (hdecomp x hx) (hdecomp y hy)
   · rw [Submodule.span_le]
     rintro _ ⟨⟨j,hj⟩,rfl⟩;rw [SetLike.mem_coe]
     exact vsub_mem_vectorSpan ℝ (mem_face_vert D (Finset.mem_of_mem_erase hj)) (mem_face_vert D hi0)
 rw [hspan_eq,finrank_span_eq_card hli,Fintype.card_coe,Finset.card_erase_of_mem hi0]
private lemma face_injective {v : Fin 4 -> E3} (D : SimplexData v) : Function.Injective (face D) := by
 intro I J hIJ;ext i;constructor
 · intro hi;have hv : v i ∈ face D J := hIJ ▸ mem_face_vert D hi
   by_contra hnot;have h0 := hv.2 i hnot;rw [D.bary_vert] at h0;simp at h0
 · intro hi;have hv : v i ∈ face D I := hIJ.symm ▸ mem_face_vert D hi
   by_contra hnot;have h0 := hv.2 i hnot;rw [D.bary_vert] at h0;simp at h0
private lemma face_inter {v : Fin 4 -> E3} (D : SimplexData v) (I J : Finset (Fin 4)) :
   face D I ∩ face D J=face D (I ∩ J) := by
 ext x;simp only [Set.mem_inter_iff,face,Set.mem_ofPred_eq,Finset.mem_inter,not_and_or]
 constructor
 · rintro ⟨⟨hx,hI⟩,⟨_,hJ⟩⟩;exact ⟨hx,fun i hi => hi.elim (hI i) (hJ i)⟩
 · rintro ⟨hx,hIJ⟩;exact ⟨⟨hx,fun i hi => hIJ i (Or.inl hi)⟩,⟨hx,fun i hi => hIJ i (Or.inr hi)⟩⟩
private lemma bary_pos_of_mem_intrinsicInterior_facet {v : Fin 4 -> E3} (D : SimplexData v)
   (k : Fin 4) {x : E3} (hx : x ∈ intrinsicInterior ℝ (face D ({k}ᶜ))) :
   ∀ i : Fin 4,i ≠ k -> 0 < D.bary x i := by
 have hx_face : x ∈ face D ({k}ᶜ) := intrinsicInterior_subset hx
 have hx_nn := (mem_convexHull_iff_bary D x).mp hx_face.1
 intro i hik
 rcases lt_or_eq_of_le (hx_nn i) with hpos | hzero
 · exact hpos
 · exfalso
   obtain ⟨j,hjk,hji⟩ : ∃ j : Fin 4,j ≠ k /\ j ≠ i := by
     have hne : ({k,i}ᶜ : Finset (Fin 4)).Nonempty := Finset.card_pos.mp (by
       have h1 := Finset.card_compl ({k,i} : Finset (Fin 4))
       have h2 : ({k,i} : Finset (Fin 4)).card <= 2 := Finset.card_le_two
       simp only [Fintype.card_fin] at h1;omega)
     obtain ⟨j,hj⟩ := hne
     simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
     exact ⟨j,hj.1,hj.2⟩
   rw [mem_intrinsicInterior] at hx
   rcases hx with ⟨y,hy_int,hy_eq⟩
   let S := affineSpan ℝ (face D ({k}ᶜ))
   obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
   let d : E3 := v j - v i
   let t : ℝ := ε / (2*(‖d‖+1))
   have ht_pos : 0 < t := div_pos hε (by positivity)
   have hmem_S : x+t•d ∈ S := by
     have hvj : v j ∈ S := subset_affineSpan ℝ _ (mem_face_vert D (by simp [hjk]))
     have hvi : v i ∈ S := subset_affineSpan ℝ _ (mem_face_vert D (by simp [hik]))
     have hd_dir : d ∈ S.direction := by
       dsimp only [d];rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction hvj hvi
     have : t•d +ᵥ x ∈ S := AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hd_dir) (hy_eq ▸ y.2)
     rwa [vadd_eq_add,add_comm] at this
   let z : S := ⟨x+t•d,hmem_S⟩
   have hz_ball : z ∈ Metric.ball y ε := by
     rw [Metric.mem_ball,Subtype.dist_eq,hy_eq,dist_eq_norm,add_sub_cancel_left,
       norm_smul,Real.norm_of_nonneg ht_pos.le]
     dsimp only [t];rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];nlinarith [norm_nonneg d]
   have hz_nn := (mem_convexHull_iff_bary D (z : E3)).mp (hball hz_ball).1 i
   have hbary_z : D.bary (x+t•d) i=-t := by
     rw [D.bary_eq,map_add,map_smul,smul_eq_mul]
     have hxi : D.lin i x+D.const i=0 := by rw [← D.bary_eq,← hzero]
     have hvi : D.lin i (v i)+D.const i=1 := by rw [← D.bary_eq,D.bary_vert];simp
     have hvj : D.lin i (v j)+D.const i=0 := by rw [← D.bary_eq,D.bary_vert];simp [hji]
     have hld : D.lin i d=-1 := by dsimp only [d];rw [map_sub];linarith
     rw [hld];linarith
   change 0 <= D.bary (x+t•d) i at hz_nn;linarith
private lemma unfold_card_four {S : Finset E3} (hcard : S.card=4)
   (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty) :
   HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
 classical
 let eS : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
 let v : Fin 4 -> E3 := fun i => (eS i).1
 have hrange : Set.range v=(S : Set E3) := by
   ext x;constructor
   · rintro ⟨i,rfl⟩;exact (eS i).2
   · intro hx;exact ⟨eS.symm ⟨x,hx⟩,by simp [v]⟩
 rw [← hrange] at hint ⊢
 let P : Set E3 := convexHull ℝ (Set.range v)
 have haff : AffineIndependent ℝ v := affineIndependent_of_card_four_interior hint
 let D : SimplexData v := mkSimplexData haff
 let F : Fin 4 -> Set E3 := fun k => face D ({k}ᶜ)
 let E_edge : Fin 4 -> Fin 4 -> Set E3 := fun i j => face D {i,j}
 have hF_inj : Function.Injective F := fun i j hij =>
   Finset.singleton_injective (compl_injective (face_injective D hij))
 have hF_mem : ∀ k : Fin 4,F k ∈ faces P 2 := fun k => by
   have hne : ({k}ᶜ : Finset (Fin 4)).Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl];simp)
   refine ⟨isExposed_face D hne,face_nonempty D hne,?_⟩
   rw [finrank_vectorSpan_face haff D hne,Finset.card_compl];simp
 have hE_mem : ∀ {i j : Fin 4},i ≠ j -> E_edge i j ∈ faces P 1 := fun {i j} hij => by
   have hne : ({i,j} : Finset (Fin 4)).Nonempty := ⟨i,by simp⟩
   refine ⟨isExposed_face D hne,face_nonempty D hne,?_⟩
   rw [finrank_vectorSpan_face haff D hne,Finset.card_pair hij]
 have hfaces2_eq : ∀ G ∈ faces P 2,∃ k : Fin 4,G=F k := by
   rintro G ⟨hexp,hne,hdim⟩
   obtain ⟨I,hIne,rfl⟩ := face_eq_of_isExposed D hexp hne
   rw [finrank_vectorSpan_face haff D hIne] at hdim
   have hIcard : I.card=3 := by have := Finset.card_pos.mpr hIne;omega
   have hc_card : Iᶜ.card=1 := by have := Finset.card_compl I;simp at this;omega
   obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc_card
   exact ⟨k,by rw [show I={k}ᶜ from by rw [← compl_compl I,hk]]⟩
 have hF_inter : ∀ {i j : Fin 4},i ≠ j -> F i ∩ F j=face D ({i,j}ᶜ) := fun {i j} _ => by
   dsimp only [F];rw [face_inter];congr 1;ext m;simp
 let U : Set (Set E3) := {E_edge 0 1,E_edge 1 2,E_edge 2 0}
 have hU_sub : U ⊆ faces P 1 := by
   rintro _ (rfl | rfl | rfl) <;> exact hE_mem (by decide)
 have hF32 : F 3 ∩ F 2=E_edge 0 1 := by rw [hF_inter (by decide)];exact congrArg (face D) (by decide)
 have hF30 : F 3 ∩ F 0=E_edge 1 2 := by rw [hF_inter (by decide)];exact congrArg (face D) (by decide)
 have hF31 : F 3 ∩ F 1=E_edge 2 0 := by rw [hF_inter (by decide)];exact congrArg (face D) (by decide)
 have hmemU_iff : ∀ a b : Fin 4,F a ∩ F b ∈ U ↔ (a=3 /\ b ≠ 3) \/ (b=3 /\ a ≠ 3) := by
   intro a b
   by_cases hab : a=b
   · subst hab
     have hnot : F a ∩ F a ∉ U := by
       rw [Set.inter_self];intro hm;have h1 := (hU_sub hm).2.2;have h2 := (hF_mem a).2.2;omega
     exact ⟨fun h => absurd h hnot,fun h => by rcases h with ⟨h3,hne⟩ | ⟨h3,hne⟩ <;> exact absurd h3 hne⟩
   · rw [hF_inter hab]
     have hiff : face D ({a,b}ᶜ) ∈ U ↔
         ({a,b}ᶜ : Finset (Fin 4))={0,1} \/ ({a,b}ᶜ : Finset (Fin 4))={1,2} ∨
         ({a,b}ᶜ : Finset (Fin 4))={2,0} := by
       simp only [U,E_edge,Set.mem_insert_iff,Set.mem_singleton_iff,(face_injective D).eq_iff]
     rw [hiff]
     fin_cases a <;> fin_cases b <;> simp_all <;> decide
 have hv10 : v 1 ≠ v 0 := haff.injective.ne (by decide)
 have hv21 : v 2 ≠ v 1 := haff.injective.ne (by decide)
 have hv02 : v 0 ≠ v 2 := haff.injective.ne (by decide)
 have hv30 : v 3 ≠ v 0 := haff.injective.ne (by decide)
 have hv31 : v 3 ≠ v 1 := haff.injective.ne (by decide)
 have hv32 : v 3 ≠ v 2 := haff.injective.ne (by decide)
 have hnoncol : ∀ i j k : Fin 4,i ≠ j -> i ≠ k -> j ≠ k →
     (v k - v i) - inner ℝ (v k - v i) (‖v j - v i‖⁻¹•(v j - v i)) •
       (‖v j - v i‖⁻¹•(v j - v i)) ≠ 0 := by
   intro i j k hij hik hjk
   refine noncollinear_of_li2 ?_
   have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v i).mp haff
   let e : Fin 2 -> {x : Fin 4 // x ≠ i} := ![⟨j,hij.symm⟩,⟨k,hik.symm⟩]
   have hcomp := hli.comp e (by intro a b h;fin_cases a <;> fin_cases b <;> simp [e,hjk,hjk.symm] at h ⊢)
   have hf : (fun x : {x : Fin 4 // x ≠ i} => v x -ᵥ v i) ∘ e=![v j - v i,v k - v i] := by
     ext m;fin_cases m <;> simp [e,vsub_eq_sub]
   rwa [hf] at hcomp
 let a2 : E2 := 0
 let b2 : E2 := WithLp.toLp 2 ![‖v 1 - v 0‖,0]
 let n0 : E2 := WithLp.toLp 2 ![0,1]
 have hb2_norm : ‖b2 - a2‖=‖v 1 - v 0‖ := by
   rw [sub_zero];have hsq : ‖b2‖^2=‖v 1 - v 0‖^2 := by rw [norm_sq_e2];simp [b2]
   nlinarith [norm_nonneg b2,norm_nonneg (v 1 - v 0)]
 have hn0_norm : ‖n0‖=1 := by
   have hsq : ‖n0‖^2=1 := by rw [norm_sq_e2];simp [n0]
   nlinarith [norm_nonneg n0]
 have hn0_orth : inner ℝ (‖b2 - a2‖⁻¹•(b2 - a2)) n0=0 := by
   rw [inner_smul_left,inner_e2];simp [a2,b2,n0]
 let φ3 : E3 -> E2 := frameMap (v 0) (v 1) (v 2) a2 b2 n0
 obtain ⟨hφ3_0,hφ3_1,hφ3_2n,hφ3_isom,hφ3_aff⟩ :=
   frameMap_props hv10 (hnoncol 0 1 2 (by decide) (by decide) (by decide)) hb2_norm hn0_norm hn0_orth
 change φ3 (v 0)=a2 at hφ3_0;change φ3 (v 1)=b2 at hφ3_1
 let c2 : E2 := φ3 (v 2)
 have hba_ne : b2 ≠ a2 := fun h => hv10 (sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hb2_norm,h,sub_self,norm_zero])))
 have hdet01 : det2 (b2 - a2) (c2 - a2) ≠ 0 := by
   have hc2_y : 0 < c2 1 := by
     have : inner ℝ (c2 - a2) n0=c2 1 := by rw [inner_e2];simp [a2,n0]
     linarith [hφ3_2n]
   have hpos : 0 < ‖v 1 - v 0‖ := norm_pos_iff.mpr (snz hv10)
   have : det2 (b2 - a2) (c2 - a2)=‖v 1 - v 0‖*c2 1 := by unfold det2;simp [a2,b2]
   rw [this];exact (mul_pos hpos hc2_y).ne'
 have hdet12 : det2 (c2 - b2) (a2 - b2) ≠ 0 := by
   have : det2 (c2 - b2) (a2 - b2)=det2 (b2 - a2) (c2 - a2) := by unfold det2;simp;ring
   rwa [this]
 have hdet20 : det2 (a2 - c2) (b2 - c2) ≠ 0 := by
   have : det2 (a2 - c2) (b2 - c2)=det2 (b2 - a2) (c2 - a2) := by unfold det2;simp;ring
   rwa [this]
 have hdist_ab : dist b2 a2=dist (v 1) (v 0) := by simp only [dist_eq_norm,hb2_norm]
 have hdist_bc : dist c2 b2=dist (v 2) (v 1) := by
   rw [← hφ3_1];exact hφ3_isom (v 2) (v 1) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hdist_ca : dist a2 c2=dist (v 0) (v 2) := by
   rw [← hφ3_0];exact hφ3_isom (v 0) (v 2) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hcb_ne : c2 ≠ b2 := fun h => hv21 (dist_eq_zero.mp (by rw [← hdist_bc,h,dist_self]))
 have hac_ne : a2 ≠ c2 := fun h => hv02 (dist_eq_zero.mp (by rw [← hdist_ca,h,dist_self]))
 let n2 := outwardNormal a2 b2 c2
 let n0' := outwardNormal b2 c2 a2
 let n1 := outwardNormal c2 a2 b2
 obtain ⟨hn2_norm,hn2_orth,_⟩ := outwardNormal_props hba_ne hdet01
 obtain ⟨hn0'_norm,hn0'_orth,_⟩ := outwardNormal_props hcb_ne hdet12
 obtain ⟨hn1_norm,hn1_orth,_⟩ := outwardNormal_props hac_ne hdet20
 let φ2 : E3 -> E2 := frameMap (v 0) (v 1) (v 3) a2 b2 n2
 let φ0 : E3 -> E2 := frameMap (v 1) (v 2) (v 3) b2 c2 n0'
 let φ1 : E3 -> E2 := frameMap (v 2) (v 0) (v 3) c2 a2 n1
 obtain ⟨hφ2_0,hφ2_1,hφ2_3n,hφ2_isom,hφ2_aff⟩ :=
   frameMap_props hv10 (hnoncol 0 1 3 (by decide) (by decide) (by decide))
     (by simpa [dist_eq_norm] using hdist_ab) hn2_norm hn2_orth
 change φ2 (v 0)=a2 at hφ2_0;change φ2 (v 1)=b2 at hφ2_1
 obtain ⟨hφ0_1,hφ0_2,hφ0_3n,hφ0_isom,hφ0_aff⟩ :=
   frameMap_props hv21 (hnoncol 1 2 3 (by decide) (by decide) (by decide))
     (by simpa [dist_eq_norm] using hdist_bc) hn0'_norm hn0'_orth
 change φ0 (v 1)=b2 at hφ0_1;change φ0 (v 2)=c2 at hφ0_2
 obtain ⟨hφ1_2,hφ1_0,hφ1_3n,hφ1_isom,hφ1_aff⟩ :=
   frameMap_props hv02 (hnoncol 2 0 3 (by decide) (by decide) (by decide))
     (by simpa [dist_eq_norm] using hdist_ca) hn1_norm hn1_orth
 change φ1 (v 2)=c2 at hφ1_2;change φ1 (v 0)=a2 at hφ1_0
 let φ : Set E3 -> E3 -> E2 := fun G =>
   if G=F 3 then φ3 else if G=F 2 then φ2 else if G=F 0 then φ0 else φ1
 have hφ_eq3 : φ (F 3)=φ3 := if_pos rfl
 have hφ_eq2 : φ (F 2)=φ2 := by simp only [φ,if_neg (hF_inj.ne (by decide : (2 : Fin 4) ≠ 3)),ite_true]
 have hφ_eq0 : φ (F 0)=φ0 := by
   simp only [φ,if_neg (hF_inj.ne (by decide : (0 : Fin 4) ≠ 3)),
     if_neg (hF_inj.ne (by decide : (0 : Fin 4) ≠ 2)),ite_true]
 have hφ_eq1 : φ (F 1)=φ1 := by
   simp only [φ,if_neg (hF_inj.ne (by decide : (1 : Fin 4) ≠ 3)),
     if_neg (hF_inj.ne (by decide : (1 : Fin 4) ≠ 2)),if_neg (hF_inj.ne (by decide : (1 : Fin 4) ≠ 0))]
 have hsum_triple : ∀ {m i j k : Fin 4} {G : Type} [AddCommMonoid G] (g : Fin 4 -> G),
     ({m}ᶜ : Finset (Fin 4))={i,j,k} -> i ≠ j -> i ≠ k -> j ≠ k -> g m=0 →
     g i+g j+g k=∑ a : Fin 4,g a := by
   intro m i j k G _ g hset hij hik hjk hgm
   have h1 : ∑ a : Fin 4,g a=∑ a ∈ ({m}ᶜ : Finset (Fin 4)),g a := by
     symm;exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
       have ham : a=m := by simpa using ha
       rw [ham,hgm]
   rw [h1,hset,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk]),
     Finset.sum_singleton,add_assoc]
 have hface_sub_span : ∀ {i j k m : Fin 4},
     ({m}ᶜ : Finset (Fin 4))={i,j,k} -> i ≠ j -> i ≠ k -> j ≠ k →
     F m ⊆ affineSpan ℝ ({v i,v j,v k} : Set E3) := by
   intro i j k m hset hij hik hjk x hx
   have hxm : D.bary x m=0 := hx.2 m (by simp)
   have hsum : D.bary x i+D.bary x j+D.bary x k=1 :=
     (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a) hset hij hik hjk hxm).trans (D.bary_sum x)
   have hrepr : D.bary x i•v i+D.bary x j•v j+D.bary x k•v k=x :=
     (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a•v a) hset hij hik hjk (by rw [hxm,zero_smul])).trans (D.bary_repr x)
   have hvi : v i ∈ affineSpan ℝ ({v i,v j,v k} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hdir1 : v j - v i ∈ (affineSpan ℝ ({v i,v j,v k} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hvi
   have hdir2 : v k - v i ∈ (affineSpan ℝ ({v i,v j,v k} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hvi
   have hx_eq : (D.bary x j•(v j - v i)+D.bary x k•(v k - v i)) +ᵥ v i=x := by
     calc (D.bary x j•(v j - v i)+D.bary x k•(v k - v i)) +ᵥ v i
        =D.bary x j•(v j - v i)+D.bary x k•(v k - v i)+(D.bary x i+D.bary x j+D.bary x k)•v i := by
           rw [vadd_eq_add,hsum,one_smul]
       _=D.bary x i•v i+D.bary x j•v j+D.bary x k•v k := by rw [smul_sub,smul_sub,add_smul,add_smul];abel
       _=x := hrepr
   rw [← hx_eq]
   exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ _ hdir1) (Submodule.smul_mem _ _ hdir2)) hvi
 have hedge_param : ∀ {i j : Fin 4},i ≠ j -> ∀ x ∈ E_edge i j,∃ t : ℝ,x=(1 - t)•v i+t•v j := by
   intro i j hij x hx
   refine ⟨D.bary x j,?_⟩
   have hsum : D.bary x i+D.bary x j=1 := by
     have h1 : ∑ a ∈ ({i,j} : Finset (Fin 4)),D.bary x a=∑ a : Fin 4,D.bary x a :=
       Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hx.2 a ha
     rw [Finset.sum_pair hij,D.bary_sum] at h1;exact h1
   have hrepr : D.bary x i•v i+D.bary x j•v j=x := by
     have h1 : ∑ a ∈ ({i,j} : Finset (Fin 4)),D.bary x a•v a=∑ a : Fin 4,D.bary x a•v a :=
       Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by rw [hx.2 a ha,zero_smul]
     rw [Finset.sum_pair hij,D.bary_repr] at h1;exact h1
   rw [show D.bary x i=1 - D.bary x j by linarith] at hrepr;exact hrepr.symm
 have hint_img : ∀ (m i j k : Fin 4),({m}ᶜ : Finset (Fin 4))={i,j,k} -> i ≠ j -> i ≠ k -> j ≠ k →
     ∀ (ψ : E3 -> E2),
       (∀ a b c : ℝ,a+b+c=1 -> ψ (a•v i+b•v j+c•v k)=a•ψ (v i)+b•ψ (v j)+c•ψ (v k)) →
       ∀ y ∈ ψ '' intrinsicInterior ℝ (F m),
         ∃ a b c : ℝ,0 < a /\ 0 < b /\ 0 < c /\ a+b+c=1 ∧
           y=a•ψ (v i)+b•ψ (v j)+c•ψ (v k) := by
   rintro m i j k hset hij hik hjk ψ hψ_aff y ⟨x,hx,rfl⟩
   have hpos := bary_pos_of_mem_intrinsicInterior_facet D m hx
   have hxm : D.bary x m=0 := (intrinsicInterior_subset hx).2 m (by simp)
   have hsum := (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a) hset hij hik hjk hxm).trans (D.bary_sum x)
   have hrepr := (hsum_triple (m := m) (i := i) (j := j) (k := k) (fun a => D.bary x a•v a) hset hij hik hjk (by rw [hxm,zero_smul])).trans (D.bary_repr x)
   have him : i ≠ m := by have : i ∈ ({m}ᶜ : Finset (Fin 4)) := by rw [hset];simp
                          simpa using this
   have hjm : j ≠ m := by have : j ∈ ({m}ᶜ : Finset (Fin 4)) := by rw [hset];simp
                          simpa using this
   have hkm : k ≠ m := by have : k ∈ ({m}ᶜ : Finset (Fin 4)) := by rw [hset];simp
                          simpa using this
   refine ⟨D.bary x i,D.bary x j,D.bary x k,hpos i him,hpos j hjm,hpos k hkm,hsum,?_⟩
   rw [← hψ_aff _ _ _ hsum,hrepr]
 refine ⟨U,φ,hU_sub,?_,?_,?_,?_⟩
 · let eF : Fin 4 ≃ faces P 2 :=
     Equiv.ofBijective (fun k => ⟨F k,hF_mem k⟩)
       ⟨fun i j h => hF_inj (congrArg Subtype.val h),fun ⟨G,hG⟩ => by obtain ⟨k,rfl⟩ := hfaces2_eq G hG;exact ⟨k,rfl⟩⟩
   let iso : SimpleGraph.Iso
       (SimpleGraph.fromRel (fun a b : Fin 4 => (a=3 /\ b ≠ 3) \/ (b=3 /\ a ≠ 3)))
       (SimpleGraph.fromRel (fun G H : faces P 2 => (G : Set E3) ∩ H ∈ U)) := {
     toEquiv := eF
     map_rel_iff' := fun {a b} => by
       rw [SimpleGraph.fromRel_adj,SimpleGraph.fromRel_adj,eF.injective.ne_iff]
       change (a ≠ b /\ (F a ∩ F b ∈ U \/ F b ∩ F a ∈ U)) ↔ _
       rw [hmemU_iff a b,hmemU_iff b a] }
   exact iso.isTree_iff.mp (star_graph_isTree_fin 3)
 · intro G hG x hx y hy
   obtain ⟨k,rfl⟩ := hfaces2_eq G hG
   match k with
   | 0 => rw [hφ_eq0];exact hφ0_isom x y (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx) (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
   | 1 => rw [hφ_eq1];exact hφ1_isom x y (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx) (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
   | 2 => rw [hφ_eq2];exact hφ2_isom x y (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx) (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
   | 3 => rw [hφ_eq3];exact hφ3_isom x y (hface_sub_span (by decide) (by decide) (by decide) (by decide) hx) (hface_sub_span (by decide) (by decide) (by decide) (by decide) hy)
 · intro G hG H hH hGH x hx
   obtain ⟨a,rfl⟩ := hfaces2_eq G hG;obtain ⟨b,rfl⟩ := hfaces2_eq H hH
   have hglue3 : ∀ k : Fin 4,k ≠ 3 -> ∀ z ∈ F 3 ∩ F k,φ (F 3) z=φ (F k) z := fun k hk z hz => by
     match k with
     | 0 =>
       rw [hφ_eq3,hφ_eq0];rw [hF30] at hz;obtain ⟨t,rfl⟩ := hedge_param (by decide) z hz
       rw [show φ3 _=(1 - t)•φ3 (v 1)+t•φ3 (v 2) from frameMap_aff_linear _ _ _,
         show φ0 _=(1 - t)•φ0 (v 1)+t•φ0 (v 2) from frameMap_aff_linear _ _ _,
         hφ3_1,hφ0_1,hφ0_2]
     | 1 =>
       rw [hφ_eq3,hφ_eq1];rw [hF31] at hz;obtain ⟨t,rfl⟩ := hedge_param (by decide) z hz
       rw [show φ3 _=(1 - t)•φ3 (v 2)+t•φ3 (v 0) from frameMap_aff_linear _ _ _,
         show φ1 _=(1 - t)•φ1 (v 2)+t•φ1 (v 0) from frameMap_aff_linear _ _ _,
         hφ3_0,hφ1_2,hφ1_0]
     | 2 =>
       rw [hφ_eq3,hφ_eq2];rw [hF32] at hz;exact frameMap_eq_on_edge hv10 (hedge_param (by decide) z hz)
     | 3 => exact absurd rfl hk
   rcases (hmemU_iff a b).mp hGH with ⟨rfl,hb3⟩ | ⟨rfl,ha3⟩
   · exact hglue3 b hb3 x hx
   · exact (hglue3 a ha3 x ⟨hx.2,hx.1⟩).symm
 · let d2 := φ2 (v 3);let d0 := φ0 (v 3);let d1 := φ1 (v 3)
   have hdisj_32 : Disjoint (φ3 '' intrinsicInterior ℝ (F 3)) (φ2 '' intrinsicInterior ℝ (F 2)) := by
     rw [Set.disjoint_left];intro y hy3 hy2
     have h3 := hint_img 3 0 1 2 (by decide) (by decide) (by decide) (by decide) φ3 hφ3_aff y hy3
     have h2 := hint_img 2 0 1 3 (by decide) (by decide) (by decide) (by decide) φ2 hφ2_aff y hy2
     rw [hφ3_0,hφ3_1] at h3;rw [hφ2_0,hφ2_1] at h2
     exact open_triangle_disjoint_base_flap hba_ne hdet01 hφ2_3n y y h3 h2 rfl
   have hdisj_30 : Disjoint (φ3 '' intrinsicInterior ℝ (F 3)) (φ0 '' intrinsicInterior ℝ (F 0)) := by
     rw [Set.disjoint_left];intro y hy3 hy0
     have h3' := hint_img 3 0 1 2 (by decide) (by decide) (by decide) (by decide) φ3 hφ3_aff y hy3
     have h3 : ∃ a b c : ℝ,0 < a /\ 0 < b /\ 0 < c /\ a+b+c=1 /\ y=a•b2+b•c2+c•a2 := by
       rcases h3' with ⟨a,b,c,ha,hb,hc,habc,rfl⟩
       exact ⟨b,c,a,hb,hc,ha,by linarith,by rw [hφ3_0,hφ3_1];abel⟩
     have h0' := hint_img 0 1 2 3 (by decide) (by decide) (by decide) (by decide) φ0 hφ0_aff y hy0
     rw [hφ0_1,hφ0_2] at h0'
     exact open_triangle_disjoint_base_flap hcb_ne hdet12 hφ0_3n y y h3 h0' rfl
   have hdisj_31 : Disjoint (φ3 '' intrinsicInterior ℝ (F 3)) (φ1 '' intrinsicInterior ℝ (F 1)) := by
     rw [Set.disjoint_left];intro y hy3 hy1
     have h3' := hint_img 3 0 1 2 (by decide) (by decide) (by decide) (by decide) φ3 hφ3_aff y hy3
     have h3 : ∃ a b c : ℝ,0 < a /\ 0 < b /\ 0 < c /\ a+b+c=1 /\ y=a•c2+b•a2+c•b2 := by
       rcases h3' with ⟨a,b,c,ha,hb,hc,habc,rfl⟩
       exact ⟨c,a,b,hc,ha,hb,by linarith,by rw [hφ3_0,hφ3_1];abel⟩
     have h1' := hint_img 1 2 0 3 (by decide) (by decide) (by decide) (by decide) φ1 hφ1_aff y hy1
     rw [hφ1_2,hφ1_0] at h1'
     exact open_triangle_disjoint_base_flap hac_ne hdet20 hφ1_3n y y h3 h1' rfl
   have hdist_d2_0 : dist d2 a2=dist (v 3) (v 0) := by
     rw [← hφ2_0];exact hφ2_isom (v 3) (v 0) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hdist_d2_1 : dist d2 b2=dist (v 3) (v 1) := by
     rw [← hφ2_1];exact hφ2_isom (v 3) (v 1) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hdist_d0_1 : dist d0 b2=dist (v 3) (v 1) := by
     rw [← hφ0_1];exact hφ0_isom (v 3) (v 1) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hdist_d0_2 : dist d0 c2=dist (v 3) (v 2) := by
     rw [← hφ0_2];exact hφ0_isom (v 3) (v 2) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hdist_d1_2 : dist d1 c2=dist (v 3) (v 2) := by
     rw [← hφ1_2];exact hφ1_isom (v 3) (v 2) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hdist_d1_0 : dist d1 a2=dist (v 3) (v 0) := by
     rw [← hφ1_0];exact hφ1_isom (v 3) (v 0) (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd2_a : d2 ≠ a2 := fun h => hv30 (dist_eq_zero.mp (by rw [← hdist_d2_0,h,dist_self]))
   have hd2_b : d2 ≠ b2 := fun h => hv31 (dist_eq_zero.mp (by rw [← hdist_d2_1,h,dist_self]))
   have hd0_b : d0 ≠ b2 := fun h => hv31 (dist_eq_zero.mp (by rw [← hdist_d0_1,h,dist_self]))
   have hd0_c : d0 ≠ c2 := fun h => hv32 (dist_eq_zero.mp (by rw [← hdist_d0_2,h,dist_self]))
   have hd1_c : d1 ≠ c2 := fun h => hv32 (dist_eq_zero.mp (by rw [← hdist_d1_2,h,dist_self]))
   have hd1_a : d1 ≠ a2 := fun h => hv30 (dist_eq_zero.mp (by rw [← hdist_d1_0,h,dist_self]))
   have hdisj_20 : Disjoint (φ2 '' intrinsicInterior ℝ (F 2)) (φ0 '' intrinsicInterior ℝ (F 0)) := by
     rw [Set.disjoint_left];intro y hy2 hy0
     have h2 := hint_img 2 0 1 3 (by decide) (by decide) (by decide) (by decide) φ2 hφ2_aff y hy2
     rw [hφ2_0,hφ2_1] at h2
     have h0' := hint_img 0 1 2 3 (by decide) (by decide) (by decide) (by decide) φ0 hφ0_aff y hy0
     have h0'' : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•c2+t'•b2+r'•d0 := by
       rcases h0' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩
       exact ⟨s',t',r',hs',ht',hr',by linarith,by rw [hφ0_1,hφ0_2];abel⟩
     have hsign1 : det2 (a2 - b2) (c2 - b2)*det2 (a2 - b2) (d2 - b2) < 0 := by
       have h := det2_mul_sign_of_outwardNormal hba_ne hdet01 hφ2_3n
       have he1 : det2 (a2 - b2) (c2 - b2)=-det2 (b2 - a2) (c2 - a2) := by unfold det2;simp;ring
       have he2 : det2 (a2 - b2) (d2 - b2)=-det2 (b2 - a2) (d2 - a2) := by unfold det2;simp;ring
       rw [he1,he2];linarith
     have hsign2 := det2_mul_sign_of_outwardNormal hcb_ne hdet12 hφ0_3n
     have hdet_b : det2 (a2 - b2) (c2 - b2) ≠ 0 := by
       have : det2 (a2 - b2) (c2 - b2)=-det2 (b2 - a2) (c2 - a2) := by unfold det2;simp;ring
       rw [this];exact neg_ne_zero.mpr hdet01
     exact open_triangle_disjoint_flaps
       (linearIndependent_unit_3 (snz hv10.symm) (snz hv21) (snz hv31)
         (linearIndependent_edges_at haff 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
       hv10.symm hv21 hv31 hba_ne.symm hcb_ne hd2_b hd0_b
       (by rw [dist_comm a2 b2,dist_comm (v 0) (v 1)];exact hdist_ab) hdist_bc hdist_ca
       hdist_d2_1 (by rw [dist_comm a2 d2,dist_comm (v 0) (v 3)];exact hdist_d2_0)
       hdist_d0_1 (by rw [dist_comm c2 d0,dist_comm (v 2) (v 3)];exact hdist_d0_2)
       hdet_b hsign1 hsign2 y y h2 h0'' rfl
   have hdisj_01 : Disjoint (φ0 '' intrinsicInterior ℝ (F 0)) (φ1 '' intrinsicInterior ℝ (F 1)) := by
     rw [Set.disjoint_left];intro y hy0 hy1
     have h0' := hint_img 0 1 2 3 (by decide) (by decide) (by decide) (by decide) φ0 hφ0_aff y hy0
     rw [hφ0_1,hφ0_2] at h0'
     have h1' := hint_img 1 2 0 3 (by decide) (by decide) (by decide) (by decide) φ1 hφ1_aff y hy1
     have h1'' : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•a2+t'•c2+r'•d1 := by
       rcases h1' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩
       exact ⟨s',t',r',hs',ht',hr',by linarith,by rw [hφ1_2,hφ1_0];abel⟩
     have hsign1 : det2 (b2 - c2) (a2 - c2)*det2 (b2 - c2) (d0 - c2) < 0 := by
       have h := det2_mul_sign_of_outwardNormal hcb_ne hdet12 hφ0_3n
       have he1 : det2 (b2 - c2) (a2 - c2)=-det2 (c2 - b2) (a2 - b2) := by unfold det2;simp;ring
       have he2 : det2 (b2 - c2) (d0 - c2)=-det2 (c2 - b2) (d0 - b2) := by unfold det2;simp;ring
       rw [he1,he2];linarith
     have hsign2 := det2_mul_sign_of_outwardNormal hac_ne hdet20 hφ1_3n
     have hdet_c : det2 (b2 - c2) (a2 - c2) ≠ 0 := by
       have : det2 (b2 - c2) (a2 - c2)=-det2 (c2 - b2) (a2 - b2) := by unfold det2;simp;ring
       rw [this];exact neg_ne_zero.mpr hdet12
     exact open_triangle_disjoint_flaps
       (linearIndependent_unit_3 (snz hv21.symm) (snz hv02) (snz hv32)
         (linearIndependent_edges_at haff 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
       hv21.symm hv02 hv32 hcb_ne.symm hac_ne hd0_c hd1_c
       (by rw [dist_comm b2 c2,dist_comm (v 1) (v 2)];exact hdist_bc) hdist_ca hdist_ab
       hdist_d0_2 (by rw [dist_comm b2 d0,dist_comm (v 1) (v 3)];exact hdist_d0_1)
       hdist_d1_2 (by rw [dist_comm a2 d1,dist_comm (v 0) (v 3)];exact hdist_d1_0)
       hdet_c hsign1 hsign2 y y h0' h1'' rfl
   have hdisj_12 : Disjoint (φ1 '' intrinsicInterior ℝ (F 1)) (φ2 '' intrinsicInterior ℝ (F 2)) := by
     rw [Set.disjoint_left];intro y hy1 hy2
     have h1' := hint_img 1 2 0 3 (by decide) (by decide) (by decide) (by decide) φ1 hφ1_aff y hy1
     rw [hφ1_2,hφ1_0] at h1'
     have h2' := hint_img 2 0 1 3 (by decide) (by decide) (by decide) (by decide) φ2 hφ2_aff y hy2
     have h2'' : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•b2+t'•a2+r'•d2 := by
       rcases h2' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩
       exact ⟨s',t',r',hs',ht',hr',by linarith,by rw [hφ2_0,hφ2_1];abel⟩
     have hsign1 : det2 (c2 - a2) (b2 - a2)*det2 (c2 - a2) (d1 - a2) < 0 := by
       have h := det2_mul_sign_of_outwardNormal hac_ne hdet20 hφ1_3n
       have he1 : det2 (c2 - a2) (b2 - a2)=-det2 (a2 - c2) (b2 - c2) := by unfold det2;simp;ring
       have he2 : det2 (c2 - a2) (d1 - a2)=-det2 (a2 - c2) (d1 - c2) := by unfold det2;simp;ring
       rw [he1,he2];linarith
     have hsign2 := det2_mul_sign_of_outwardNormal hba_ne hdet01 hφ2_3n
     have hdet_a : det2 (c2 - a2) (b2 - a2) ≠ 0 := by
       have : det2 (c2 - a2) (b2 - a2)=-det2 (a2 - c2) (b2 - c2) := by unfold det2;simp;ring
       rw [this];exact neg_ne_zero.mpr hdet20
     exact open_triangle_disjoint_flaps
       (linearIndependent_unit_3 (snz hv02.symm) (snz hv10) (snz hv30)
         (linearIndependent_edges_at haff 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
       hv02.symm hv10 hv30 hac_ne.symm hba_ne hd1_a hd2_a
       (by rw [dist_comm c2 a2,dist_comm (v 2) (v 0)];exact hdist_ca) hdist_ab hdist_bc
       hdist_d1_0 (by rw [dist_comm c2 d1,dist_comm (v 2) (v 3)];exact hdist_d1_2)
       hdist_d2_0 (by rw [dist_comm b2 d2,dist_comm (v 1) (v 3)];exact hdist_d2_1)
       hdet_a hsign1 hsign2 y y h1' h2'' rfl
   intro G hG H hH hGH
   obtain ⟨a,rfl⟩ := hfaces2_eq G hG;obtain ⟨b,rfl⟩ := hfaces2_eq H hH
   have hab : a ≠ b := fun h => hGH (congrArg F h)
   match a,b with
   | 0,0 => exact absurd rfl hab
   | 0,1 => rw [hφ_eq0,hφ_eq1];exact hdisj_01
   | 0,2 => rw [hφ_eq0,hφ_eq2];exact hdisj_20.symm
   | 0,3 => rw [hφ_eq0,hφ_eq3];exact hdisj_30.symm
   | 1,0 => rw [hφ_eq1,hφ_eq0];exact hdisj_01.symm
   | 1,1 => exact absurd rfl hab
   | 1,2 => rw [hφ_eq1,hφ_eq2];exact hdisj_12
   | 1,3 => rw [hφ_eq1,hφ_eq3];exact hdisj_31.symm
   | 2,0 => rw [hφ_eq2,hφ_eq0];exact hdisj_20
   | 2,1 => rw [hφ_eq2,hφ_eq1];exact hdisj_12.symm
   | 2,2 => exact absurd rfl hab
   | 2,3 => rw [hφ_eq2,hφ_eq3];exact hdisj_32.symm
   | 3,0 => rw [hφ_eq3,hφ_eq0];exact hdisj_30
   | 3,1 => rw [hφ_eq3,hφ_eq1];exact hdisj_31
   | 3,2 => rw [hφ_eq3,hφ_eq2];exact hdisj_32
   | 3,3 => exact absurd rfl hab
/- ## Part 3: Radon Classification of 5-Vertex Convex 3-Polytopes -/
private lemma classify_card_five {S : Finset E3} (hcard : S.card=5)
   (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty)
   (hirr : ∀ x ∈ S,x ∉ convexHull ℝ ((S : Set E3) \ {x})) :
   (∃ (v0_ v1_ v2_ v3_ v4_ : E3) (a b : ℝ),
     (S : Set E3)={v0_,v1_,v2_,v3_,v4_} ∧
     LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_] ∧
     0 < a /\ 0 < b /\ 1 < a+b ∧
     v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_)) ∨
   (∃ (a b c d e : E3) (l0_ l1_ l2_ s : ℝ),
     (S : Set E3)={a,b,c,d,e} ∧
     LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))] ∧
     0 < l0_ /\ 0 < l1_ /\ 0 < l2_ /\ l0_+l1_+l2_=1 /\ 0 < s ∧
     b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c)))) := by
 classical
 let eS : Fin 5 ≃ S := (S.equivFinOfCardEq hcard).symm
 let v : Fin 5 -> E3 := fun i => (eS i).1
 have hv_inj : Function.Injective v := fun i j hij => eS.injective (Subtype.ext hij)
 have hrange : Set.range v=(S : Set E3) := by
   ext x;constructor
   · rintro ⟨i,rfl⟩;exact (eS i).2
   · intro hx;exact ⟨eS.symm ⟨x,hx⟩,by simp [v]⟩
 let diff : Fin 4 -> E3 := fun i => v i.succ - v 0
 have hnotli : ¬ LinearIndependent ℝ diff := by
   intro hli
   have hle := hli.fintype_card_le_finrank
   simp [E3] at hle
 rw [Fintype.linearIndependent_iff] at hnotli
 push Not at hnotli
 obtain ⟨g,hg_sum,k0_,hk0⟩ := hnotli
 let c : Fin 5 -> ℝ := Fin.cases (-(∑ i : Fin 4,g i)) g
 have hc_sum : ∑ i : Fin 5,c i=0 := by
   rw [Fin.sum_univ_succ];simp [c]
 have hc_vec : ∑ i : Fin 5,c i•v i=0 := by
   rw [Fin.sum_univ_succ]
   simp only [c,Fin.cases_zero,Fin.cases_succ,neg_smul,Finset.sum_smul]
   have : -(∑ i : Fin 4,g i•v 0)+∑ i : Fin 4,g i•v i.succ =
       ∑ i : Fin 4,g i•(v i.succ - v 0) := by
     simp only [smul_sub,Finset.sum_sub_distrib];abel
   rw [this];exact hg_sum
 have hc_ne : ∃ i : Fin 5,c i ≠ 0 := ⟨k0_.succ,by simpa [c] using hk0⟩
 let Pset : Finset (Fin 5) := Finset.univ.filter (fun i => 0 < c i)
 let Nset : Finset (Fin 5) := Finset.univ.filter (fun i => c i < 0)
 have hdisj_PN : Disjoint Pset Nset := by
   rw [Finset.disjoint_left];intro i hiP hiN
   have h1 := (Finset.mem_filter.mp hiP).2;have h2 := (Finset.mem_filter.mp hiN).2;linarith
 have hsum_PN : ∑ i ∈ Pset,c i=∑ i ∈ Nset,(-c i) := by
   have htot : ∑ i : Fin 5,c i=(∑ i ∈ Pset,c i)+(∑ i ∈ Nset,c i) := by
     have hsub : Pset ∪ Nset ⊆ Finset.univ := Finset.subset_univ _
     rw [← Finset.sum_union hdisj_PN]
     symm
     refine Finset.sum_subset hsub fun i _ hi => ?_
     simp only [Pset,Nset,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hi
     linarith
   rw [hc_sum] at htot
   rw [Finset.sum_neg_distrib];linarith
 have hP_pos : 0 < ∑ i ∈ Pset,c i := by
   obtain ⟨i0,hi0⟩ := hc_ne
   rcases lt_or_gt_of_ne hi0 with hneg | hpos
   · rw [hsum_PN]
     exact Finset.sum_pos' (fun i hi => by linarith [(Finset.mem_filter.mp hi).2])
       ⟨i0,Finset.mem_filter.mpr ⟨Finset.mem_univ i0,hneg⟩,by linarith⟩
   · exact Finset.sum_pos' (fun i hi => (Finset.mem_filter.mp hi).2.le)
       ⟨i0,Finset.mem_filter.mpr ⟨Finset.mem_univ i0,hpos⟩,hpos⟩
 have hP_ge2 : 2 <= Pset.card := by
   by_contra hlt
   have hne : Pset.Nonempty := by
     by_contra hemp;rw [Finset.not_nonempty_iff_eq_empty] at hemp;rw [hemp] at hP_pos;simp at hP_pos
   have hcard1 : Pset.card=1 := by have := Finset.card_pos.mpr hne;omega
   obtain ⟨i0,hi0_eq⟩ := Finset.card_eq_one.mp hcard1
   have hci0_ : 0 < c i0 := by rw [hi0_eq] at hP_pos;simpa using hP_pos
   have hsumN : ∑ j ∈ Nset,(-c j)=c i0 := by rw [← hsum_PN,hi0_eq,Finset.sum_singleton]
   have hvec_eq : c i0•v i0=∑ j ∈ Nset,(-c j)•v j := by
     have htot : ∑ i : Fin 5,c i•v i=(∑ i ∈ Pset,c i•v i)+(∑ i ∈ Nset,c i•v i) := by
       rw [← Finset.sum_union hdisj_PN];symm
       refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
       simp only [Pset,Nset,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hi
       rw [show c i=0 by linarith,zero_smul]
     rw [hc_vec,hi0_eq,Finset.sum_singleton] at htot
     have hneg : ∑ j ∈ Nset,(-c j)•v j=-(∑ j ∈ Nset,c j•v j) := by
       simp only [neg_smul,Finset.sum_neg_distrib]
     rw [hneg];exact eq_neg_of_add_eq_zero_left htot.symm
   have hmem : v i0 ∈ convexHull ℝ ((S : Set E3) \ {v i0}) := by
     have hcm := (convex_convexHull ℝ ((S : Set E3) \ {v i0})).sum_mem (t := Nset)
       (w := fun j => (-c j) / c i0) (z := v)
       (fun j hj => div_nonneg (by linarith [(Finset.mem_filter.mp hj).2]) hci0_.le)
       (by rw [← Finset.sum_div,hsumN,div_self hci0_.ne'])
       (fun j hj => subset_convexHull ℝ _ ⟨(eS j).2,fun heq => by
         have hji : j=i0 := hv_inj heq
         have : i0 ∈ Nset := hji ▸ hj
         have := (Finset.mem_filter.mp this).2;linarith⟩)
     have hrew : ∑ j ∈ Nset,((-c j) / c i0)•v j=v i0 := by
       have : ∑ j ∈ Nset,((-c j) / c i0)•v j=(c i0)⁻¹•∑ j ∈ Nset,(-c j)•v j := by
         rw [Finset.smul_sum];refine Finset.sum_congr rfl fun j _ => by rw [div_eq_inv_mul,mul_smul]
       rw [this,← hvec_eq,inv_smul_smul₀ hci0_.ne']
     rwa [hrew] at hcm
   exact hirr (v i0) (eS i0).2 hmem
 have hN_ge2 : 2 <= Nset.card := by
   by_contra hlt
   have hN_pos : 0 < ∑ j ∈ Nset,(-c j) := hsum_PN ▸ hP_pos
   have hne : Nset.Nonempty := by
     by_contra hemp;rw [Finset.not_nonempty_iff_eq_empty] at hemp;rw [hemp] at hN_pos;simp at hN_pos
   have hcard1 : Nset.card=1 := by have := Finset.card_pos.mpr hne;omega
   obtain ⟨j0,hj0_eq⟩ := Finset.card_eq_one.mp hcard1
   have hcj0 : 0 < -c j0 := by rw [hj0_eq] at hN_pos;simpa using hN_pos
   have hsumP : ∑ i ∈ Pset,c i=-c j0 := by rw [hsum_PN,hj0_eq,Finset.sum_singleton]
   have hvec_eq : (-c j0)•v j0=∑ i ∈ Pset,c i•v i := by
     have htot : ∑ i : Fin 5,c i•v i=(∑ i ∈ Pset,c i•v i)+(∑ i ∈ Nset,c i•v i) := by
       rw [← Finset.sum_union hdisj_PN];symm
       refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
       simp only [Pset,Nset,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hi
       rw [show c i=0 by linarith,zero_smul]
     rw [hc_vec,hj0_eq,Finset.sum_singleton] at htot
     rw [neg_smul];exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_right htot.symm)
   have hmem : v j0 ∈ convexHull ℝ ((S : Set E3) \ {v j0}) := by
     have hcm := (convex_convexHull ℝ ((S : Set E3) \ {v j0})).sum_mem (t := Pset)
       (w := fun i => c i / (-c j0)) (z := v)
       (fun i hi => div_nonneg (Finset.mem_filter.mp hi).2.le hcj0.le)
       (by rw [← Finset.sum_div,hsumP,div_self hcj0.ne'])
       (fun i hi => subset_convexHull ℝ _ ⟨(eS i).2,fun heq => by
         have hij : i=j0 := hv_inj heq
         have : j0 ∈ Pset := hij ▸ hi
         have := (Finset.mem_filter.mp this).2;linarith⟩)
     have hrew : ∑ i ∈ Pset,(c i / (-c j0))•v i=v j0 := by
       have : ∑ i ∈ Pset,(c i / (-c j0))•v i=(-c j0)⁻¹•∑ i ∈ Pset,c i•v i := by
         rw [Finset.smul_sum];refine Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul,mul_smul]
       rw [this,← hvec_eq,inv_smul_smul₀ hcj0.ne']
     rwa [hrew] at hcm
   exact hirr (v j0) (eS j0).2 hmem
 have hsum_card : Pset.card+Nset.card <= 5 := by
   have := Finset.card_le_univ (Pset ∪ Nset)
   rw [Finset.card_union_of_disjoint hdisj_PN,Fintype.card_fin] at this;exact this
 have hspan_top : ∀ x0 : E3,
     Submodule.span ℝ (Set.range (fun i : Fin 5 => v i - x0))=⊤ := fun x0 => by
   obtain ⟨y0,hy0_⟩ := hint
   obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy0_)
   let W := Submodule.span ℝ (Set.range (fun i : Fin 5 => v i - x0))
   have hsub : convexHull ℝ (S : Set E3) ⊆ {z : E3 | z - x0 ∈ W} := by
     refine convexHull_min ?_ ?_
     · intro z hz;rw [← hrange] at hz;rcases hz with ⟨i,rfl⟩;exact Submodule.subset_span ⟨i,rfl⟩
     · intro x hx y hy a b _ _ hab;change (a•x+b•y) - x0 ∈ W
       have : (a•x+b•y) - x0=a•(x - x0)+b•(y - x0) := by
         calc (a•x+b•y) - x0=(a•x+b•y) - (a+b)•x0 := by rw [hab,one_smul]
           _=_ := by rw [add_smul,smul_sub,smul_sub];abel
       rw [this];exact W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
   have hy0W : y0 - x0 ∈ W := hsub (hball (Metric.mem_ball_self hr))
   rw [Submodule.eq_top_iff'];intro u
   let t : ℝ := r / (2*(‖u‖+1))
   have ht_pos : 0 < t := div_pos hr (by positivity)
   have hmem : y0+t•u ∈ Metric.ball y0 r := by
     rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht_pos.le]
     dsimp only [t];rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];nlinarith [norm_nonneg u]
   have htu : t•u ∈ W := by
     have : ((y0+t•u) - x0) - (y0 - x0)=t•u := by abel
     rw [← this];exact W.sub_mem (hsub (hball hmem)) hy0W
   rw [← inv_smul_smul₀ ht_pos.ne' u];exact W.smul_mem t⁻¹ htu
 have hcases : (Pset.card=2 /\ Nset.card=2) ∨
     ((Pset.card=2 /\ Nset.card=3) \/ (Pset.card=3 /\ Nset.card=2)) := by omega
 rcases hcases with ⟨hP2,hN2⟩ | h23_32
 · -- Case A: Quad pyramid (|P|=2,|N|=2,one zero index)
   left
   obtain ⟨i0,i2,hi02,hPeq⟩ := Finset.card_eq_two.mp hP2
   obtain ⟨i1,i3,hi13,hNeq⟩ := Finset.card_eq_two.mp hN2
   have hrem : (Pset ∪ Nset)ᶜ.card=1 := by
     have := Finset.card_compl (Pset ∪ Nset)
     rw [Finset.card_union_of_disjoint hdisj_PN,hP2,hN2,Fintype.card_fin] at this;omega
   obtain ⟨i4,hi4_eq⟩ := Finset.card_eq_one.mp hrem
   have hci0 : 0 < c i0 := (Finset.mem_filter.mp (show i0 ∈ Pset from hPeq.symm ▸ by simp)).2
   have hci2 : 0 < c i2 := (Finset.mem_filter.mp (show i2 ∈ Pset from hPeq.symm ▸ by simp)).2
   have hci1 : c i1 < 0 := (Finset.mem_filter.mp (show i1 ∈ Nset from hNeq.symm ▸ by simp)).2
   have hci3 : c i3 < 0 := (Finset.mem_filter.mp (show i3 ∈ Nset from hNeq.symm ▸ by simp)).2
   have hci4 : c i4=0 := by
     have hnot : i4 ∉ Pset ∪ Nset := by
       have : i4 ∈ (Pset ∪ Nset)ᶜ := hi4_eq.symm ▸ Finset.mem_singleton_self i4
       exact Finset.mem_compl.mp this
     simp only [Pset,Nset,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hnot
     linarith
   have htot_eq : ({i0,i1,i2,i3,i4} : Finset (Fin 5))=Finset.univ := by
     ext x;simp only [Finset.mem_univ,iff_true]
     by_cases hx : x ∈ Pset ∪ Nset
     · rw [hPeq,hNeq] at hx;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
       rcases hx with (rfl | rfl) | (rfl | rfl) <;> simp
     · have : x ∈ ({i4} : Finset (Fin 5)) := hi4_eq ▸ Finset.mem_compl.mpr hx
       rw [Finset.mem_singleton] at this;subst this;simp
   have hS_eq : (S : Set E3)={v i0,v i1,v i2,v i3,v i4} := by
     rw [← hrange];ext x;constructor
     · rintro ⟨j,rfl⟩
       have hj : j ∈ ({i0,i1,i2,i3,i4} : Finset (Fin 5)) := htot_eq.symm ▸ Finset.mem_univ j
       simp only [Finset.mem_insert,Finset.mem_singleton] at hj
       rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
     · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_,rfl⟩
   have hsum_eq : c i0+c i2=-c i1+-c i3 := by
     rw [hPeq,hNeq,Finset.sum_pair hi02,Finset.sum_pair hi13] at hsum_PN;exact hsum_PN
   have hvec_eq : c i0•v i0+c i2•v i2=(-c i1)•v i1+(-c i3)•v i3 := by
     have htot : ∑ i : Fin 5,c i•v i=(∑ i ∈ Pset,c i•v i)+(∑ i ∈ Nset,c i•v i) := by
       rw [← Finset.sum_union hdisj_PN];symm
       refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
       have : i=i4 := Finset.mem_singleton.mp (hi4_eq ▸ Finset.mem_compl.mpr hi)
       rw [this,hci4,zero_smul]
     rw [hc_vec,hPeq,hNeq,Finset.sum_pair hi02,Finset.sum_pair hi13] at htot
     have : c i0•v i0+c i2•v i2+(c i1•v i1+c i3•v i3)=0 := htot.symm
     calc c i0•v i0+c i2•v i2=-(c i1•v i1+c i3•v i3) := eq_neg_of_add_eq_zero_left this
       _=(-c i1)•v i1+(-c i3)•v i3 := by rw [neg_add,neg_smul,neg_smul]
   set a : ℝ := (-c i1) / c i2
   set b : ℝ := (-c i3) / c i2
   have ha_pos : 0 < a := div_pos (by linarith) hci2
   have hb_pos : 0 < b := div_pos (by linarith) hci2
   have hab_gt : 1 < a+b := by
     dsimp only [a,b];rw [← add_div,one_lt_div hci2];linarith
   have hv2_eq : v i2 - v i0=a•(v i1 - v i0)+b•(v i3 - v i0) := by
     have h1 : c i2•(v i2 - v i0)=(-c i1)•(v i1 - v i0)+(-c i3)•(v i3 - v i0) := by
       simp only [smul_sub]
       have hsub : ((-c i1)+(-c i3))•v i0=(c i0+c i2)•v i0 := by rw [hsum_eq]
       rw [add_smul,add_smul] at hsub
       calc c i2•v i2 - c i2•v i0
          =(c i0•v i0+c i2•v i2) - (c i0•v i0+c i2•v i0) := by abel
         _=((-c i1)•v i1+(-c i3)•v i3) - ((-c i1)•v i0+(-c i3)•v i0) := by rw [hvec_eq,← hsub]
         _=_ := by abel
     have := congrArg (fun z : E3 => (c i2)⁻¹•z) h1
     rw [inv_smul_smul₀ hci2.ne',smul_add,smul_smul,smul_smul] at this
     simpa only [a,b,div_eq_inv_mul] using this
   have hli : LinearIndependent ℝ ![v i1 - v i0,v i3 - v i0,v i4 - v i0] := by
     refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [E3])
     rw [← hspan_top (v i0),Submodule.span_le]
     rintro _ ⟨j,rfl⟩
     dsimp only
     have hj : j ∈ ({i0,i1,i2,i3,i4} : Finset (Fin 5)) := htot_eq.symm ▸ Finset.mem_univ j
     simp only [Finset.mem_insert,Finset.mem_singleton] at hj
     rcases hj with h | h | h | h | h
     · rw [h,sub_self];exact Submodule.zero_mem _
     · rw [h];exact Submodule.subset_span ⟨0,rfl⟩
     · rw [h,hv2_eq]
       exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0,rfl⟩))
         (Submodule.smul_mem _ b (Submodule.subset_span ⟨1,rfl⟩))
     · rw [h];exact Submodule.subset_span ⟨1,rfl⟩
     · rw [h];exact Submodule.subset_span ⟨2,rfl⟩
   exact ⟨v i0,v i1,v i2,v i3,v i4,a,b,hS_eq,hli,ha_pos,hb_pos,hab_gt,hv2_eq⟩
 · -- Case B: Triangular bipyramid (|P|=2,|N|=3) or (|P|=3,|N|=2)
   right
   have hbipy : ∀ (d : Fin 5 -> ℝ),(∑ i,d i=0) -> (∑ i,d i•v i=0) →
       (Finset.univ.filter (fun i => 0 < d i)).card=2 →
       (Finset.univ.filter (fun i => d i < 0)).card=3 →
       ∃ (a b c0 d0 e0 : E3) (l0_ l1_ l2_ s : ℝ),
         (S : Set E3)={a,b,c0,d0,e0} ∧
         LinearIndependent ℝ ![d0 - c0,e0 - c0,a - (c0+l1_•(d0 - c0)+l2_•(e0 - c0))] ∧
         0 < l0_ /\ 0 < l1_ /\ 0 < l2_ /\ l0_+l1_+l2_=1 /\ 0 < s ∧
         b - (c0+l1_•(d0 - c0)+l2_•(e0 - c0))=(-s)•(a - (c0+l1_•(d0 - c0)+l2_•(e0 - c0))) := by
     intro d hd_sum hd_vec hP2 hN3
     set P' := Finset.univ.filter (fun i => 0 < d i)
     set N' := Finset.univ.filter (fun i => d i < 0)
     have hdisj' : Disjoint P' N' := by
       rw [Finset.disjoint_left];intro i h1 h2
       linarith [(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2]
     have hunion' : P' ∪ N'=Finset.univ := Finset.eq_univ_of_card _ (by
       rw [Finset.card_union_of_disjoint hdisj',hP2,hN3,Fintype.card_fin])
     obtain ⟨ia,ib,hiab,hPeq⟩ := Finset.card_eq_two.mp hP2
     obtain ⟨ic,id0,ie0,hcd,hce,hde,hNeq⟩ := Finset.card_eq_three.mp hN3
     have hda : 0 < d ia := (Finset.mem_filter.mp (show ia ∈ P' from hPeq.symm ▸ by simp)).2
     have hdb : 0 < d ib := (Finset.mem_filter.mp (show ib ∈ P' from hPeq.symm ▸ by simp)).2
     have hdc : d ic < 0 := (Finset.mem_filter.mp (show ic ∈ N' from hNeq.symm ▸ by simp)).2
     have hdd : d id0 < 0 := (Finset.mem_filter.mp (show id0 ∈ N' from hNeq.symm ▸ by simp)).2
     have hde' : d ie0 < 0 := (Finset.mem_filter.mp (show ie0 ∈ N' from hNeq.symm ▸ by simp)).2
     have htot_eq : ({ia,ib,ic,id0,ie0} : Finset (Fin 5))=Finset.univ := by
       rw [← hunion',hPeq,hNeq];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
     have hS_eq : (S : Set E3)={v ia,v ib,v ic,v id0,v ie0} := by
       rw [← hrange];ext x;constructor
       · rintro ⟨j,rfl⟩
         have hj : j ∈ ({ia,ib,ic,id0,ie0} : Finset (Fin 5)) := htot_eq.symm ▸ Finset.mem_univ j
         simp only [Finset.mem_insert,Finset.mem_singleton] at hj
         rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
       · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_,rfl⟩
     have hsum_split : d ia+d ib=(-d ic)+(-d id0)+(-d ie0) := by
       have h1 : ∑ i : Fin 5,d i=(∑ i ∈ P',d i)+(∑ i ∈ N',d i) := by
         rw [← Finset.sum_union hdisj',hunion']
       rw [hd_sum,hPeq,hNeq,Finset.sum_pair hiab,Finset.sum_insert (by simp [hcd,hce]),
         Finset.sum_pair hde] at h1
       linarith
     have hvec_split : d ia•v ia+d ib•v ib=(-d ic)•v ic+(-d id0)•v id0+(-d ie0)•v ie0 := by
       have h1 : ∑ i : Fin 5,d i•v i=(∑ i ∈ P',d i•v i)+(∑ i ∈ N',d i•v i) := by
         rw [← Finset.sum_union hdisj',hunion']
       rw [hd_vec,hPeq,hNeq,Finset.sum_pair hiab,Finset.sum_insert (by simp [hcd,hce]),
         Finset.sum_pair hde] at h1
       have h2 : d ia•v ia+d ib•v ib=-(d ic•v ic+(d id0•v id0+d ie0•v ie0)) :=
         eq_neg_of_add_eq_zero_left h1.symm
       rw [h2];simp only [neg_add,neg_smul];abel
     set M : ℝ := d ia+d ib
     have hM_pos : 0 < M := by linarith
     set l0_ : ℝ := (-d ic) / M
     set l1_ : ℝ := (-d id0) / M
     set l2_ : ℝ := (-d ie0) / M
     set s : ℝ := d ia / d ib
     have hl0 : 0 < l0_ := div_pos (by linarith) hM_pos
     have hl1 : 0 < l1_ := div_pos (by linarith) hM_pos
     have hl2 : 0 < l2_ := div_pos (by linarith) hM_pos
     have hl_sum : l0_+l1_+l2_=1 := by
       dsimp only [l0_,l1_,l2_];rw [← add_div,← add_div,← hsum_split,div_self hM_pos.ne']
     have hs_pos : 0 < s := div_pos hda hdb
     set p : E3 := v ic+l1_•(v id0 - v ic)+l2_•(v ie0 - v ic)
     have hp_eq : p=l0_•v ic+l1_•v id0+l2_•v ie0 := by
       dsimp only [p]
       have hl0_eq : l0_=1 - l1_ - l2_ := by linarith
       rw [hl0_eq];module
     have hMp : M•p=d ia•v ia+d ib•v ib := by
       rw [hp_eq,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
       dsimp only [l0_,l1_,l2_]
       rw [mul_div_cancel₀ _ hM_pos.ne',mul_div_cancel₀ _ hM_pos.ne',mul_div_cancel₀ _ hM_pos.ne',
         hvec_split]
     have hb_eq : v ib - p=(-s)•(v ia - p) := by
       have h1 : d ib•(v ib - p)=(-d ia)•(v ia - p) := by
         rw [smul_sub,smul_sub,neg_smul,neg_smul]
         have hMp' : d ia•p+d ib•p=d ia•v ia+d ib•v ib := by
           rw [← add_smul];exact hMp
         calc d ib•v ib - d ib•p
            =(d ia•v ia+d ib•v ib) - d ia•v ia - d ib•p := by abel
           _=(d ia•p+d ib•p) - d ia•v ia - d ib•p := by rw [hMp']
           _=_ := by abel
       have := congrArg (fun z : E3 => (d ib)⁻¹•z) h1
       rw [inv_smul_smul₀ hdb.ne',smul_smul] at this
       simpa only [s,div_eq_inv_mul,mul_neg,neg_mul] using this
     have hli : LinearIndependent ℝ ![v id0 - v ic,v ie0 - v ic,v ia - p] := by
       refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [E3])
       rw [← hspan_top (v ic),Submodule.span_le]
       rintro _ ⟨j,rfl⟩
       dsimp only
       have hj : j ∈ ({ia,ib,ic,id0,ie0} : Finset (Fin 5)) := htot_eq.symm ▸ Finset.mem_univ j
       simp only [Finset.mem_insert,Finset.mem_singleton] at hj
       have hp_mem : p - v ic ∈ Submodule.span ℝ (Set.range ![v id0 - v ic,v ie0 - v ic,v ia - p]) := by
         have : p - v ic=l1_•(v id0 - v ic)+l2_•(v ie0 - v ic) := by dsimp only [p];abel
         rw [this]
         exact Submodule.add_mem _ (Submodule.smul_mem _ l1_ (Submodule.subset_span ⟨0,rfl⟩))
           (Submodule.smul_mem _ l2_ (Submodule.subset_span ⟨1,rfl⟩))
       rcases hj with h | h | h | h | h
       · rw [h];have : v ia - v ic=(v ia - p)+(p - v ic) := by abel
         rw [this];exact Submodule.add_mem _ (Submodule.subset_span ⟨2,rfl⟩) hp_mem
       · rw [h];have : v ib - v ic=(v ib - p)+(p - v ic) := by abel
         rw [this,hb_eq]
         exact Submodule.add_mem _ (Submodule.smul_mem _ (-s) (Submodule.subset_span ⟨2,rfl⟩)) hp_mem
       · rw [h,sub_self];exact Submodule.zero_mem _
       · rw [h];exact Submodule.subset_span ⟨0,rfl⟩
       · rw [h];exact Submodule.subset_span ⟨1,rfl⟩
     exact ⟨v ia,v ib,v ic,v id0,v ie0,l0_,l1_,l2_,s,hS_eq,hli,hl0,hl1,hl2,hl_sum,hs_pos,hb_eq⟩
   rcases h23_32 with ⟨hP2,hN3⟩ | ⟨hP3,hN2⟩
   · exact hbipy c hc_sum hc_vec hP2 hN3
   · have hP2' : (Finset.univ.filter (fun i => 0 < (-c i))).card=2 := by
       have : Finset.univ.filter (fun i => 0 < (-c i))=Nset := by ext i;simp [Nset]
       rw [this];exact hN2
     have hN3' : (Finset.univ.filter (fun i => (-c i) < 0)).card=3 := by
       have : Finset.univ.filter (fun i => (-c i) < 0)=Pset := by ext i;simp [Pset]
       rw [this];exact hP3
     have hc_sum' : ∑ i : Fin 5,(-c i)=0 := by rw [Finset.sum_neg_distrib,hc_sum,neg_zero]
     have hc_vec' : ∑ i : Fin 5,(-c i)•v i=0 := by
       simp only [neg_smul,Finset.sum_neg_distrib,hc_vec,neg_zero]
     exact hbipy (fun i => -c i) hc_sum' hc_vec' hP2' hN3'
/- ## Part 4: Quadrilateral Pyramid Unfolding -/
private lemma dist_to_collinear_eq {P Q S : E3} {p q s : E2} {t : ℝ}
   (hPQ : dist p q=dist P Q) (hPS : dist p s=dist P S) (hQS : dist q s=dist Q S) :
   dist s (p+t•(q - p))=dist S (P+t•(Q - P)) := by
 have hin : inner ℝ (q - p) (s - p)=inner ℝ (Q - P) (S - P) :=
   inner_of_dist (by rw [dist_comm q p,dist_comm Q P];exact hPQ)
     (by rw [dist_comm s p,dist_comm S P];exact hPS) hQS
 have hsq : dist s (p+t•(q - p))^2=dist S (P+t•(Q - P))^2 := by
   rw [dist_eq_norm,dist_eq_norm]
   have h1 : s - (p+t•(q - p))=(s - p) - t•(q - p) := by abel
   have h2 : S - (P+t•(Q - P))=(S - P) - t•(Q - P) := by abel
   rw [h1,h2,norm_sub_sq_real (s - p),norm_sub_sq_real (S - P),norm_smul,norm_smul,
     inner_smul_right,inner_smul_right,real_inner_comm (q - p) (s - p),real_inner_comm (Q - P) (S - P),hin]
   have hpq : ‖q - p‖=‖Q - P‖ := by rw [dist_comm,dist_comm P] at hPQ;simpa [dist_eq_norm] using hPQ
   have hps : ‖s - p‖=‖S - P‖ := by rw [dist_comm,dist_comm P] at hPS;simpa [dist_eq_norm] using hPS
   rw [hpq,hps]
 nlinarith [dist_nonneg (x := s) (y := p+t•(q - p)),dist_nonneg (x := S) (y := P+t•(Q - P))]
private lemma quad_opp_cone_finish {v4_ Q3 U3 V3 : E3} {p0_ p1_ p2_ p3_ d0_ d2_ q2 u2 v2 : E2} {c0 c1 c2 c3 : ℝ}
   (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
   (hU3 : U3 ≠ 0) (hV3 : V3 ≠ 0) (hW3 : v4_ - Q3 ≠ 0)
   (hu2 : u2 ≠ 0) (hv2 : v2 ≠ 0) (hd0q : d0_ - q2 ≠ 0) (hd2q : d2_ - q2 ≠ 0)
   (hliQ : LinearIndependent ℝ ![U3,V3,v4_ - Q3])
   (hp0q : p0_ - q2=c0•u2) (hp1q : p1_ - q2=c1•u2)
   (hp2q : p2_ - q2=c2•v2) (hp3q : p3_ - q2=c3•v2)
   (hnu : ‖u2‖=‖U3‖) (hnv : ‖v2‖=‖V3‖)
   (huv : inner ℝ u2 v2=inner ℝ U3 V3)
   (hud0 : inner ℝ u2 (d0_ - q2)=inner ℝ U3 (v4_ - Q3))
   (hvd2 : inner ℝ v2 (d2_ - q2)=inner ℝ V3 (v4_ - Q3))
   (hnd0 : ‖d0_ - q2‖=‖v4_ - Q3‖) (hnd2 : ‖d2_ - q2‖=‖v4_ - Q3‖)
   (hduv : det2 u2 v2 ≠ 0)
   (hopp1 : det2 u2 v2*det2 u2 (d0_ - q2) < 0)
   (hopp2 : 0 < det2 u2 v2*det2 v2 (d2_ - q2)) :
   ∀ (x y : E2),
     (∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ x=s•p0_+t•p1_+r•d0_) →
     (∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•p2_+t'•p3_+r'•d2_) →
     x ≠ y := by
 rintro x y ⟨s,t,r,hs,ht,hr,hstr,rfl⟩ ⟨s',t',r',hs',ht',hr',hstr',rfl⟩ heq
 have hx_sub : (s•p0_+t•p1_+r•d0_) - q2 =
     ((s*c0+t*c1)*‖u2‖)•(‖u2‖⁻¹•u2)+(r*‖d0_ - q2‖)•(‖d0_ - q2‖⁻¹•(d0_ - q2)) := by
   have h1 : (s•p0_+t•p1_+r•d0_) - q2=s•(p0_ - q2)+t•(p1_ - q2)+r•(d0_ - q2) := by
     calc (s•p0_+t•p1_+r•d0_) - q2
        =(s•p0_+t•p1_+r•d0_) - (s+t+r)•q2 := by rw [hstr,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub,smul_sub];abel
   rw [h1,hp0q,hp1q,smul_smul,smul_smul,← add_smul,mul_smul,mul_smul,
     smul_inv_smul₀ (norm_ne_zero_iff.mpr hu2),smul_inv_smul₀ (norm_ne_zero_iff.mpr hd0q)]
 have hy_sub : (s'•p2_+t'•p3_+r'•d2_) - q2 =
     ((s'*c2+t'*c3)*‖v2‖)•(‖v2‖⁻¹•v2)+(r'*‖d2_ - q2‖)•(‖d2_ - q2‖⁻¹•(d2_ - q2)) := by
   have h1 : (s'•p2_+t'•p3_+r'•d2_) - q2=s'•(p2_ - q2)+t'•(p3_ - q2)+r'•(d2_ - q2) := by
     calc (s'•p2_+t'•p3_+r'•d2_) - q2
        =(s'•p2_+t'•p3_+r'•d2_) - (s'+t'+r')•q2 := by rw [hstr',one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub,smul_sub];abel
   rw [h1,hp2q,hp3q,smul_smul,smul_smul,← add_smul,mul_smul,mul_smul,
     smul_inv_smul₀ (norm_ne_zero_iff.mpr hv2),smul_inv_smul₀ (norm_ne_zero_iff.mpr hd2q)]
 have hnu_pos : 0 < ‖u2‖ := norm_pos_iff.mpr hu2
 have hnv_pos : 0 < ‖v2‖ := norm_pos_iff.mpr hv2
 have hnd0_pos : 0 < ‖d0_ - q2‖ := norm_pos_iff.mpr hd0q
 have hnd2_pos : 0 < ‖d2_ - q2‖ := norm_pos_iff.mpr hd2q
 exact disjoint_open_cones_3d (norm_unit_vec hU3) (norm_unit_vec hV3) (norm_unit_vec hW3)
   (linearIndependent_unit_3 hU3 hV3 hW3 hliQ)
   (norm_unit_vec hu2) (norm_unit_vec hv2) (norm_unit_vec hd0q) (norm_unit_vec hd2q)
   (by rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right];simp only [conj_trivial,hnu,hnv,huv])
   (by rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right];simp only [conj_trivial,hnu,hnd0,hud0])
   (by rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right];simp only [conj_trivial,hnv,hnd2,hvd2])
   (by rw [det2_smul_left,det2_smul_right];exact mul_ne_zero (inv_ne_zero hnu_pos.ne') (mul_ne_zero (inv_ne_zero hnv_pos.ne') hduv))
   (by
     rw [det2_smul_left,det2_smul_right,det2_smul_left,det2_smul_right]
     have hfac : 0 < ‖u2‖⁻¹*‖v2‖⁻¹*(‖u2‖⁻¹*‖d0_ - q2‖⁻¹) := by positivity
     have : ‖u2‖⁻¹*(‖v2‖⁻¹*det2 u2 v2)*(‖u2‖⁻¹*(‖d0_ - q2‖⁻¹*det2 u2 (d0_ - q2))) =
         (‖u2‖⁻¹*‖v2‖⁻¹*(‖u2‖⁻¹*‖d0_ - q2‖⁻¹))*(det2 u2 v2*det2 u2 (d0_ - q2)) := by ring
     rw [this];exact mul_neg_of_pos_of_neg hfac hopp1)
   (by
     rw [det2_smul_left,det2_smul_right,det2_smul_left,det2_smul_right]
     have hfac : 0 < ‖u2‖⁻¹*‖v2‖⁻¹*(‖v2‖⁻¹*‖d2_ - q2‖⁻¹) := by positivity
     have : ‖u2‖⁻¹*(‖v2‖⁻¹*det2 u2 v2)*(‖v2‖⁻¹*(‖d2_ - q2‖⁻¹*det2 v2 (d2_ - q2))) =
         (‖u2‖⁻¹*‖v2‖⁻¹*(‖v2‖⁻¹*‖d2_ - q2‖⁻¹))*(det2 u2 v2*det2 v2 (d2_ - q2)) := by ring
     rw [this];exact mul_pos hfac hopp2)
   ((s*c0+t*c1)*‖u2‖) (r*‖d0_ - q2‖) ((s'*c2+t'*c3)*‖v2‖) (r'*‖d2_ - q2‖)
   (by positivity) (by positivity) (by positivity) (by positivity) (by rw [← hx_sub,← hy_sub,heq])
private lemma open_triangle_disjoint_opposite_quad_flaps {v0_ v1_ v2_ v3_ v4_ : E3}
   {p0_ p1_ p2_ p3_ d0_ d2_ : E2} {a b : ℝ}
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_))
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (hp2_ : p2_ - p0_=a•(p1_ - p0_)+b•(p3_ - p0_))
   (hdet0 : det2 (p1_ - p0_) (p3_ - p0_) ≠ 0)
   (hdist01 : dist p1_ p0_=dist v1_ v0_) (hdist03 : dist p3_ p0_=dist v3_ v0_)
   (hdist13 : dist p1_ p3_=dist v1_ v3_)
   (hd0_0 : dist d0_ p0_=dist v4_ v0_) (hd0_1 : dist d0_ p1_=dist v4_ v1_)
   (hd2_2 : dist d2_ p2_=dist v4_ v2_) (hd2_3 : dist d2_ p3_=dist v4_ v3_)
   (hsign0 : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0_ - p0_) < 0)
   (hsign2 : det2 (p3_ - p2_) (p0_ - p2_)*det2 (p3_ - p2_) (d2_ - p2_) < 0) :
   ∀ (x y : E2),
     (∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ x=s•p0_+t•p1_+r•d0_) →
     (∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•p2_+t'•p3_+r'•d2_) →
     x ≠ y := by
 have hbase_in : inner ℝ (p1_ - p0_) (p3_ - p0_)=inner ℝ (v1_ - v0_) (v3_ - v0_) :=
   inner_of_dist hdist01 hdist03 hdist13
 have hbase_norm : ∀ (c1_ c2_ : ℝ),
     ‖c1_•(p1_ - p0_)+c2_•(p3_ - p0_)‖=‖c1_•(v1_ - v0_)+c2_•(v3_ - v0_)‖ := fun c1_ c2_ => by
   have hsq : ‖c1_•(p1_ - p0_)+c2_•(p3_ - p0_)‖^2=‖c1_•(v1_ - v0_)+c2_•(v3_ - v0_)‖^2 := by
     rw [norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,norm_smul,norm_smul,
       inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
     simp only [conj_trivial,hbase_in,show ‖p1_ - p0_‖=‖v1_ - v0_‖ by simpa [dist_eq_norm] using hdist01,
       show ‖p3_ - p0_‖=‖v3_ - v0_‖ by simpa [dist_eq_norm] using hdist03]
   nlinarith [norm_nonneg (c1_•(p1_ - p0_)+c2_•(p3_ - p0_)),norm_nonneg (c1_•(v1_ - v0_)+c2_•(v3_ - v0_))]
 have hdist23 : dist p2_ p3_=dist v2_ v3_ := by
   rw [dist_eq_norm,dist_eq_norm]
   have h1 : p2_ - p3_=a•(p1_ - p0_)+(b - 1)•(p3_ - p0_) := by
     have : p2_ - p3_=(p2_ - p0_) - (p3_ - p0_) := by abel
     rw [this,hp2_,sub_smul,one_smul];abel
   have h2 : v2_ - v3_=a•(v1_ - v0_)+(b - 1)•(v3_ - v0_) := by
     have : v2_ - v3_=(v2_ - v0_) - (v3_ - v0_) := by abel
     rw [this,hv2_,sub_smul,one_smul];abel
   rw [h1,h2];exact hbase_norm a (b - 1)
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(v1_ - v0_)+r2_•(v3_ - v0_)+r3•(v4_ - v0_)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![v1_ - v0_,v3_ - v0_,v4_ - v0_] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
 · -- Subcase b < 1: lines p0p1 and p3p2 meet at q2=p0+k (p1 - p0),k=a / (1 - b) > 1
   set k : ℝ := a / (1 - b)
   have h1b : 0 < 1 - b := by linarith
   have hk_gt : 1 < k := by rw [one_lt_div h1b];linarith
   set Q3 : E3 := v0_+k•(v1_ - v0_)
   set q2 : E2 := p0_+k•(p1_ - p0_)
   set U3 : E3 := v0_ - v1_
   set V3 : E3 := v3_ - v2_
   set u2 : E2 := p0_ - p1_
   set v2 : E2 := p3_ - p2_
   have hQ3_eq2 : Q3=v2_+(-(b / (1 - b)))•(v3_ - v2_) := by
     have h1 : v2_ - v3_=a•(v1_ - v0_)+(b - 1)•(v3_ - v0_) := by
       have : v2_ - v3_=(v2_ - v0_) - (v3_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     have h32 : v3_ - v2_=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
       rw [← neg_sub v2_ v3_,h1,neg_add,← neg_smul,← neg_smul];congr 2;ring
     have hv2_add : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
     dsimp only [Q3];rw [h32,hv2_add,smul_add,smul_smul,smul_smul]
     have hmul1 : -(b / (1 - b))*-a=b*k := by dsimp only [k];field_simp [h1b.ne']
     have hmul2 : -(b / (1 - b))*(1 - b)=-b := by field_simp [h1b.ne']
     rw [hmul1,hmul2]
     have hk_split : a+b*k=k := by dsimp only [k];field_simp [h1b.ne'];ring
     rw [neg_smul]
     have : v0_+a•(v1_ - v0_)+b•(v3_ - v0_)+((b*k)•(v1_ - v0_)+-(b•(v3_ - v0_))) =
         v0_+(a+b*k)•(v1_ - v0_) := by rw [add_smul];abel
     rw [this,hk_split]
   have hq2_eq2 : q2=p2_+(-(b / (1 - b)))•(p3_ - p2_) := by
     have h1 : p2_ - p3_=a•(p1_ - p0_)+(b - 1)•(p3_ - p0_) := by
       have : p2_ - p3_=(p2_ - p0_) - (p3_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul];abel
     have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       rw [← neg_sub p2_ p3_,h1,neg_add,← neg_smul,← neg_smul];congr 2;ring
     have hp2_add : p2_=p0_+a•(p1_ - p0_)+b•(p3_ - p0_) := by rw [eq_add_of_sub_eq hp2_];abel
     dsimp only [q2];rw [h32,hp2_add,smul_add,smul_smul,smul_smul]
     have hmul1 : -(b / (1 - b))*-a=b*k := by dsimp only [k];field_simp [h1b.ne']
     have hmul2 : -(b / (1 - b))*(1 - b)=-b := by field_simp [h1b.ne']
     rw [hmul1,hmul2]
     have hk_split : a+b*k=k := by dsimp only [k];field_simp [h1b.ne'];ring
     rw [neg_smul]
     have : p0_+a•(p1_ - p0_)+b•(p3_ - p0_)+((b*k)•(p1_ - p0_)+-(b•(p3_ - p0_))) =
         p0_+(a+b*k)•(p1_ - p0_) := by rw [add_smul];abel
     rw [this,hk_split]
   have hd0q : dist d0_ q2=dist v4_ Q3 :=
     dist_to_collinear_eq (by rw [dist_comm p0_ p1_,dist_comm v0_ v1_];exact hdist01) (by rw [dist_comm,dist_comm v0_];exact hd0_0) (by rw [dist_comm,dist_comm v1_];exact hd0_1)
   have hd2q : dist d2_ q2=dist v4_ Q3 := by
     rw [hq2_eq2,hQ3_eq2]
     exact dist_to_collinear_eq hdist23 (by rw [dist_comm,dist_comm v2_];exact hd2_2) (by rw [dist_comm,dist_comm v3_];exact hd2_3)
   have hliQ : LinearIndependent ℝ ![U3,V3,v4_ - Q3] := by
     rw [Fintype.linearIndependent_iff];intro g hg
     rw [Fin.sum_univ_three] at hg
     simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
     have hU : U3=(-1 : ℝ)•(v1_ - v0_) := by dsimp only [U3];rw [neg_smul,one_smul];abel
     have hV : V3=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
       dsimp only [V3];have : v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
     have hW : v4_ - Q3=(-k)•(v1_ - v0_)+(v4_ - v0_) := by
       dsimp only [Q3];rw [neg_smul];abel
     have hcomb : (-g 0 - a*g 1 - k*g 2)•(v1_ - v0_)+((1 - b)*g 1)•(v3_ - v0_) +
         g 2•(v4_ - v0_)=0 := by
       rw [← hg,hU,hV,hW];module
     obtain ⟨hc0,hc1,hc2⟩ := hli_coeff _ _ _ hcomb
     have hg1 : g 1=0 := (mul_eq_zero.mp hc1).resolve_left h1b.ne'
     have hg0 : g 0=0 := by rw [hg1,hc2] at hc0;linarith
     intro i;fin_cases i <;> assumption
   have hU3_ne : U3 ≠ 0 := hliQ.ne_zero 0
   have hV3_ne : V3 ≠ 0 := hliQ.ne_zero 1
   have hW3_ne : v4_ - Q3 ≠ 0 := hliQ.ne_zero 2
   have hnu : ‖u2‖=‖U3‖ := by rw [dist_comm,dist_comm v1_] at hdist01;simpa [u2,U3,dist_eq_norm] using hdist01
   have hnv : ‖v2‖=‖V3‖ := by rw [dist_comm,dist_comm v2_] at hdist23;simpa [v2,V3,dist_eq_norm] using hdist23
   have hu2_ne : u2 ≠ 0 := norm_ne_zero_iff.mp (hnu ▸ norm_ne_zero_iff.mpr hU3_ne)
   have hv2_ne : v2 ≠ 0 := norm_ne_zero_iff.mp (hnv ▸ norm_ne_zero_iff.mpr hV3_ne)
   have hnd0 : ‖d0_ - q2‖=‖v4_ - Q3‖ := by simpa [dist_eq_norm] using hd0q
   have hnd2 : ‖d2_ - q2‖=‖v4_ - Q3‖ := by simpa [dist_eq_norm] using hd2q
   have hd0q_ne : d0_ - q2 ≠ 0 := norm_ne_zero_iff.mp (hnd0 ▸ norm_ne_zero_iff.mpr hW3_ne)
   have hd2q_ne : d2_ - q2 ≠ 0 := norm_ne_zero_iff.mp (hnd2 ▸ norm_ne_zero_iff.mpr hW3_ne)
   have hp0q : p0_ - q2=k•u2 := by dsimp only [q2,u2];rw [smul_sub,smul_sub];abel
   have hp1q : p1_ - q2=(k - 1)•u2 := by dsimp only [q2,u2];rw [sub_smul,one_smul,smul_sub,smul_sub];abel
   have hp2q : p2_ - q2=(b / (1 - b))•v2 := by rw [hq2_eq2];dsimp only [v2];rw [neg_smul];abel
   have hp3q : p3_ - q2=(1 / (1 - b))•v2 := by
     rw [hq2_eq2];dsimp only [v2]
     have : p3_ - (p2_+-(b / (1 - b))•(p3_ - p2_))=(1+b / (1 - b))•(p3_ - p2_) := by
       rw [add_smul,one_smul,neg_smul];abel
     rw [this];congr 1;field_simp [h1b.ne'];ring
   have huv : inner ℝ u2 v2=inner ℝ U3 V3 := by
     have hu2' : u2=(-1 : ℝ)•(p1_ - p0_) := by dsimp only [u2];rw [neg_smul,one_smul];abel
     have hU3' : U3=(-1 : ℝ)•(v1_ - v0_) := by dsimp only [U3];rw [neg_smul,one_smul];abel
     have hv2' : v2=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       dsimp only [v2];have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul,neg_smul];abel
     have hV3' : V3=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
       dsimp only [V3];have : v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
     rw [hu2',hU3',hv2',hV3',inner_add_right,inner_add_right,inner_smul_left,inner_smul_left,
       inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,inner_smul_right,inner_smul_right]
     simp only [conj_trivial,hbase_in,real_inner_self_eq_norm_sq,
       show ‖p1_ - p0_‖=‖v1_ - v0_‖ by simpa [dist_eq_norm] using hdist01]
   have hud0 : inner ℝ u2 (d0_ - q2)=inner ℝ U3 (v4_ - Q3) := by
     have h1 : inner ℝ (p0_ - q2) (d0_ - q2)=inner ℝ (v0_ - Q3) (v4_ - Q3) := by
       refine inner_of_dist ?_ hd0q (by rw [dist_comm p0_ d0_,dist_comm v0_ v4_];exact hd0_0)
       rw [dist_eq_norm,dist_eq_norm,hp0q,show v0_ - Q3=k•U3 by dsimp only [Q3,U3];rw [smul_sub,smul_sub];abel,
         norm_smul,norm_smul,hnu]
     rw [hp0q,show v0_ - Q3=k•U3 by dsimp only [Q3,U3];rw [smul_sub,smul_sub];abel,
       inner_smul_left,inner_smul_left] at h1
     simp only [conj_trivial] at h1
     exact mul_left_cancel₀ (by linarith : k ≠ 0) h1
   have hvd2 : inner ℝ v2 (d2_ - q2)=inner ℝ V3 (v4_ - Q3) := by
     have h1 : inner ℝ (p3_ - q2) (d2_ - q2)=inner ℝ (v3_ - Q3) (v4_ - Q3) := by
       refine inner_of_dist ?_ hd2q (by rw [dist_comm p3_ d2_,dist_comm v3_ v4_];exact hd2_3)
       have hv3Q : v3_ - Q3=(1 / (1 - b))•V3 := by
         rw [hQ3_eq2];dsimp only [V3]
         have : v3_ - (v2_+-(b / (1 - b))•(v3_ - v2_))=(1+b / (1 - b))•(v3_ - v2_) := by
           rw [add_smul,one_smul,neg_smul];abel
         rw [this];congr 1;field_simp [h1b.ne'];ring
       rw [dist_eq_norm,dist_eq_norm,hp3q,hv3Q,norm_smul,norm_smul,hnv]
     have hv3Q : v3_ - Q3=(1 / (1 - b))•V3 := by
       rw [hQ3_eq2];dsimp only [V3]
       have : v3_ - (v2_+-(b / (1 - b))•(v3_ - v2_))=(1+b / (1 - b))•(v3_ - v2_) := by
         rw [add_smul,one_smul,neg_smul];abel
       rw [this];congr 1;field_simp [h1b.ne'];ring
     rw [hp3q,hv3Q,inner_smul_left,inner_smul_left] at h1
     simp only [conj_trivial] at h1
     exact mul_left_cancel₀ (div_ne_zero one_ne_zero h1b.ne') h1
   have hduv_eq : det2 u2 v2=-(1 - b)*det2 (p1_ - p0_) (p3_ - p0_) := by
     have hu2' : u2=-(p1_ - p0_) := by dsimp only [u2];abel
     have hv2' : v2=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       dsimp only [v2];have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul,neg_smul];abel
     rw [hu2',hv2',← neg_one_smul ℝ (p1_ - p0_),det2_smul_left,det2_add_right,
       det2_smul_right,det2_smul_right,det2_self];ring
   have hduv_ne : det2 u2 v2 ≠ 0 := by rw [hduv_eq];exact mul_ne_zero (by linarith) hdet0
   have hd_u2_d0 : det2 u2 (d0_ - q2)=-det2 (p1_ - p0_) (d0_ - p0_) := by
     have h1 : d0_ - q2=(d0_ - p0_)+(-k)•(p1_ - p0_) := by dsimp only [q2];rw [neg_smul];abel
     have hu2' : u2=(-1 : ℝ)•(p1_ - p0_) := by dsimp only [u2];rw [neg_smul,one_smul];abel
     rw [hu2',h1,det2_smul_left,det2_add_right,det2_smul_right,det2_self];ring
   have hd_v2_d2 : det2 v2 (d2_ - q2)=det2 (p3_ - p2_) (d2_ - p2_) := by
     have h1 : d2_ - q2=(d2_ - p2_)+(b / (1 - b))•(p3_ - p2_) := by rw [hq2_eq2,neg_smul];abel
     dsimp only [v2];rw [h1,det2_add_right,det2_smul_right,det2_self];ring
   have hdet_32_02 : det2 (p3_ - p2_) (p0_ - p2_)=a*det2 (p1_ - p0_) (p3_ - p0_) := by
     have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul,neg_smul];abel
     have h02 : p0_ - p2_=(-a)•(p1_ - p0_)+(-b)•(p3_ - p0_) := by
       have : p0_ - p2_=-(p2_ - p0_) := by abel
       rw [this,hp2_,neg_add,← neg_smul,← neg_smul]
     rw [h32,h02,det2_add_left,det2_add_right,det2_add_right,det2_smul_left,det2_smul_left,
       det2_smul_left,det2_smul_left,det2_smul_right,det2_smul_right,det2_smul_right,
       det2_smul_right,det2_self,det2_self,det2_symm (p3_ - p0_) (p1_ - p0_)]
     ring
   have hopp1 : det2 u2 v2*det2 u2 (d0_ - q2) < 0 := by
     rw [hduv_eq,hd_u2_d0]
     have : -(1 - b)*det2 (p1_ - p0_) (p3_ - p0_)*-det2 (p1_ - p0_) (d0_ - p0_) =
         (1 - b)*(det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0_ - p0_)) := by ring
     rw [this];exact mul_neg_of_pos_of_neg h1b hsign0
   have hopp2 : 0 < det2 u2 v2*det2 v2 (d2_ - q2) := by
     rw [hduv_eq,hd_v2_d2]
     rw [hdet_32_02] at hsign2
     have hneg : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p3_ - p2_) (d2_ - p2_) < 0 := by nlinarith only [hsign2,ha]
     nlinarith only [hneg,h1b]
   exact quad_opp_cone_finish (by linarith) (by linarith) (div_pos hb h1b) (div_pos one_pos h1b)
     hU3_ne hV3_ne hW3_ne hu2_ne hv2_ne hd0q_ne hd2q_ne hliQ
     hp0q hp1q hp2q hp3q hnu hnv huv hud0 hvd2 hnd0 hnd2 hduv_ne hopp1 hopp2
 · -- Subcase b=1: parallel opposite edges,disjoint half-planes
   rintro x y ⟨s,t,r,hs,ht,hr,hstr,rfl⟩ ⟨s',t',r',hs',ht',hr',hstr',rfl⟩ heq
   have hD : det2 (p1_ - p0_) (p3_ - p0_) ≠ 0 := hdet0
   have h32 : p3_ - p2_=(-a)•(p1_ - p0_) := by
     have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
     rw [this,hp2_,one_smul,neg_smul];abel
   have h02 : p0_ - p2_=(-a)•(p1_ - p0_)+(-1 : ℝ)•(p3_ - p0_) := by
     have : p0_ - p2_=-(p2_ - p0_) := by abel
     rw [this,hp2_,one_smul,neg_add,← neg_smul,neg_one_smul]
   have hdet32_02 : det2 (p3_ - p2_) (p0_ - p2_)=a*det2 (p1_ - p0_) (p3_ - p0_) := by
     rw [h32,h02,det2_smul_left,det2_add_right,det2_smul_right,det2_smul_right,det2_self];ring
   have hdet32_d2 : det2 (p3_ - p2_) (d2_ - p2_)=-a*det2 (p1_ - p0_) (d2_ - p2_) := by
     rw [h32,det2_smul_left]
   rw [hdet32_02,hdet32_d2] at hsign2
   have hpos_d2 : 0 < det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d2_ - p2_) := by nlinarith [sq_pos_of_pos ha]
   have hfx : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) ((s•p0_+t•p1_+r•d0_) - p0_) < 0 := by
     have hsub : (s•p0_+t•p1_+r•d0_) - p0_=t•(p1_ - p0_)+r•(d0_ - p0_) := by
       calc (s•p0_+t•p1_+r•d0_) - p0_=(s•p0_+t•p1_+r•d0_) - (s+t+r)•p0_ := by rw [hstr,one_smul]
         _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
     rw [hsub,det2_add_right,det2_smul_right,det2_smul_right,det2_self,mul_zero,zero_add]
     have : det2 (p1_ - p0_) (p3_ - p0_)*(r*det2 (p1_ - p0_) (d0_ - p0_)) =
         r*(det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0_ - p0_)) := by ring
     rw [this];exact mul_neg_of_pos_of_neg hr hsign0
   have hfy : 0 < det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) ((s'•p2_+t'•p3_+r'•d2_) - p0_) := by
     have hsub : (s'•p2_+t'•p3_+r'•d2_) - p0_ =
         s'•(p2_ - p0_)+t'•(p3_ - p0_)+r'•((d2_ - p2_)+(p2_ - p0_)) := by
       calc (s'•p2_+t'•p3_+r'•d2_) - p0_
          =(s'•p2_+t'•p3_+r'•d2_) - (s'+t'+r')•p0_ := by rw [hstr',one_smul]
         _=_ := by module
     have hdp2 : det2 (p1_ - p0_) (p2_ - p0_)=det2 (p1_ - p0_) (p3_ - p0_) := by
       rw [hp2_,one_smul,det2_add_right,det2_smul_right,det2_self];ring
     rw [hsub,det2_add_right,det2_add_right,det2_smul_right,det2_smul_right,det2_smul_right,
       det2_add_right,hdp2]
     have hsq : 0 < det2 (p1_ - p0_) (p3_ - p0_)^2 := sq_pos_of_ne_zero hD
     nlinarith
   rw [heq] at hfx;linarith
 · -- Subcase b > 1: lines p1p0 and p2p3 meet at q2=p0 - k (p1 - p0),k=a / (b - 1) > 0
   set k : ℝ := a / (b - 1)
   have hb1 : 0 < b - 1 := by linarith
   have hk_pos : 0 < k := div_pos ha hb1
   set Q3 : E3 := v0_+(-k)•(v1_ - v0_)
   set q2 : E2 := p0_+(-k)•(p1_ - p0_)
   set U3 : E3 := v1_ - v0_
   set V3 : E3 := v2_ - v3_
   set u2 : E2 := p1_ - p0_
   set v2 : E2 := p2_ - p3_
   have hQ3_eq2 : Q3=v2_+(b / (b - 1))•(v3_ - v2_) := by
     have h32 : v3_ - v2_=(-a)•(v1_ - v0_)+(-(b - 1))•(v3_ - v0_) := by
       rw [show v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) by abel,hv2_];module
     have hv2_add : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
     have hmul1 : b / (b - 1)*(-a)=-(b*k) := by dsimp only [k];field_simp [hb1.ne']
     have hmul2 : b / (b - 1)*(-(b - 1))=-b := by field_simp [hb1.ne']
     have hcoeff : a - b*k=-k := by dsimp only [k];field_simp [hb1.ne'];ring
     dsimp only [Q3];rw [h32,hv2_add,smul_add,smul_smul,smul_smul,hmul1,hmul2,← hcoeff];module
   have hq2_eq2 : q2=p2_+(b / (b - 1))•(p3_ - p2_) := by
     have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(-(b - 1))•(p3_ - p0_) := by
       rw [show p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) by abel,hp2_];module
     have hp2_add : p2_=p0_+a•(p1_ - p0_)+b•(p3_ - p0_) := by rw [eq_add_of_sub_eq hp2_];abel
     have hmul1 : b / (b - 1)*(-a)=-(b*k) := by dsimp only [k];field_simp [hb1.ne']
     have hmul2 : b / (b - 1)*(-(b - 1))=-b := by field_simp [hb1.ne']
     have hcoeff : a - b*k=-k := by dsimp only [k];field_simp [hb1.ne'];ring
     dsimp only [q2];rw [h32,hp2_add,smul_add,smul_smul,smul_smul,hmul1,hmul2,← hcoeff];module
   have hd0q : dist d0_ q2=dist v4_ Q3 :=
     dist_to_collinear_eq (by rw [dist_comm p0_ p1_,dist_comm v0_ v1_];exact hdist01) (by rw [dist_comm,dist_comm v0_];exact hd0_0) (by rw [dist_comm,dist_comm v1_];exact hd0_1)
   have hd2q : dist d2_ q2=dist v4_ Q3 := by
     rw [hq2_eq2,hQ3_eq2];exact dist_to_collinear_eq hdist23 (by rw [dist_comm,dist_comm v2_];exact hd2_2) (by rw [dist_comm,dist_comm v3_];exact hd2_3)
   have hliQ : LinearIndependent ℝ ![U3,V3,v4_ - Q3] := by
     rw [Fintype.linearIndependent_iff];intro g hg
     rw [Fin.sum_univ_three] at hg
     simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
     have hV : V3=a•(v1_ - v0_)+(b - 1)•(v3_ - v0_) := by
       dsimp only [V3];have : v2_ - v3_=(v2_ - v0_) - (v3_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     have hW : v4_ - Q3=k•(v1_ - v0_)+(v4_ - v0_) := by dsimp only [Q3];rw [neg_smul];abel
     have hcomb : (g 0+a*g 1+k*g 2)•(v1_ - v0_)+((b - 1)*g 1)•(v3_ - v0_) +
         g 2•(v4_ - v0_)=0 := by
       rw [← hg,hV,hW];dsimp only [U3];module
     obtain ⟨hc0,hc1,hc2⟩ := hli_coeff _ _ _ hcomb
     have hg1 : g 1=0 := (mul_eq_zero.mp hc1).resolve_left hb1.ne'
     have hg0 : g 0=0 := by rw [hg1,hc2] at hc0;linarith
     intro i;fin_cases i <;> assumption
   have hU3_ne : U3 ≠ 0 := hliQ.ne_zero 0
   have hV3_ne : V3 ≠ 0 := hliQ.ne_zero 1
   have hW3_ne : v4_ - Q3 ≠ 0 := hliQ.ne_zero 2
   have hnu : ‖u2‖=‖U3‖ := by simpa [u2,U3,dist_eq_norm] using hdist01
   have hnv : ‖v2‖=‖V3‖ := by simpa [v2,V3,dist_eq_norm] using hdist23
   have hu2_ne : u2 ≠ 0 := norm_ne_zero_iff.mp (hnu ▸ norm_ne_zero_iff.mpr hU3_ne)
   have hv2_ne : v2 ≠ 0 := norm_ne_zero_iff.mp (hnv ▸ norm_ne_zero_iff.mpr hV3_ne)
   have hnd0 : ‖d0_ - q2‖=‖v4_ - Q3‖ := by simpa [dist_eq_norm] using hd0q
   have hnd2 : ‖d2_ - q2‖=‖v4_ - Q3‖ := by simpa [dist_eq_norm] using hd2q
   have hd0q_ne : d0_ - q2 ≠ 0 := norm_ne_zero_iff.mp (hnd0 ▸ norm_ne_zero_iff.mpr hW3_ne)
   have hd2q_ne : d2_ - q2 ≠ 0 := norm_ne_zero_iff.mp (hnd2 ▸ norm_ne_zero_iff.mpr hW3_ne)
   have hp0q : p0_ - q2=k•u2 := by dsimp only [q2,u2];rw [neg_smul];abel
   have hp1q : p1_ - q2=(k+1)•u2 := by dsimp only [q2,u2];rw [add_smul,one_smul,neg_smul];abel
   have hp2q : p2_ - q2=(b / (b - 1))•v2 := by
     rw [hq2_eq2];dsimp only [v2];rw [smul_sub,smul_sub];abel
   have hp3q : p3_ - q2=(1 / (b - 1))•v2 := by
     rw [hq2_eq2];dsimp only [v2]
     have h1 : p3_ - (p2_+(b / (b - 1))•(p3_ - p2_))=(b / (b - 1) - 1)•(p2_ - p3_) := by module
     have h2 : b / (b - 1) - 1=1 / (b - 1) := by field_simp [hb1.ne'];ring
     rw [h1,h2]
   have huv : inner ℝ u2 v2=inner ℝ U3 V3 := by
     have hv2' : v2=a•(p1_ - p0_)+(b - 1)•(p3_ - p0_) := by
       dsimp only [v2];have : p2_ - p3_=(p2_ - p0_) - (p3_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul];abel
     have hV3' : V3=a•(v1_ - v0_)+(b - 1)•(v3_ - v0_) := by
       dsimp only [V3];have : v2_ - v3_=(v2_ - v0_) - (v3_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     rw [hv2',hV3'];dsimp only [u2,U3]
     rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,inner_smul_right]
     rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hbase_in,show ‖p1_ - p0_‖=‖v1_ - v0_‖ by simpa [dist_eq_norm] using hdist01]
   have hud0 : inner ℝ u2 (d0_ - q2)=inner ℝ U3 (v4_ - Q3) := by
     have hv0Q : v0_ - Q3=k•U3 := by dsimp only [Q3,U3];rw [neg_smul];abel
     have h1 : inner ℝ (p0_ - q2) (d0_ - q2)=inner ℝ (v0_ - Q3) (v4_ - Q3) := by
       refine inner_of_dist ?_ hd0q (by rw [dist_comm p0_ d0_,dist_comm v0_ v4_];exact hd0_0)
       rw [dist_eq_norm,dist_eq_norm,hp0q,hv0Q,norm_smul,norm_smul,hnu]
     rw [hp0q,hv0Q,inner_smul_left,inner_smul_left] at h1
     simp only [conj_trivial] at h1
     exact mul_left_cancel₀ hk_pos.ne' h1
   have hvd2 : inner ℝ v2 (d2_ - q2)=inner ℝ V3 (v4_ - Q3) := by
     have hv2Q : v2_ - Q3=(b / (b - 1))•V3 := by rw [hQ3_eq2];dsimp only [V3];rw [smul_sub,smul_sub];abel
     have h1 : inner ℝ (p2_ - q2) (d2_ - q2)=inner ℝ (v2_ - Q3) (v4_ - Q3) := by
       refine inner_of_dist ?_ hd2q (by rw [dist_comm p2_ d2_,dist_comm v2_ v4_];exact hd2_2)
       rw [dist_eq_norm,dist_eq_norm,hp2q,hv2Q,norm_smul,norm_smul,hnv]
     rw [hp2q,hv2Q,inner_smul_left,inner_smul_left] at h1
     simp only [conj_trivial] at h1
     exact mul_left_cancel₀ (div_ne_zero hb.ne' hb1.ne') h1
   have hduv_eq : det2 u2 v2=(b - 1)*det2 (p1_ - p0_) (p3_ - p0_) := by
     have hv2' : v2=a•(p1_ - p0_)+(b - 1)•(p3_ - p0_) := by
       dsimp only [v2];have : p2_ - p3_=(p2_ - p0_) - (p3_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul];abel
     dsimp only [u2];rw [hv2',det2_add_right,det2_smul_right,det2_smul_right,det2_self];ring
   have hduv_ne : det2 u2 v2 ≠ 0 := by rw [hduv_eq];exact mul_ne_zero hb1.ne' hdet0
   have hd_u2_d0 : det2 u2 (d0_ - q2)=det2 (p1_ - p0_) (d0_ - p0_) := by
     have h1 : d0_ - q2=(d0_ - p0_)+k•(p1_ - p0_) := by dsimp only [q2];rw [neg_smul];abel
     dsimp only [u2];rw [h1,det2_add_right,det2_smul_right,det2_self];ring
   have hd_v2_d2 : det2 v2 (d2_ - q2)=-det2 (p3_ - p2_) (d2_ - p2_) := by
     have h1 : d2_ - q2=(d2_ - p2_)+(-(b / (b - 1)))•(p3_ - p2_) := by rw [hq2_eq2,neg_smul];abel
     have hv2' : v2=(-1 : ℝ)•(p3_ - p2_) := by dsimp only [v2];rw [neg_smul,one_smul];abel
     rw [hv2',h1,det2_smul_left,det2_add_right,det2_smul_right,det2_self];ring
   have hdet_32_02 : det2 (p3_ - p2_) (p0_ - p2_)=a*det2 (p1_ - p0_) (p3_ - p0_) := by
     have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_,sub_smul,one_smul,neg_smul];abel
     have h02 : p0_ - p2_=(-a)•(p1_ - p0_)+(-b)•(p3_ - p0_) := by
       have : p0_ - p2_=-(p2_ - p0_) := by abel
       rw [this,hp2_,neg_add,← neg_smul,← neg_smul]
     rw [h32,h02,det2_add_left,det2_add_right,det2_add_right,det2_smul_left,det2_smul_left,
       det2_smul_left,det2_smul_left,det2_smul_right,det2_smul_right,det2_smul_right,
       det2_smul_right,det2_self,det2_self,det2_symm (p3_ - p0_) (p1_ - p0_)]
     ring
   have hopp1 : det2 u2 v2*det2 u2 (d0_ - q2) < 0 := by
     rw [hduv_eq,hd_u2_d0]
     have : (b - 1)*det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0_ - p0_) =
         (b - 1)*(det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0_ - p0_)) := by ring
     rw [this];exact mul_neg_of_pos_of_neg hb1 hsign0
   have hopp2 : 0 < det2 u2 v2*det2 v2 (d2_ - q2) := by
     rw [hduv_eq,hd_v2_d2]
     rw [hdet_32_02] at hsign2
     have hneg : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p3_ - p2_) (d2_ - p2_) < 0 := by nlinarith only [hsign2,ha]
     nlinarith only [hneg,hb1]
   exact quad_opp_cone_finish hk_pos (by linarith) (div_pos hb hb1) (div_pos one_pos hb1)
     hU3_ne hV3_ne hW3_ne hu2_ne hv2_ne hd0q_ne hd2q_ne hliQ
     hp0q hp1q hp2q hp3q hnu hnv huv hud0 hvd2 hnd0 hnd2 hduv_ne hopp1 hopp2
private lemma mem_intrinsicInterior_pos_linear {P F : Set E3} (hFP : F ⊆ P)
   (L : E3 →L[ℝ] ℝ) (c : ℝ) (hnonneg : ∀ y ∈ F,0 <= L y+c)
   {x w0 w1 : E3} (hx : x ∈ intrinsicInterior ℝ F) (hw0_ : w0 ∈ F) (hw1_ : w1 ∈ F)
   (hLw : L (w1 - w0) < 0) :
   0 < L x+c := by
 have hxF : x ∈ F := intrinsicInterior_subset hx
 rcases lt_or_eq_of_le (hnonneg x hxF) with hpos | hzero
 · exact hpos
 · exfalso
   rw [mem_intrinsicInterior] at hx
   rcases hx with ⟨y,hy_int,hy_eq⟩
   let S := affineSpan ℝ F
   obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
   let d : E3 := w1 - w0
   let t : ℝ := ε / (2*(‖d‖+1))
   have ht_pos : 0 < t := div_pos hε (by positivity)
   have hmem_S : x+t•d ∈ S := by
     have hd_dir : d ∈ S.direction := by
       dsimp only [d];rw [← vsub_eq_sub]
       exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw1_) (subset_affineSpan ℝ _ hw0_)
     have : t•d +ᵥ x ∈ S := AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hd_dir) (hy_eq ▸ y.2)
     rwa [vadd_eq_add,add_comm] at this
   let z : S := ⟨x+t•d,hmem_S⟩
   have hz_ball : z ∈ Metric.ball y ε := by
     rw [Metric.mem_ball,Subtype.dist_eq,hy_eq,dist_eq_norm,add_sub_cancel_left,
       norm_smul,Real.norm_of_nonneg ht_pos.le]
     dsimp only [t];rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];nlinarith [norm_nonneg d]
   have hzF : (z : E3) ∈ F := hball hz_ball
   have hnn := hnonneg (x+t•d) hzF
   rw [map_add,map_smul,smul_eq_mul] at hnn
   have : L x+c=0 := hzero.symm
   have hneg : t*L d < 0 := mul_neg_of_pos_of_neg ht_pos hLw
   linarith
private lemma quad_coords_exist {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_)) :
   ∃ (cx cy cz : E3 →L[ℝ] ℝ),
     (∀ q : E3,q=v0_+cx (q - v0_)•(v1_ - v0_)+cy (q - v0_)•(v3_ - v0_)+cz (q - v0_)•(v4_ - v0_)) ∧
     cx (v1_ - v0_)=1 /\ cy (v1_ - v0_)=0 /\ cz (v1_ - v0_)=0 ∧
     cx (v3_ - v0_)=0 /\ cy (v3_ - v0_)=1 /\ cz (v3_ - v0_)=0 ∧
     cx (v4_ - v0_)=0 /\ cy (v4_ - v0_)=0 /\ cz (v4_ - v0_)=1 ∧
     cx (v2_ - v0_)=a /\ cy (v2_ - v0_)=b /\ cz (v2_ - v0_)=0 := by
 let B : Module.Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
 let cx : E3 →L[ℝ] ℝ := (B.coord 0).toContinuousLinearMap
 let cy : E3 →L[ℝ] ℝ := (B.coord 1).toContinuousLinearMap
 let cz : E3 →L[ℝ] ℝ := (B.coord 2).toContinuousLinearMap
 have hB0 : B 0=v1_ - v0_ := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
 have hB1 : B 1=v3_ - v0_ := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
 have hB2 : B 2=v4_ - v0_ := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
 have hX1 : cx (v1_ - v0_)=1 := by change B.repr (v1_ - v0_) 0=1;rw [← hB0,B.repr_self];simp
 have hY1 : cy (v1_ - v0_)=0 := by change B.repr (v1_ - v0_) 1=0;rw [← hB0,B.repr_self];simp
 have hZ1 : cz (v1_ - v0_)=0 := by change B.repr (v1_ - v0_) 2=0;rw [← hB0,B.repr_self];simp
 have hX3 : cx (v3_ - v0_)=0 := by change B.repr (v3_ - v0_) 0=0;rw [← hB1,B.repr_self];simp
 have hY3 : cy (v3_ - v0_)=1 := by change B.repr (v3_ - v0_) 1=1;rw [← hB1,B.repr_self];simp
 have hZ3 : cz (v3_ - v0_)=0 := by change B.repr (v3_ - v0_) 2=0;rw [← hB1,B.repr_self];simp
 have hX4 : cx (v4_ - v0_)=0 := by change B.repr (v4_ - v0_) 0=0;rw [← hB2,B.repr_self];simp
 have hY4 : cy (v4_ - v0_)=0 := by change B.repr (v4_ - v0_) 1=0;rw [← hB2,B.repr_self];simp
 have hZ4 : cz (v4_ - v0_)=1 := by change B.repr (v4_ - v0_) 2=1;rw [← hB2,B.repr_self];simp
 refine ⟨cx,cy,cz,fun q => ?_,hX1,hY1,hZ1,hX3,hY3,hZ3,hX4,hY4,hZ4,?_,?_,?_⟩
 · have htot := B.sum_repr (q - v0_);rw [Fin.sum_univ_three,hB0,hB1,hB2] at htot
   change q=v0_+B.repr (q - v0_) 0•(v1_ - v0_)+B.repr (q - v0_) 1•(v3_ - v0_)+B.repr (q - v0_) 2•(v4_ - v0_)
   calc q=v0_+(q - v0_) := by abel
     _=v0_+(B.repr (q - v0_) 0•(v1_ - v0_)+B.repr (q - v0_) 1•(v3_ - v0_)+B.repr (q - v0_) 2•(v4_ - v0_)) := by rw [htot]
     _=_ := by abel
 · rw [hv2_,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hX1,hX3];ring
 · rw [hv2_,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hY1,hY3];ring
 · rw [hv2_,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hZ1,hZ3];ring
private lemma quad_pyramid_hrep {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=v0_+cx (q - v0_)•(v1_ - v0_)+cy (q - v0_)•(v3_ - v0_)+cz (q - v0_)•(v4_ - v0_))
   (hX1 : cx (v1_ - v0_)=1) (hY1 : cy (v1_ - v0_)=0) (hZ1 : cz (v1_ - v0_)=0)
   (hX3 : cx (v3_ - v0_)=0) (hY3 : cy (v3_ - v0_)=1) (hZ3 : cz (v3_ - v0_)=0)
   (hX4 : cx (v4_ - v0_)=0) (hY4 : cy (v4_ - v0_)=0) (hZ4 : cz (v4_ - v0_)=1)
   (hX2 : cx (v2_ - v0_)=a) (hY2 : cy (v2_ - v0_)=b) (hZ2 : cz (v2_ - v0_)=0) :
   let P : Set E3 := convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - v0_)
   let Y : E3 -> ℝ := fun q => cy (q - v0_)
   let Z : E3 -> ℝ := fun q => cz (q - v0_)
   let f0 : E3 -> ℝ := fun q => Y q
   let f1 : E3 -> ℝ := fun q => b*(1 - X q - Z q)+(a - 1)*Y q
   let f2 : E3 -> ℝ := fun q => a*(1 - Y q - Z q)+(b - 1)*X q
   let f3 : E3 -> ℝ := fun q => X q
   let f4 : E3 -> ℝ := fun q => Z q
   let F : Fin 5 -> Set E3 := ![{q ∈ P | f0 q=0},{q ∈ P | f1 q=0},{q ∈ P | f2 q=0},{q ∈ P | f3 q=0},{q ∈ P | f4 q=0}]
   (∀ q : E3,q ∈ P ↔ 0 <= f0 q /\ 0 <= f1 q /\ 0 <= f2 q /\ 0 <= f3 q /\ 0 <= f4 q) ∧
   (∀ k : Fin 5,F k ∈ faces P 2) ∧
   Function.Injective F := by
 classical
 intro P X Y Z f0 f1 f2 f3 f4 F
 change ∀ q : E3,q=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) at hcoord
 change X v1_=1 at hX1;change Y v1_=0 at hY1;change Z v1_=0 at hZ1
 change X v3_=0 at hX3;change Y v3_=1 at hY3;change Z v3_=0 at hZ3
 change X v4_=0 at hX4;change Y v4_=0 at hY4;change Z v4_=1 at hZ4
 change X v2_=a at hX2;change Y v2_=b at hY2;change Z v2_=0 at hZ2
 have hX0 : X v0_=0 := by simp [X]
 have hY0 : Y v0_=0 := by simp [Y]
 have hZ0 : Z v0_=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy
 let L1 : E3 →L[ℝ] ℝ := (-b)•cx+(a - 1)•cy+(-b)•cz
 let L2 : E3 →L[ℝ] ℝ := (b - 1)•cx+(-a)•cy+(-a)•cz
 let L3 : E3 →L[ℝ] ℝ := cx
 let L4 : E3 →L[ℝ] ℝ := cz
 have hf0_eq : ∀ q,f0 q=L0 q+(-L0 v0_) := fun q => by simp [f0,L0,Y,map_sub];ring
 have hf1_eq : ∀ q,f1 q=L1 q+(b - L1 v0_) := fun q => by simp [f1,L1,X,Y,Z,map_sub];ring
 have hf2_eq : ∀ q,f2 q=L2 q+(a - L2 v0_) := fun q => by simp [f2,L2,X,Y,Z,map_sub];ring
 have hf3_eq : ∀ q,f3 q=L3 q+(-L3 v0_) := fun q => by simp [f3,L3,X,map_sub];ring
 have hf4_eq : ∀ q,f4 q=L4 q+(-L4 v0_) := fun q => by simp [f4,L4,Z,map_sub];ring
 have hmemP_iff : ∀ q : E3,q ∈ P ↔ 0 <= f0 q /\ 0 <= f1 q /\ 0 <= f2 q /\ 0 <= f3 q /\ 0 <= f4 q := by
   intro q
   constructor
   · intro hq
     have hconv_set : Convex ℝ {z : E3 | 0 <= f0 z /\ 0 <= f1 z /\ 0 <= f2 z /\ 0 <= f3 z /\ 0 <= f4 z} := by
       have hlin_conv : ∀ (L : E3 →L[ℝ] ℝ) (c : ℝ),Convex ℝ {z : E3 | 0 <= L z+c} := fun L c x hx y hy r s hr hs hrs => by
         change 0 <= L (r•x+s•y)+c
         rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
         have h1 : r*L x+s*L y+c=r*(L x+c)+s*(L y+c) := by
           calc r*L x+s*L y+c=r*L x+s*L y+(r+s)*c := by rw [hrs,one_mul]
             _=_ := by ring
         rw [h1];nlinarith [show 0 <= L x+c from hx,show 0 <= L y+c from hy]
       have h0 := hlin_conv L0 (-L0 v0_)
       have h1 := hlin_conv L1 (b - L1 v0_)
       have h2 := hlin_conv L2 (a - L2 v0_)
       have h3 := hlin_conv L3 (-L3 v0_)
       have h4 := hlin_conv L4 (-L4 v0_)
       intro x hx y hy r s hr hs hrs
       refine ⟨?_,?_,?_,?_,?_⟩
       · rw [hf0_eq];exact h0 (show 0 <= L0 x+(-L0 v0_) by rw [← hf0_eq];exact hx.1) (show 0 <= L0 y+(-L0 v0_) by rw [← hf0_eq];exact hy.1) hr hs hrs
       · rw [hf1_eq];exact h1 (show 0 <= L1 x+(b - L1 v0_) by rw [← hf1_eq];exact hx.2.1) (show 0 <= L1 y+(b - L1 v0_) by rw [← hf1_eq];exact hy.2.1) hr hs hrs
       · rw [hf2_eq];exact h2 (show 0 <= L2 x+(a - L2 v0_) by rw [← hf2_eq];exact hx.2.2.1) (show 0 <= L2 y+(a - L2 v0_) by rw [← hf2_eq];exact hy.2.2.1) hr hs hrs
       · rw [hf3_eq];exact h3 (show 0 <= L3 x+(-L3 v0_) by rw [← hf3_eq];exact hx.2.2.2.1) (show 0 <= L3 y+(-L3 v0_) by rw [← hf3_eq];exact hy.2.2.2.1) hr hs hrs
       · rw [hf4_eq];exact h4 (show 0 <= L4 x+(-L4 v0_) by rw [← hf4_eq];exact hx.2.2.2.2) (show 0 <= L4 y+(-L4 v0_) by rw [← hf4_eq];exact hy.2.2.2.2) hr hs hrs
     have hsub : P ⊆ {z : E3 | 0 <= f0 z /\ 0 <= f1 z /\ 0 <= f2 z /\ 0 <= f3 z /\ 0 <= f4 z} := by
       refine convexHull_min ?_ hconv_set
       rintro _ (rfl | rfl | rfl | rfl | rfl)
       · exact ⟨by simp [f0,hY0],by simp [f1,hX0,hY0,hZ0];linarith,by simp [f2,hX0,hY0,hZ0];linarith,
           by simp [f3,hX0],by simp [f4,hZ0]⟩
       · exact ⟨by simp [f0,hY1],by simp [f1,hX1,hY1,hZ1],by simp [f2,hX1,hY1,hZ1];linarith,
           by simp [f3,hX1],by simp [f4,hZ1]⟩
       · exact ⟨by simp [f0,hY2];linarith,by simp [f1,hX2,hY2,hZ2];ring_nf;norm_num,
           by simp [f2,hX2,hY2,hZ2];ring_nf;norm_num,by simp [f3,hX2];linarith,by simp [f4,hZ2]⟩
       · exact ⟨by simp [f0,hY3],by simp [f1,hX3,hY3,hZ3];linarith,by simp [f2,hX3,hY3,hZ3],
           by simp [f3,hX3],by simp [f4,hZ3]⟩
       · exact ⟨by simp [f0,hY4],by simp [f1,hX4,hY4,hZ4],by simp [f2,hX4,hY4,hZ4],
           by simp [f3,hX4],by simp [f4,hZ4]⟩
     exact hsub hq
   · rintro ⟨h0,h1,h2,h3,h4⟩
     by_cases hdiag : a*Y q <= b*X q
     · -- q in conv{v0,v1,v2,v4}
       let w : Fin 4 -> ℝ := ![f1 q / b,(b*X q - a*Y q) / b,Y q / b,Z q]
       let u : Fin 4 -> E3 := ![v0_,v1_,v2_,v4_]
       have hnn : ∀ i : Fin 4,0 <= w i := fun i => by
         fin_cases i
         · exact div_nonneg h1 hb.le
         · exact div_nonneg (by linarith) hb.le
         · exact div_nonneg h0 hb.le
         · exact h4
       have hsum : ∑ i : Fin 4,w i=1 := by
         rw [Fin.sum_univ_four];simp only [w,f1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];field_simp [hb.ne'];ring
       have hrepr : ∑ i : Fin 4,w i•u i=q := by
         rw [Fin.sum_univ_four];simp only [w,u,f1,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
         have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
         have hsum' : (b*(1 - X q - Z q)+(a - 1)*Y q) / b+(b*X q - a*Y q) / b+Y q / b+Z q=1 := by
           field_simp [hb.ne'];ring
         have hx' : (b*X q - a*Y q) / b+(Y q / b)*a=X q := by field_simp [hb.ne'];ring
         have hy' : (Y q / b)*b=Y q := by field_simp [hb.ne']
         conv_rhs => rw [hcoord q]
         rw [hv2']
         calc ((b*(1 - X q - Z q)+(a - 1)*Y q) / b)•v0_ +
               ((b*X q - a*Y q) / b)•v1_+(Y q / b)•(v0_+a•(v1_ - v0_)+b•(v3_ - v0_))+Z q•v4_
            =((b*(1 - X q - Z q)+(a - 1)*Y q) / b+(b*X q - a*Y q) / b+Y q / b+Z q)•v0_ +
               ((b*X q - a*Y q) / b+(Y q / b)*a)•(v1_ - v0_)+((Y q / b)*b)•(v3_ - v0_)+Z q•(v4_ - v0_) := by
               module
           _=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) := by
               rw [hsum',hx',hy',one_smul]
       have hcm := (convex_convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)).sum_mem
         (t := Finset.univ) (w := w) (z := u) (fun i _ => hnn i) hsum
         (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [u]))
       rw [hrepr] at hcm;simpa using hcm
     · -- q in conv{v0,v3,v2,v4}
       push Not at hdiag
       let w : Fin 4 -> ℝ := ![f2 q / a,(a*Y q - b*X q) / a,X q / a,Z q]
       let u : Fin 4 -> E3 := ![v0_,v3_,v2_,v4_]
       have hnn : ∀ i : Fin 4,0 <= w i := fun i => by
         fin_cases i
         · exact div_nonneg h2 ha.le
         · exact div_nonneg (by linarith) ha.le
         · exact div_nonneg h3 ha.le
         · exact h4
       have hsum : ∑ i : Fin 4,w i=1 := by
         rw [Fin.sum_univ_four];simp only [w,f2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];field_simp [ha.ne'];ring
       have hrepr : ∑ i : Fin 4,w i•u i=q := by
         rw [Fin.sum_univ_four];simp only [w,u,f2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
         have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
         have hsum' : (a*(1 - Y q - Z q)+(b - 1)*X q) / a+(a*Y q - b*X q) / a+X q / a+Z q=1 := by
           field_simp [ha.ne'];ring
         have hx' : (X q / a)*a=X q := by field_simp [ha.ne']
         have hy' : (a*Y q - b*X q) / a+(X q / a)*b=Y q := by field_simp [ha.ne'];ring
         conv_rhs => rw [hcoord q]
         rw [hv2']
         calc ((a*(1 - Y q - Z q)+(b - 1)*X q) / a)•v0_ +
               ((a*Y q - b*X q) / a)•v3_+(X q / a)•(v0_+a•(v1_ - v0_)+b•(v3_ - v0_))+Z q•v4_
            =((a*(1 - Y q - Z q)+(b - 1)*X q) / a+(a*Y q - b*X q) / a+X q / a+Z q)•v0_ +
               ((X q / a)*a)•(v1_ - v0_)+((a*Y q - b*X q) / a+(X q / a)*b)•(v3_ - v0_)+Z q•(v4_ - v0_) := by
               module
           _=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) := by
               rw [hsum',hx',hy',one_smul]
       have hcm := (convex_convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)).sum_mem
         (t := Finset.univ) (w := w) (z := u) (fun i _ => hnn i) hsum
         (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [u]))
       rw [hrepr] at hcm;simpa using hcm
 have hv_memP : ∀ z ∈ ({v0_,v1_,v2_,v3_,v4_} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hexp_zero : ∀ (L : E3 →L[ℝ] ℝ) (c : ℝ) (q0_ : E3),q0_ ∈ P -> L q0_+c=0 →
     (∀ q ∈ P,0 <= L q+c) -> IsExposed ℝ P {q ∈ P | L q+c=0} := fun L c q0_ hq0P_ hq00 hnn _ => by
   refine ⟨-L,?_⟩
   ext q;simp only [Set.mem_ofPred_eq,ContinuousLinearMap.neg_apply]
   constructor
   · rintro ⟨hqP,hq0⟩;refine ⟨hqP,fun y hyP => ?_⟩;linarith [hnn y hyP]
   · rintro ⟨hqP,hmax⟩
     have h1 := hmax q0_ hq0P_
     have h2 := hnn q hqP
     exact ⟨hqP,by linarith⟩
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(v1_ - v0_)+r2_•(v3_ - v0_)+r3•(v4_ - v0_)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![v1_ - v0_,v3_ - v0_,v4_ - v0_] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hfinrank2 : ∀ {Sset : Set E3} {p q r : E3},p ∈ Sset -> q ∈ Sset -> r ∈ Sset →
     LinearIndependent ℝ ![q - p,r - p] →
     (∀ z ∈ Sset,z - p ∈ Submodule.span ℝ (Set.range ![q - p,r - p])) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=2 := by
   intro Sset p q r hp hq hr hli2 hsub
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![q - p,r - p]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le]
       rintro _ ⟨x,hx,y,hy,rfl⟩;change x -ᵥ y ∈ _;rw [vsub_eq_sub,show x - y=(x - p) - (y - p) by abel]
       exact Submodule.sub_mem _ (hsub x hx) (hsub y hy)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe]
       fin_cases i
       · exact vsub_mem_vectorSpan ℝ hq hp
       · exact vsub_mem_vectorSpan ℝ hr hp
   rw [heq,finrank_span_eq_card hli2];simp
 have hfinrank1 : ∀ {Sset : Set E3} {p q : E3},p ∈ Sset -> q ∈ Sset -> q ≠ p →
     (∀ z ∈ Sset,∃ t : ℝ,z=(1 - t)•p+t•q) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=1 := by
   intro Sset p q hp hq hpq hparam
   have hli1 : LinearIndependent ℝ ![q - p] := by
     rw [Fintype.linearIndependent_iff];intro g hg i
     rw [Fin.sum_univ_one] at hg;fin_cases i
     exact (smul_eq_zero.mp hg).resolve_right (snz hpq)
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![q - p]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le]
       rintro _ ⟨x,hx,y,hy,rfl⟩;change x -ᵥ y ∈ _;rw [vsub_eq_sub]
       obtain ⟨tx,rfl⟩ := hparam x hx;obtain ⟨ty,rfl⟩ := hparam y hy
       have : ((1 - tx)•p+tx•q) - ((1 - ty)•p+ty•q)=(tx - ty)•(q - p) := by module
       rw [this];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;fin_cases i
       exact vsub_mem_vectorSpan ℝ hq hp
   rw [heq,finrank_span_eq_card hli1];simp
 have hli_01_04 : LinearIndependent ℝ ![v1_ - v0_,v4_ - v0_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have ⟨h1,_,h3⟩ := hli_coeff (g 0) 0 (g 1) (by simpa using hg)
   intro i;fin_cases i <;> assumption
 have hli_03_04 : LinearIndependent ℝ ![v3_ - v0_,v4_ - v0_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have ⟨_,h2,h3⟩ := hli_coeff 0 (g 0) (g 1) (by simpa using hg)
   intro i;fin_cases i <;> assumption
 have hli_01_03 : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have ⟨h1,h2,_⟩ := hli_coeff (g 0) (g 1) 0 (by simpa using hg)
   intro i;fin_cases i <;> assumption
 have hli_12_14 : LinearIndependent ℝ ![v2_ - v1_,v4_ - v1_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have hv21 : v2_ - v1_=(a - 1)•(v1_ - v0_)+b•(v3_ - v0_) := by
     have : v2_ - v1_=(v2_ - v0_) - (v1_ - v0_) := by abel
     rw [this,hv2_,sub_smul,one_smul];abel
   have hv41 : v4_ - v1_=(-1 : ℝ)•(v1_ - v0_)+(v4_ - v0_) := by rw [neg_smul,one_smul];abel
   have hcomb : ((a - 1)*g 0 - g 1)•(v1_ - v0_)+(b*g 0)•(v3_ - v0_)+g 1•(v4_ - v0_)=0 := by
     rw [← hg,hv21,hv41];simp only [Matrix.cons_val_zero,Matrix.cons_val_one];module
   obtain ⟨_,h2,h3⟩ := hli_coeff _ _ _ hcomb
   have hg0 : g 0=0 := (mul_eq_zero.mp h2).resolve_left hb.ne'
   intro i;fin_cases i <;> assumption
 have hli_23_24 : LinearIndependent ℝ ![v3_ - v2_,v4_ - v2_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have hv32 : v3_ - v2_=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
     have : v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) := by abel
     rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
   have hv42 : v4_ - v2_=(-a)•(v1_ - v0_)+(-b)•(v3_ - v0_)+(v4_ - v0_) := by
     have : v4_ - v2_=(v4_ - v0_) - (v2_ - v0_) := by abel
     rw [this,hv2_,neg_smul,neg_smul];abel
   have hcomb : (-a*g 0 - a*g 1)•(v1_ - v0_)+((1 - b)*g 0 - b*g 1)•(v3_ - v0_)+g 1•(v4_ - v0_)=0 := by
     rw [← hg,hv32,hv42];simp only [Matrix.cons_val_zero,Matrix.cons_val_one];module
   obtain ⟨h1,_,h3⟩ := hli_coeff _ _ _ hcomb
   have hg0 : g 0=0 := by rw [h3] at h1;exact (mul_eq_zero.mp (by linarith : a*g 0=0)).resolve_left ha.ne'
   intro i;fin_cases i <;> assumption
 have hv10 : v1_ ≠ v0_ := fun h => by have := hli_01_03.ne_zero 0;simp [h] at this
 have hv30 : v3_ ≠ v0_ := fun h => by have := hli_01_03.ne_zero 1;simp [h] at this
 have hv40 : v4_ ≠ v0_ := fun h => by have := hli_01_04.ne_zero 1;simp [h] at this
 have hv21 : v2_ ≠ v1_ := fun h => by have := hli_12_14.ne_zero 0;simp [h] at this
 have hv41 : v4_ ≠ v1_ := fun h => by have := hli_12_14.ne_zero 1;simp [h] at this
 have hv32 : v3_ ≠ v2_ := fun h => by have := hli_23_24.ne_zero 0;simp [h] at this
 have hv42 : v4_ ≠ v2_ := fun h => by have := hli_23_24.ne_zero 1;simp [h] at this
 have hv43 : v4_ ≠ v3_ := fun h => by
   have ⟨_,h2,h3⟩ := hli_coeff 0 (-1) 1 (by simp [h])
   linarith
 have hv03 : v0_ ≠ v3_ := hv30.symm
 have hF_mem : ∀ k : Fin 5,F k ∈ faces P 2 := fun k => by
   fin_cases k
   · -- F 0={q ∈ P | f0 q=0} (v0,v1,v4)
     have hv0F : v0_ ∈ F 0 := ⟨hv_memP _ (by simp),by simp [f0,hY0]⟩
     have hv1F : v1_ ∈ F 0 := ⟨hv_memP _ (by simp),by simp [f0,hY1]⟩
     have hv4F : v4_ ∈ F 0 := ⟨hv_memP _ (by simp),by simp [f0,hY4]⟩
     refine ⟨(by simpa [F,hf0_eq] using hexp_zero L0 (-L0 v0_) v0_ (hv_memP _ (by simp)) (by rw [← hf0_eq];simp [f0,hY0]) (fun q hq => by rw [← hf0_eq];exact ((hmemP_iff q).mp hq).1)),
       ⟨v0_,hv0F⟩,hfinrank2 hv0F hv1F hv4F hli_01_04 fun z hz => ?_⟩
     have hYz : Y z=0 := hz.2
     have : z - v0_=X z•(v1_ - v0_)+Z z•(v4_ - v0_) := by
       conv_lhs => rw [hcoord z]
       rw [hYz,zero_smul];abel
     rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
       (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
   · -- F 1={q ∈ P | f1 q=0} (v1,v2,v4)
     have hv1F : v1_ ∈ F 1 := ⟨hv_memP _ (by simp),by simp [f1,hX1,hY1,hZ1]⟩
     have hv2F : v2_ ∈ F 1 := ⟨hv_memP _ (by simp),by simp [f1,hX2,hY2,hZ2];ring⟩
     have hv4F : v4_ ∈ F 1 := ⟨hv_memP _ (by simp),by simp [f1,hX4,hY4,hZ4]⟩
     refine ⟨(by simpa [F,hf1_eq] using hexp_zero L1 (b - L1 v0_) v1_ (hv_memP _ (by simp)) (by rw [← hf1_eq];simp [f1,hX1,hY1,hZ1]) (fun q hq => by rw [← hf1_eq];exact ((hmemP_iff q).mp hq).2.1)),
       ⟨v1_,hv1F⟩,hfinrank2 hv1F hv2F hv4F hli_12_14 fun z hz => ?_⟩
     have hf1z : b*(1 - X z - Z z)+(a - 1)*Y z=0 := hz.2
     have hXz : X z - 1=(a - 1)*(Y z / b) - Z z := by field_simp [hb.ne'];linarith
     have hv21' : v2_ - v1_=(a - 1)•(v1_ - v0_)+b•(v3_ - v0_) := by
       have : v2_ - v1_=(v2_ - v0_) - (v1_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     have : z - v1_=(Y z / b)•(v2_ - v1_)+Z z•(v4_ - v1_) := by
       have h1 : z - v1_=(X z - 1)•(v1_ - v0_)+Y z•(v3_ - v0_)+Z z•(v4_ - v0_) := by
         conv_lhs => rw [hcoord z]
         module
       have h41 : v4_ - v1_=(v4_ - v0_) - (v1_ - v0_) := by abel
       have hcomb : (X z - 1)•(v1_ - v0_)+((Y z / b)*b)•(v3_ - v0_)+Z z•(v4_ - v0_) =
           (Y z / b)•(v2_ - v1_)+Z z•(v4_ - v1_) := by
         rw [hXz,hv21',h41];module
       have hyb : (Y z / b)*b=Y z := by field_simp [hb.ne']
       rw [hyb] at hcomb
       rw [h1];exact hcomb
     rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
       (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
   · -- F 2={q ∈ P | f2 q=0} (v2,v3,v4)
     have hv2F : v2_ ∈ F 2 := ⟨hv_memP _ (by simp),by simp [f2,hX2,hY2,hZ2];ring⟩
     have hv3F : v3_ ∈ F 2 := ⟨hv_memP _ (by simp),by simp [f2,hX3,hY3,hZ3]⟩
     have hv4F : v4_ ∈ F 2 := ⟨hv_memP _ (by simp),by simp [f2,hX4,hY4,hZ4]⟩
     refine ⟨(by simpa [F,hf2_eq] using hexp_zero L2 (a - L2 v0_) v3_ (hv_memP _ (by simp)) (by rw [← hf2_eq];simp [f2,hX3,hY3,hZ3]) (fun q hq => by rw [← hf2_eq];exact ((hmemP_iff q).mp hq).2.2.1)),
       ⟨v2_,hv2F⟩,hfinrank2 hv2F hv3F hv4F hli_23_24 fun z hz => ?_⟩
     have hf2z : a*(1 - Y z - Z z)+(b - 1)*X z=0 := hz.2
     have hYz : Y z - b=(1 - b)*(1 - X z / a - Z z) - b*Z z := by field_simp [ha.ne'];linarith
     have hv32' : v3_ - v2_=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
       have : v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
     have hv42' : v4_ - v2_=(-a)•(v1_ - v0_)+(-b)•(v3_ - v0_)+(v4_ - v0_) := by
       have : v4_ - v2_=(v4_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,neg_smul,neg_smul];abel
     have : z - v2_=(1 - X z / a - Z z)•(v3_ - v2_)+Z z•(v4_ - v2_) := by
       have h1 : z - v2_=(X z - a)•(v1_ - v0_)+(Y z - b)•(v3_ - v0_)+Z z•(v4_ - v0_) := by
         have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
         conv_lhs => rw [hcoord z,hv2']
         module
       have hx_eq : X z - a=(1 - X z / a - Z z)*(-a)+Z z*(-a) := by field_simp [ha.ne'];ring
       rw [h1,hYz,hx_eq,hv32',hv42'];module
     rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
       (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
   · -- F 3={q ∈ P | f3 q=0} (v3,v0,v4)
     have hv0F : v0_ ∈ F 3 := ⟨hv_memP _ (by simp),by simp [f3,hX0]⟩
     have hv3F : v3_ ∈ F 3 := ⟨hv_memP _ (by simp),by simp [f3,hX3]⟩
     have hv4F : v4_ ∈ F 3 := ⟨hv_memP _ (by simp),by simp [f3,hX4]⟩
     refine ⟨(by simpa [F,hf3_eq] using hexp_zero L3 (-L3 v0_) v0_ (hv_memP _ (by simp)) (by rw [← hf3_eq];simp [f3,hX0]) (fun q hq => by rw [← hf3_eq];exact ((hmemP_iff q).mp hq).2.2.2.1)),
       ⟨v0_,hv0F⟩,hfinrank2 hv0F hv3F hv4F hli_03_04 fun z hz => ?_⟩
     have hXz : X z=0 := hz.2
     have : z - v0_=Y z•(v3_ - v0_)+Z z•(v4_ - v0_) := by
       conv_lhs => rw [hcoord z]
       rw [hXz,zero_smul];abel
     rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
       (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
   · -- F 4={q ∈ P | f4 q=0} (base v0,v1,v2,v3)
     have hv0F : v0_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ0]⟩
     have hv1F : v1_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ1]⟩
     have hv3F : v3_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ3]⟩
     refine ⟨(by simpa [F,hf4_eq] using hexp_zero L4 (-L4 v0_) v0_ (hv_memP _ (by simp)) (by rw [← hf4_eq];simp [f4,hZ0]) (fun q hq => by rw [← hf4_eq];exact ((hmemP_iff q).mp hq).2.2.2.2)),
       ⟨v0_,hv0F⟩,hfinrank2 hv0F hv1F hv3F hli_01_03 fun z hz => ?_⟩
     have hZz : Z z=0 := hz.2
     have : z - v0_=X z•(v1_ - v0_)+Y z•(v3_ - v0_) := by
       conv_lhs => rw [hcoord z]
       rw [hZz,zero_smul];abel
     rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
       (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
 have hF_inj : Function.Injective F := by
   have hv0_iff : ∀ k : Fin 5,v0_ ∈ F k ↔ k=0 \/ k=3 \/ k=4 := fun k => by
     fin_cases k
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f0,hY0]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change f1 v0_ ≠ 0;simp [f1,hX0,hY0,hZ0];linarith),fun h => by simp at h⟩
     · exact ⟨fun h => absurd h.2 (by change f2 v0_ ≠ 0;simp [f2,hX0,hY0,hZ0];linarith),fun h => by simp at h⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f3,hX0]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f4,hZ0]⟩⟩
   have hv1_iff : ∀ k : Fin 5,v1_ ∈ F k ↔ k=0 \/ k=1 \/ k=4 := fun k => by
     fin_cases k
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f0,hY1]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f1,hX1,hY1,hZ1]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change f2 v1_ ≠ 0;simp [f2,hX1,hY1,hZ1];linarith),fun h => by simp at h⟩
     · exact ⟨fun h => absurd h.2 (by change f3 v1_ ≠ 0;simp [f3,hX1]),fun h => by simp at h⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f4,hZ1]⟩⟩
   have hv3_iff : ∀ k : Fin 5,v3_ ∈ F k ↔ k=2 \/ k=3 \/ k=4 := fun k => by
     fin_cases k
     · exact ⟨fun h => absurd h.2 (by change f0 v3_ ≠ 0;simp [f0,hY3]),fun h => by simp at h⟩
     · exact ⟨fun h => absurd h.2 (by change f1 v3_ ≠ 0;simp [f1,hX3,hY3,hZ3];linarith),fun h => by simp at h⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f2,hX3,hY3,hZ3]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f3,hX3]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f4,hZ3]⟩⟩
   have hv4_iff : ∀ k : Fin 5,v4_ ∈ F k ↔ k ≠ 4 := fun k => by
     fin_cases k
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f0,hY4]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f1,hX4,hY4,hZ4]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f2,hX4,hY4,hZ4]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [f3,hX4]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change f4 v4_ ≠ 0;simp [f4,hZ4]),fun h => absurd rfl h⟩
   intro i j hij
   have h0 : (i=0 \/ i=3 \/ i=4) ↔ (j=0 \/ j=3 \/ j=4) := by rw [← hv0_iff i,← hv0_iff j,hij]
   have h1 : (i=0 \/ i=1 \/ i=4) ↔ (j=0 \/ j=1 \/ j=4) := by rw [← hv1_iff i,← hv1_iff j,hij]
   have h3 : (i=2 \/ i=3 \/ i=4) ↔ (j=2 \/ j=3 \/ j=4) := by rw [← hv3_iff i,← hv3_iff j,hij]
   have h4 : (i ≠ 4) ↔ (j ≠ 4) := by rw [← hv4_iff i,← hv4_iff j,hij]
   fin_cases i <;> fin_cases j <;> simp at h0 h1 h3 h4 ⊢
 exact ⟨hmemP_iff,hF_mem,hF_inj⟩
private lemma quad_pyramid_faces {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=v0_+cx (q - v0_)•(v1_ - v0_)+cy (q - v0_)•(v3_ - v0_)+cz (q - v0_)•(v4_ - v0_))
   (hX1 : cx (v1_ - v0_)=1) (hY1 : cy (v1_ - v0_)=0) (hZ1 : cz (v1_ - v0_)=0)
   (hX3 : cx (v3_ - v0_)=0) (hY3 : cy (v3_ - v0_)=1) (hZ3 : cz (v3_ - v0_)=0)
   (hX4 : cx (v4_ - v0_)=0) (hY4 : cy (v4_ - v0_)=0) (hZ4 : cz (v4_ - v0_)=1)
   (hX2 : cx (v2_ - v0_)=a) (hY2 : cy (v2_ - v0_)=b) (hZ2 : cz (v2_ - v0_)=0) :
   let P : Set E3 := convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - v0_)
   let Y : E3 -> ℝ := fun q => cy (q - v0_)
   let Z : E3 -> ℝ := fun q => cz (q - v0_)
   let f0 : E3 -> ℝ := fun q => Y q
   let f1 : E3 -> ℝ := fun q => b*(1 - X q - Z q)+(a - 1)*Y q
   let f2 : E3 -> ℝ := fun q => a*(1 - Y q - Z q)+(b - 1)*X q
   let f3 : E3 -> ℝ := fun q => X q
   let f4 : E3 -> ℝ := fun q => Z q
   let F : Fin 5 -> Set E3 := ![{q ∈ P | f0 q=0},{q ∈ P | f1 q=0},{q ∈ P | f2 q=0},{q ∈ P | f3 q=0},{q ∈ P | f4 q=0}]
   ∀ G ∈ faces P 2,∃ k : Fin 5,G=F k := by
 classical
 intro P X Y Z f0 f1 f2 f3 f4 F
 have hhrep := quad_pyramid_hrep hli ha hb hab hv2_ cx cy cz hcoord hX1 hY1 hZ1 hX3 hY3 hZ3 hX4 hY4 hZ4 hX2 hY2 hZ2
 change (∀ q : E3,q ∈ P ↔ 0 <= f0 q /\ 0 <= f1 q /\ 0 <= f2 q /\ 0 <= f3 q /\ 0 <= f4 q) ∧
   (∀ k : Fin 5,F k ∈ faces P 2) /\ Function.Injective F at hhrep
 obtain ⟨hmemP_iff,hF_mem,hF_inj⟩ := hhrep
 change ∀ q : E3,q=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) at hcoord
 change X v1_=1 at hX1;change Y v1_=0 at hY1;change Z v1_=0 at hZ1
 change X v3_=0 at hX3;change Y v3_=1 at hY3;change Z v3_=0 at hZ3
 change X v4_=0 at hX4;change Y v4_=0 at hY4;change Z v4_=1 at hZ4
 change X v2_=a at hX2;change Y v2_=b at hY2;change Z v2_=0 at hZ2
 have hX0 : X v0_=0 := by simp [X]
 have hY0 : Y v0_=0 := by simp [Y]
 have hZ0 : Z v0_=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy
 let L1 : E3 →L[ℝ] ℝ := (-b)•cx+(a - 1)•cy+(-b)•cz
 let L2 : E3 →L[ℝ] ℝ := (b - 1)•cx+(-a)•cy+(-a)•cz
 let L3 : E3 →L[ℝ] ℝ := cx
 let L4 : E3 →L[ℝ] ℝ := cz
 have hf0_eq : ∀ q,f0 q=L0 q+(-L0 v0_) := fun q => by simp [f0,L0,Y,map_sub];ring
 have hf1_eq : ∀ q,f1 q=L1 q+(b - L1 v0_) := fun q => by simp [f1,L1,X,Y,Z,map_sub];ring
 have hf2_eq : ∀ q,f2 q=L2 q+(a - L2 v0_) := fun q => by simp [f2,L2,X,Y,Z,map_sub];ring
 have hf3_eq : ∀ q,f3 q=L3 q+(-L3 v0_) := fun q => by simp [f3,L3,X,map_sub];ring
 have hf4_eq : ∀ q,f4 q=L4 q+(-L4 v0_) := fun q => by simp [f4,L4,Z,map_sub];ring
 have hv_memP : ∀ z ∈ ({v0_,v1_,v2_,v3_,v4_} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hexp_zero : ∀ (L : E3 →L[ℝ] ℝ) (c : ℝ) (q0_ : E3),q0_ ∈ P -> L q0_+c=0 →
     (∀ q ∈ P,0 <= L q+c) -> IsExposed ℝ P {q ∈ P | L q+c=0} := fun L c q0_ hq0P_ hq00 hnn _ => by
   refine ⟨-L,?_⟩;ext q;simp only [Set.mem_ofPred_eq,ContinuousLinearMap.neg_apply]
   constructor
   · rintro ⟨hqP,hq0⟩;exact ⟨hqP,fun y hyP => by linarith [hnn y hyP]⟩
   · rintro ⟨hqP,hmax⟩;exact ⟨hqP,by linarith [hmax q0_ hq0P_,hnn q hqP]⟩
 have hfinrank1 : ∀ {Sset : Set E3} {u0 u1 : E3},u0 ∈ Sset -> u1 ∈ Sset -> u1 ≠ u0 →
     (∀ z ∈ Sset,∃ t : ℝ,z=(1 - t)•u0+t•u1) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=1 := by
   intro Sset u0 u1 hu0 hu1 hu10 hparam
   have hli1 : LinearIndependent ℝ ![u1 - u0] := by
     rw [Fintype.linearIndependent_iff];intro g hg i;rw [Fin.sum_univ_one] at hg;fin_cases i
     exact (smul_eq_zero.mp hg).resolve_right (snz hu10)
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![u1 - u0]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le];rintro _ ⟨x,hx,y,hy,rfl⟩
       change x -ᵥ y ∈ _;rw [vsub_eq_sub]
       obtain ⟨tx,rfl⟩ := hparam x hx;obtain ⟨ty,rfl⟩ := hparam y hy
       have : ((1 - tx)•u0+tx•u1) - ((1 - ty)•u0+ty•u1)=(tx - ty)•(u1 - u0) := by module
       rw [this];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;fin_cases i;exact vsub_mem_vectorSpan ℝ hu1 hu0
   rw [heq,finrank_span_eq_card hli1];simp
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(v1_ - v0_)+r2_•(v3_ - v0_)+r3•(v4_ - v0_)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![v1_ - v0_,v3_ - v0_,v4_ - v0_] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hv10 : v1_ ≠ v0_ := sub_ne_zero.mp (hli.ne_zero 0)
 have hv30 : v3_ ≠ v0_ := sub_ne_zero.mp (hli.ne_zero 1)
 have hv21 : v2_ ≠ v1_ := fun h => by
   have ⟨_,h2,_⟩ := hli_coeff (a - 1) b 0 (by
     calc (a - 1)•(v1_ - v0_)+b•(v3_ - v0_)+(0 : ℝ)•(v4_ - v0_)
        =(a•(v1_ - v0_)+b•(v3_ - v0_)) - (v1_ - v0_) := by module
       _=(v2_ - v0_) - (v1_ - v0_) := by rw [← hv2_]
       _=0 := by rw [h];abel)
   linarith
 have hv32 : v3_ ≠ v2_ := fun h => by
   have ⟨h1,_,_⟩ := hli_coeff a (b - 1) 0 (by
     calc a•(v1_ - v0_)+(b - 1)•(v3_ - v0_)+(0 : ℝ)•(v4_ - v0_)
        =(a•(v1_ - v0_)+b•(v3_ - v0_)) - (v3_ - v0_) := by module
       _=(v2_ - v0_) - (v3_ - v0_) := by rw [← hv2_]
       _=0 := by rw [h];abel)
   linarith
 have hv03 : v0_ ≠ v3_ := hv30.symm
 have hfaces2_eq : ∀ G ∈ faces P 2,∃ k : Fin 5,G=F k := by
   rintro G ⟨hexp,hne,hdim⟩
   let v : Fin 5 -> E3 := ![v0_,v1_,v2_,v3_,v4_]
   have hrange_v : Set.range v={v0_,v1_,v2_,v3_,v4_} := by
     ext x;constructor
     · rintro ⟨i,rfl⟩;fin_cases i <;> simp [v]
     · rintro (rfl | rfl | rfl | rfl | rfl)
       · exact ⟨0,rfl⟩
       · exact ⟨1,rfl⟩
       · exact ⟨2,rfl⟩
       · exact ⟨3,rfl⟩
       · exact ⟨4,rfl⟩
   dsimp only [P] at hexp;rw [← hrange_v] at hexp
   obtain ⟨L,M,hleM,hIne,hGeq⟩ := exposed_eq_convexHull_filter hexp hne
   let I : Finset (Fin 5) := Finset.univ.filter (fun i => L (v i)=M)
   change G=convexHull ℝ (v '' (I : Set (Fin 5))) at hGeq
   have hI_card_ge : 3 <= I.card := by
     by_contra hlt
     obtain ⟨i0,hi0⟩ := hIne
     have hsub : vectorSpan ℝ G <= Submodule.span ℝ ((I.erase i0).image (fun i => v i - v i0) : Set E3) := by
       rw [hGeq,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,vectorSpan_def,Submodule.span_le]
       rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
       change v i -ᵥ v j ∈ _;rw [vsub_eq_sub,show v i - v j=(v i - v i0) - (v j - v i0) by abel]
       have hmem : ∀ k ∈ I,v k - v i0 ∈ Submodule.span ℝ ((I.erase i0).image (fun i => v i - v i0) : Set E3) := fun k hk => by
         by_cases hki : k=i0
         · rw [hki,sub_self];exact Submodule.zero_mem _
         · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hki,hk⟩,rfl⟩))
       exact Submodule.sub_mem _ (hmem i hi) (hmem j hj)
     have h1 := Submodule.finrank_mono hsub
     have h2 : Module.finrank ℝ (Submodule.span ℝ ((I.erase i0).image (fun i => v i - v i0) : Set E3)) ≤
         ((I.erase i0).image (fun i => v i - v i0)).card := finrank_span_finset_le_card _
     have h3 : ((I.erase i0).image (fun i => v i - v i0)).card <= (I.erase i0).card := Finset.card_image_le
     have h4 : (I.erase i0).card=I.card - 1 := Finset.card_erase_of_mem hi0
     have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨i0,hi0⟩
     omega
   have hI_lt5 : I.card < 5 := by
     by_contra hge
     have hle5 : I.card <= 5 := by simpa using Finset.card_le_univ I
     have hIuniv : I=Finset.univ := Finset.eq_univ_of_card I (by simp;omega)
     have hGP : G=P := by
       rw [hGeq,hIuniv,Finset.coe_univ,Set.image_univ,hrange_v]
     have hdim3 : Module.finrank ℝ (vectorSpan ℝ P)=3 := by
       have htop : Submodule.span ℝ (Set.range ![v1_ - v0_,v3_ - v0_,v4_ - v0_]) <= vectorSpan ℝ P := by
         rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe]
         fin_cases i
         · exact vsub_mem_vectorSpan ℝ (hv_memP _ (by simp)) (hv_memP _ (by simp))
         · exact vsub_mem_vectorSpan ℝ (hv_memP _ (by simp)) (hv_memP _ (by simp))
         · exact vsub_mem_vectorSpan ℝ (hv_memP _ (by simp)) (hv_memP _ (by simp))
       have h1 := Submodule.finrank_mono htop
       rw [finrank_span_eq_card hli] at h1
       have h2 : Module.finrank ℝ (vectorSpan ℝ P) <= Module.finrank ℝ E3 := Submodule.finrank_le _
       have h3 : Module.finrank ℝ E3=3 := finrank_euclideanSpace_fin
       simp only [Fintype.card_fin] at h1;omega
     rw [hGP,hdim3] at hdim;omega
   have hrelL : L (v 2)+(a+b - 1)*L (v 0)=a*L (v 1)+b*L (v 3) := by
     have h := congrArg L hv2_
     rw [map_sub,map_add,map_smul,map_smul,map_sub,map_sub,smul_eq_mul,smul_eq_mul] at h
     change L (v 2) - L (v 0)=a*(L (v 1) - L (v 0))+b*(L (v 3) - L (v 0)) at h
     linarith
   have h02_imp : (0 : Fin 5) ∈ I -> (2 : Fin 5) ∈ I -> (1 : Fin 5) ∈ I /\ (3 : Fin 5) ∈ I := fun h0 h2 => by
     have hm0 : L (v 0)=M := (Finset.mem_filter.mp h0).2
     have hm2 : L (v 2)=M := (Finset.mem_filter.mp h2).2
     have h1le := hleM 1;have h3le := hleM 3
     have hsum : a*(M - L (v 1))+b*(M - L (v 3))=0 := by
       linear_combination hrelL - hm2 - (a+b - 1)*hm0
     exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 1,by nlinarith only [hsum,ha,hb,h1le,h3le]⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ 3,by nlinarith only [hsum,ha,hb,h1le,h3le]⟩⟩
   have h13_imp : (1 : Fin 5) ∈ I -> (3 : Fin 5) ∈ I -> (0 : Fin 5) ∈ I /\ (2 : Fin 5) ∈ I := fun h1 h3 => by
     have hm1 : L (v 1)=M := (Finset.mem_filter.mp h1).2
     have hm3 : L (v 3)=M := (Finset.mem_filter.mp h3).2
     have h0le := hleM 0;have h2le := hleM 2
     have hsum : (M - L (v 2))+(a+b - 1)*(M - L (v 0))=0 := by
       linear_combination -hrelL - a*hm1 - b*hm3
     exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0,by nlinarith only [hsum,hab,h0le,h2le]⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ 2,by nlinarith only [hsum,hab,h0le,h2le]⟩⟩
   have hI_cases : I={0,1,4} \/ I={1,2,4} \/ I={2,3,4} \/ I={3,0,4} \/ I={0,1,2,3} := by
     by_cases h4 : (4 : Fin 5) ∈ I
     · have hnot02 : ¬ ((0 : Fin 5) ∈ I /\ (2 : Fin 5) ∈ I) := fun ⟨h0,h2⟩ => by
         obtain ⟨h1,h3⟩ := h02_imp h0 h2
         have : I=Finset.univ := by ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
         rw [this] at hI_lt5;simp at hI_lt5
       have hnot13 : ¬ ((1 : Fin 5) ∈ I /\ (3 : Fin 5) ∈ I) := fun ⟨h1,h3⟩ => by
         obtain ⟨h0,h2⟩ := h13_imp h1 h3
         exact hnot02 ⟨h0,h2⟩
       by_cases h0 : (0 : Fin 5) ∈ I
       · have h2 : (2 : Fin 5) ∉ I := fun h2 => hnot02 ⟨h0,h2⟩
         by_cases h1 : (1 : Fin 5) ∈ I
         · have h3 : (3 : Fin 5) ∉ I := fun h3 => hnot13 ⟨h1,h3⟩
           left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
         · by_cases h3 : (3 : Fin 5) ∈ I
           · right;right;right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
           · exfalso;have hsub : I ⊆ {0,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
             have := Finset.card_le_card hsub;simp at this;omega
       · by_cases h2 : (2 : Fin 5) ∈ I
         · by_cases h1 : (1 : Fin 5) ∈ I
           · have h3 : (3 : Fin 5) ∉ I := fun h3 => hnot13 ⟨h1,h3⟩
             right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
           · by_cases h3 : (3 : Fin 5) ∈ I
             · right;right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
             · exfalso;have hsub : I ⊆ {2,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hsub;simp at this;omega
         · exfalso
           have h13 : (1 : Fin 5) ∈ I /\ (3 : Fin 5) ∈ I := by
             by_contra hnot;push Not at hnot
             by_cases h1 : (1 : Fin 5) ∈ I
             · have h3 : (3 : Fin 5) ∉ I := hnot h1
               have hsub2 : I ⊆ {1,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hsub2;simp at this;omega
             · have hsub2 : I ⊆ {3,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hsub2;simp at this;omega
           exact hnot13 h13
     · -- 4 ∉ I,so I ⊆ {0,1,2,3} of card >= 3 -> contains {0,2} or {1,3} -> equals {0,1,2,3}
       right;right;right;right
       by_cases h02 : (0 : Fin 5) ∈ I /\ (2 : Fin 5) ∈ I
       · obtain ⟨h1,h3⟩ := h02_imp h02.1 h02.2
         ext x;fin_cases x <;> simp [h02.1,h02.2,h1,h3,h4]
       · have h13 : (1 : Fin 5) ∈ I /\ (3 : Fin 5) ∈ I := by
           by_contra hnot
           by_cases h0 : (0 : Fin 5) ∈ I
           · have h2 : (2 : Fin 5) ∉ I := fun h2 => h02 ⟨h0,h2⟩
             by_cases h1 : (1 : Fin 5) ∈ I
             · have h3 : (3 : Fin 5) ∉ I := fun h3 => hnot ⟨h1,h3⟩
               have hle : I ⊆ {0,1} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hle;simp at this;omega
             · have hle : I ⊆ {0,3} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hle;simp at this;omega
           · by_cases h1 : (1 : Fin 5) ∈ I
             · have h3 : (3 : Fin 5) ∉ I := fun h3 => hnot ⟨h1,h3⟩
               have hle : I ⊆ {1,2} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hle;simp at this;omega
             · have hle : I ⊆ {2,3} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hle;simp at this;omega
         obtain ⟨h0,h2⟩ := h13_imp h13.1 h13.2
         ext x;fin_cases x <;> simp [h0,h2,h13.1,h13.2,h4]
   have hG_eq_Fk : ∀ (k : Fin 5) (J : Finset (Fin 5)),
       (∀ i ∈ J,v i ∈ F k) →
       (∀ q ∈ F k,q ∈ convexHull ℝ (v '' (J : Set (Fin 5)))) →
       convexHull ℝ (v '' (J : Set (Fin 5)))=F k := fun k J hsub1 hsub2 => by
     refine Subset.antisymm (convexHull_min (by rintro _ ⟨i,hi,rfl⟩;exact hsub1 i hi) ?_) hsub2
     have hconv_Fk : Convex ℝ (F k) := by
       fin_cases k
       all_goals
         intro x hx y hy r s hr hs hrs
         refine ⟨(convex_convexHull ℝ _) hx.1 hy.1 hr hs hrs,?_⟩
         first
         | (change f0 (r•x+s•y)=0;rw [hf0_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
            have hx0 : L0 x+(-L0 v0_)=0 := by rw [← hf0_eq];exact hx.2
            have hy0 : L0 y+(-L0 v0_)=0 := by rw [← hf0_eq];exact hy.2
            calc r*L0 x+s*L0 y+-L0 v0_=r*(L0 x+-L0 v0_)+s*(L0 y+-L0 v0_)+(1 - (r+s))*(-L0 v0_) := by ring
              _=0 := by rw [hx0,hy0,hrs];ring)
         | (change f1 (r•x+s•y)=0;rw [hf1_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
            have hx0 : L1 x+(b - L1 v0_)=0 := by rw [← hf1_eq];exact hx.2
            have hy0 : L1 y+(b - L1 v0_)=0 := by rw [← hf1_eq];exact hy.2
            calc r*L1 x+s*L1 y+(b - L1 v0_)=r*(L1 x+(b - L1 v0_))+s*(L1 y+(b - L1 v0_))+(1 - (r+s))*(b - L1 v0_) := by ring
              _=0 := by rw [hx0,hy0,hrs];ring)
         | (change f2 (r•x+s•y)=0;rw [hf2_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
            have hx0 : L2 x+(a - L2 v0_)=0 := by rw [← hf2_eq];exact hx.2
            have hy0 : L2 y+(a - L2 v0_)=0 := by rw [← hf2_eq];exact hy.2
            calc r*L2 x+s*L2 y+(a - L2 v0_)=r*(L2 x+(a - L2 v0_))+s*(L2 y+(a - L2 v0_))+(1 - (r+s))*(a - L2 v0_) := by ring
              _=0 := by rw [hx0,hy0,hrs];ring)
         | (change f3 (r•x+s•y)=0;rw [hf3_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
            have hx0 : L3 x+(-L3 v0_)=0 := by rw [← hf3_eq];exact hx.2
            have hy0 : L3 y+(-L3 v0_)=0 := by rw [← hf3_eq];exact hy.2
            calc r*L3 x+s*L3 y+-L3 v0_=r*(L3 x+-L3 v0_)+s*(L3 y+-L3 v0_)+(1 - (r+s))*(-L3 v0_) := by ring
              _=0 := by rw [hx0,hy0,hrs];ring)
         | (change f4 (r•x+s•y)=0;rw [hf4_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
            have hx0 : L4 x+(-L4 v0_)=0 := by rw [← hf4_eq];exact hx.2
            have hy0 : L4 y+(-L4 v0_)=0 := by rw [← hf4_eq];exact hy.2
            calc r*L4 x+s*L4 y+-L4 v0_=r*(L4 x+-L4 v0_)+s*(L4 y+-L4 v0_)+(1 - (r+s))*(-L4 v0_) := by ring
              _=0 := by rw [hx0,hy0,hrs];ring)
     exact hconv_Fk
   rcases hI_cases with hI0 | hI1 | hI2 | hI3 | hI4
   · refine ⟨0,?_⟩
     rw [hGeq,hI0]
     refine hG_eq_Fk 0 {0,1,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,f0,hY0,hY1,hY4]⟩) fun q hq => ?_
     obtain ⟨_,h1,_,h3,h4⟩ := (hmemP_iff q).mp hq.1
     have hYq : Y q=0 := hq.2
     have h1' : 0 <= 1 - X q - Z q := by dsimp only [f1] at h1;rw [hYq] at h1;nlinarith only [h1,hb]
     have hcm := (convex_convexHull ℝ (v '' ({0,1,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![1 - X q - Z q,X q,Z q]) (z := ![v 0,v 1,v 4])
       (fun i _ => by fin_cases i;exact h1';exact h3;exact h4) (by rw [Fin.sum_univ_three];simp;ring)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨0,by simp,rfl⟩;exact ⟨1,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![1 - X q - Z q,X q,Z q] i)•(![v 0,v 1,v 4] i)=q := by
       rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,v]
       conv_rhs => rw [hcoord q]
       rw [hYq,zero_smul,add_zero,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨1,?_⟩
     rw [hGeq,hI1]
     refine hG_eq_Fk 1 {1,2,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,f1,hX1,hY1,hZ1,hX2,hY2,hZ2,hX4,hY4,hZ4];try ring⟩) fun q hq => ?_
     obtain ⟨h0,_,h2,h3,h4⟩ := (hmemP_iff q).mp hq.1
     have hf1q : b*(1 - X q - Z q)+(a - 1)*Y q=0 := hq.2
     have hw1 : 0 <= 1 - Y q / b - Z q := by
       have : b*(1 - Y q / b - Z q)=b*X q - a*Y q := by field_simp [hb.ne'];linarith
       have hbx : a*Y q <= b*X q := by
         have hcomb : b*(a*(1 - Y q - Z q)+(b - 1)*X q) - a*(b*(1 - X q - Z q)+(a - 1)*Y q) =
             (a+b - 1)*(b*X q - a*Y q) := by ring
         dsimp only [f2] at h2;nlinarith only [hcomb,h2,hf1q,hb,hab]
       exact nonneg_of_mul_nonneg_right (by linarith) hb
     have hcm := (convex_convexHull ℝ (v '' ({1,2,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![1 - Y q / b - Z q,Y q / b,Z q]) (z := ![v 1,v 2,v 4])
       (fun i _ => by fin_cases i;exact hw1;exact div_nonneg h0 hb.le;exact h4)
       (by rw [Fin.sum_univ_three];simp;ring)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨1,by simp,rfl⟩;exact ⟨2,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![1 - Y q / b - Z q,Y q / b,Z q] i)•(![v 1,v 2,v 4] i)=q := by
       rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,v]
       have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
       have hXeq : (1 - Y q / b - Z q)+(Y q / b)*a=X q := by field_simp [hb.ne'];linarith
       have hYeq : (Y q / b)*b=Y q := by field_simp [hb.ne']
       conv_rhs => rw [hcoord q]
       rw [hv2']
       calc (1 - Y q / b - Z q)•v1_+(Y q / b)•(v0_+a•(v1_ - v0_)+b•(v3_ - v0_))+Z q•v4_
          =((1 - Y q / b - Z q)+Y q / b+Z q)•v0_ +
             ((1 - Y q / b - Z q)+(Y q / b)*a)•(v1_ - v0_)+((Y q / b)*b)•(v3_ - v0_)+Z q•(v4_ - v0_) := by
             simp only [add_smul,smul_add,smul_sub,mul_smul];abel
         _=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) := by
             rw [show (1 - Y q / b - Z q)+Y q / b+Z q=1 by ring,one_smul,hXeq,hYeq]
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨2,?_⟩
     rw [hGeq,hI2]
     refine hG_eq_Fk 2 {2,3,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,f2,hX2,hY2,hZ2,hX3,hY3,hZ3,hX4,hY4,hZ4];try ring⟩) fun q hq => ?_
     obtain ⟨h0,h1,_,h3,h4⟩ := (hmemP_iff q).mp hq.1
     have hf2q : a*(1 - Y q - Z q)+(b - 1)*X q=0 := hq.2
     have hw3 : 0 <= 1 - X q / a - Z q := by
       have : a*(1 - X q / a - Z q)=a*Y q - b*X q := by field_simp [ha.ne'];linarith
       have hay : b*X q <= a*Y q := by
         have hcomb : a*(b*(1 - X q - Z q)+(a - 1)*Y q) - b*(a*(1 - Y q - Z q)+(b - 1)*X q) =
             (a+b - 1)*(a*Y q - b*X q) := by ring
         dsimp only [f1] at h1;nlinarith only [hcomb,h1,hf2q,ha,hab]
       exact nonneg_of_mul_nonneg_right (by linarith) ha
     have hcm := (convex_convexHull ℝ (v '' ({2,3,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![X q / a,1 - X q / a - Z q,Z q]) (z := ![v 2,v 3,v 4])
       (fun i _ => by fin_cases i;exact div_nonneg h3 ha.le;exact hw3;exact h4)
       (by rw [Fin.sum_univ_three];simp;ring)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨2,by simp,rfl⟩;exact ⟨3,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![X q / a,1 - X q / a - Z q,Z q] i)•(![v 2,v 3,v 4] i)=q := by
       rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,v]
       have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
       have hXeq : (X q / a)*a=X q := by field_simp [ha.ne']
       have hYeq : (X q / a)*b+(1 - X q / a - Z q)=Y q := by field_simp [ha.ne'];linarith
       conv_rhs => rw [hcoord q]
       rw [hv2']
       calc (X q / a)•(v0_+a•(v1_ - v0_)+b•(v3_ - v0_))+(1 - X q / a - Z q)•v3_+Z q•v4_
          =(X q / a+(1 - X q / a - Z q)+Z q)•v0_ +
             ((X q / a)*a)•(v1_ - v0_)+((X q / a)*b+(1 - X q / a - Z q))•(v3_ - v0_)+Z q•(v4_ - v0_) := by
             simp only [add_smul,smul_add,smul_sub,mul_smul];abel
         _=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) := by
             rw [show X q / a+(1 - X q / a - Z q)+Z q=1 by ring,one_smul,hXeq,hYeq]
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨3,?_⟩
     rw [hGeq,hI3]
     refine hG_eq_Fk 3 {3,0,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,f3,hX0,hX3,hX4]⟩) fun q hq => ?_
     obtain ⟨h0,_,h2,_,h4⟩ := (hmemP_iff q).mp hq.1
     have hXq : X q=0 := hq.2
     have h2' : 0 <= 1 - Y q - Z q := by dsimp only [f2] at h2;rw [hXq] at h2;nlinarith only [h2,ha]
     have hcm := (convex_convexHull ℝ (v '' ({3,0,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![Y q,1 - Y q - Z q,Z q]) (z := ![v 3,v 0,v 4])
       (fun i _ => by fin_cases i;exact h0;exact h2';exact h4) (by rw [Fin.sum_univ_three];simp;ring)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨3,by simp,rfl⟩;exact ⟨0,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![Y q,1 - Y q - Z q,Z q] i)•(![v 3,v 0,v 4] i)=q := by
       rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,v]
       conv_rhs => rw [hcoord q]
       rw [hXq,zero_smul,add_zero,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨4,?_⟩
     rw [hGeq,hI4]
     refine hG_eq_Fk 4 {0,1,2,3} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,f4,hZ0,hZ1,hZ2,hZ3]⟩) fun q hq => ?_
     obtain ⟨h0,h1,h2,h3,_⟩ := (hmemP_iff q).mp hq.1
     have hZq : Z q=0 := hq.2
     by_cases hdiag : a*Y q <= b*X q
     · have hcm := (convex_convexHull ℝ (v '' ({0,1,2,3} : Set (Fin 5)))).sum_mem (t := Finset.univ)
         (w := ![f1 q / b,(b*X q - a*Y q) / b,Y q / b]) (z := ![v 0,v 1,v 2])
         (fun i _ => by fin_cases i;exact div_nonneg h1 hb.le;exact div_nonneg (by linarith) hb.le;exact div_nonneg h0 hb.le)
         (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,f1];rw [hZq];field_simp [hb.ne'];ring)
         (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨0,by simp,rfl⟩;exact ⟨1,by simp,rfl⟩;exact ⟨2,by simp,rfl⟩))
       have hrepr : ∑ i : Fin 3,(![f1 q / b,(b*X q - a*Y q) / b,Y q / b] i)•(![v 0,v 1,v 2] i)=q := by
         rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,v,f1]
         have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
         have hsum' : (b*(1 - X q - Z q)+(a - 1)*Y q) / b+(b*X q - a*Y q) / b+Y q / b=1 := by
           rw [hZq];field_simp [hb.ne'];ring
         have hx' : (b*X q - a*Y q) / b+(Y q / b)*a=X q := by field_simp [hb.ne'];ring
         have hy' : (Y q / b)*b=Y q := by field_simp [hb.ne']
         conv_rhs => rw [hcoord q,hZq,zero_smul,add_zero]
         rw [hv2']
         calc ((b*(1 - X q - Z q)+(a - 1)*Y q) / b)•v0_ +
               ((b*X q - a*Y q) / b)•v1_+(Y q / b)•(v0_+a•(v1_ - v0_)+b•(v3_ - v0_))
            =((b*(1 - X q - Z q)+(a - 1)*Y q) / b+(b*X q - a*Y q) / b+Y q / b)•v0_ +
               ((b*X q - a*Y q) / b+(Y q / b)*a)•(v1_ - v0_)+((Y q / b)*b)•(v3_ - v0_) := by
               module
           _=_ := by rw [hsum',hx',hy',one_smul]
       rw [hrepr] at hcm;simpa using hcm
     · push Not at hdiag
       have hcm := (convex_convexHull ℝ (v '' ({0,1,2,3} : Set (Fin 5)))).sum_mem (t := Finset.univ)
         (w := ![f2 q / a,(a*Y q - b*X q) / a,X q / a]) (z := ![v 0,v 3,v 2])
         (fun i _ => by fin_cases i;exact div_nonneg h2 ha.le;exact div_nonneg (by linarith) ha.le;exact div_nonneg h3 ha.le)
         (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,f2];rw [hZq];field_simp [ha.ne'];ring)
         (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨0,by simp,rfl⟩;exact ⟨3,by simp,rfl⟩;exact ⟨2,by simp,rfl⟩))
       have hrepr : ∑ i : Fin 3,(![f2 q / a,(a*Y q - b*X q) / a,X q / a] i)•(![v 0,v 3,v 2] i)=q := by
         rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,v,f2]
         have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
         have hsum' : (a*(1 - Y q - Z q)+(b - 1)*X q) / a+(a*Y q - b*X q) / a+X q / a=1 := by
           rw [hZq];field_simp [ha.ne'];ring
         have hx' : (X q / a)*a=X q := by field_simp [ha.ne']
         have hy' : (a*Y q - b*X q) / a+(X q / a)*b=Y q := by field_simp [ha.ne'];ring
         conv_rhs => rw [hcoord q,hZq,zero_smul,add_zero]
         rw [hv2']
         calc ((a*(1 - Y q - Z q)+(b - 1)*X q) / a)•v0_ +
               ((a*Y q - b*X q) / a)•v3_+(X q / a)•(v0_+a•(v1_ - v0_)+b•(v3_ - v0_))
            =((a*(1 - Y q - Z q)+(b - 1)*X q) / a+(a*Y q - b*X q) / a+X q / a)•v0_ +
               ((X q / a)*a)•(v1_ - v0_)+((a*Y q - b*X q) / a+(X q / a)*b)•(v3_ - v0_) := by
               module
           _=_ := by rw [hsum',hx',hy',one_smul]
       rw [hrepr] at hcm;simpa using hcm
 exact hfaces2_eq
private lemma quad_pyramid_edges {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=v0_+cx (q - v0_)•(v1_ - v0_)+cy (q - v0_)•(v3_ - v0_)+cz (q - v0_)•(v4_ - v0_))
   (hX1 : cx (v1_ - v0_)=1) (hY1 : cy (v1_ - v0_)=0) (hZ1 : cz (v1_ - v0_)=0)
   (hX3 : cx (v3_ - v0_)=0) (hY3 : cy (v3_ - v0_)=1) (hZ3 : cz (v3_ - v0_)=0)
   (hX4 : cx (v4_ - v0_)=0) (hY4 : cy (v4_ - v0_)=0) (hZ4 : cz (v4_ - v0_)=1)
   (hX2 : cx (v2_ - v0_)=a) (hY2 : cy (v2_ - v0_)=b) (hZ2 : cz (v2_ - v0_)=0) :
   let P : Set E3 := convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - v0_)
   let Y : E3 -> ℝ := fun q => cy (q - v0_)
   let Z : E3 -> ℝ := fun q => cz (q - v0_)
   let f0 : E3 -> ℝ := fun q => Y q
   let f1 : E3 -> ℝ := fun q => b*(1 - X q - Z q)+(a - 1)*Y q
   let f2 : E3 -> ℝ := fun q => a*(1 - Y q - Z q)+(b - 1)*X q
   let f3 : E3 -> ℝ := fun q => X q
   let f4 : E3 -> ℝ := fun q => Z q
   let F : Fin 5 -> Set E3 := ![{q ∈ P | f0 q=0},{q ∈ P | f1 q=0},{q ∈ P | f2 q=0},{q ∈ P | f3 q=0},{q ∈ P | f4 q=0}]
   let E : Fin 4 -> Set E3 := fun i => F 4 ∩ F i.castSucc
   let U : Set (Set E3) := {E 0,E 1,E 2,E 3}
   U ⊆ faces P 1 ∧
   (∀ i j : Fin 5,F i ∩ F j ∈ U ↔ (i=4 /\ j ≠ 4) \/ (j=4 /\ i ≠ 4)) ∧
   (∀ z ∈ E 0,∃ t : ℝ,z=(1 - t)•v0_+t•v1_) ∧
   (∀ z ∈ E 1,∃ t : ℝ,z=(1 - t)•v1_+t•v2_) ∧
   (∀ z ∈ E 2,∃ t : ℝ,z=(1 - t)•v2_+t•v3_) ∧
   (∀ z ∈ E 3,∃ t : ℝ,z=(1 - t)•v3_+t•v0_) := by
 classical
 intro P X Y Z f0 f1 f2 f3 f4 F E U
 have hhrep := quad_pyramid_hrep hli ha hb hab hv2_ cx cy cz hcoord hX1 hY1 hZ1 hX3 hY3 hZ3 hX4 hY4 hZ4 hX2 hY2 hZ2
 change (∀ q : E3,q ∈ P ↔ 0 <= f0 q /\ 0 <= f1 q /\ 0 <= f2 q /\ 0 <= f3 q /\ 0 <= f4 q) ∧
   (∀ k : Fin 5,F k ∈ faces P 2) /\ Function.Injective F at hhrep
 obtain ⟨hmemP_iff,hF_mem,_⟩ := hhrep
 change ∀ q : E3,q=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) at hcoord
 change X v1_=1 at hX1;change Y v1_=0 at hY1;change Z v1_=0 at hZ1
 change X v3_=0 at hX3;change Y v3_=1 at hY3;change Z v3_=0 at hZ3
 change X v4_=0 at hX4;change Y v4_=0 at hY4;change Z v4_=1 at hZ4
 change X v2_=a at hX2;change Y v2_=b at hY2;change Z v2_=0 at hZ2
 have hX0 : X v0_=0 := by simp [X]
 have hY0 : Y v0_=0 := by simp [Y]
 have hZ0 : Z v0_=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy
 let L1 : E3 →L[ℝ] ℝ := (-b)•cx+(a - 1)•cy+(-b)•cz
 let L2 : E3 →L[ℝ] ℝ := (b - 1)•cx+(-a)•cy+(-a)•cz
 let L3 : E3 →L[ℝ] ℝ := cx
 let L4 : E3 →L[ℝ] ℝ := cz
 have hf0_eq : ∀ q,f0 q=L0 q+(-L0 v0_) := fun q => by simp [f0,L0,Y,map_sub];ring
 have hf1_eq : ∀ q,f1 q=L1 q+(b - L1 v0_) := fun q => by simp [f1,L1,X,Y,Z,map_sub];ring
 have hf2_eq : ∀ q,f2 q=L2 q+(a - L2 v0_) := fun q => by simp [f2,L2,X,Y,Z,map_sub];ring
 have hf3_eq : ∀ q,f3 q=L3 q+(-L3 v0_) := fun q => by simp [f3,L3,X,map_sub];ring
 have hf4_eq : ∀ q,f4 q=L4 q+(-L4 v0_) := fun q => by simp [f4,L4,Z,map_sub];ring
 have hv_memP : ∀ z ∈ ({v0_,v1_,v2_,v3_,v4_} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hexp_zero : ∀ (L : E3 →L[ℝ] ℝ) (c : ℝ) (q0_ : E3),q0_ ∈ P -> L q0_+c=0 →
     (∀ q ∈ P,0 <= L q+c) -> IsExposed ℝ P {q ∈ P | L q+c=0} := fun L c q0_ hq0P_ hq00 hnn _ => by
   refine ⟨-L,?_⟩;ext q;simp only [Set.mem_ofPred_eq,ContinuousLinearMap.neg_apply]
   constructor
   · rintro ⟨hqP,hq0⟩;exact ⟨hqP,fun y hyP => by linarith [hnn y hyP]⟩
   · rintro ⟨hqP,hmax⟩;exact ⟨hqP,by linarith [hmax q0_ hq0P_,hnn q hqP]⟩
 have hfinrank1 : ∀ {Sset : Set E3} {u0 u1 : E3},u0 ∈ Sset -> u1 ∈ Sset -> u1 ≠ u0 →
     (∀ z ∈ Sset,∃ t : ℝ,z=(1 - t)•u0+t•u1) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=1 := by
   intro Sset u0 u1 hu0 hu1 hu10 hparam
   have hli1 : LinearIndependent ℝ ![u1 - u0] := by
     rw [Fintype.linearIndependent_iff];intro g hg i;rw [Fin.sum_univ_one] at hg;fin_cases i
     exact (smul_eq_zero.mp hg).resolve_right (snz hu10)
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![u1 - u0]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le];rintro _ ⟨x,hx,y,hy,rfl⟩
       change x -ᵥ y ∈ _;rw [vsub_eq_sub]
       obtain ⟨tx,rfl⟩ := hparam x hx;obtain ⟨ty,rfl⟩ := hparam y hy
       have : ((1 - tx)•u0+tx•u1) - ((1 - ty)•u0+ty•u1)=(tx - ty)•(u1 - u0) := by module
       rw [this];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;fin_cases i;exact vsub_mem_vectorSpan ℝ hu1 hu0
   rw [heq,finrank_span_eq_card hli1];simp
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(v1_ - v0_)+r2_•(v3_ - v0_)+r3•(v4_ - v0_)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![v1_ - v0_,v3_ - v0_,v4_ - v0_] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hv10 : v1_ ≠ v0_ := sub_ne_zero.mp (hli.ne_zero 0)
 have hv30 : v3_ ≠ v0_ := sub_ne_zero.mp (hli.ne_zero 1)
 have hv21 : v2_ ≠ v1_ := fun h => by
   have ⟨_,h2,_⟩ := hli_coeff (a - 1) b 0 (by
     calc (a - 1)•(v1_ - v0_)+b•(v3_ - v0_)+(0 : ℝ)•(v4_ - v0_)
        =(a•(v1_ - v0_)+b•(v3_ - v0_)) - (v1_ - v0_) := by module
       _=(v2_ - v0_) - (v1_ - v0_) := by rw [← hv2_]
       _=0 := by rw [h];abel)
   linarith
 have hv32 : v3_ ≠ v2_ := fun h => by
   have ⟨h1,_,_⟩ := hli_coeff a (b - 1) 0 (by
     calc a•(v1_ - v0_)+(b - 1)•(v3_ - v0_)+(0 : ℝ)•(v4_ - v0_)
        =(a•(v1_ - v0_)+b•(v3_ - v0_)) - (v3_ - v0_) := by module
       _=(v2_ - v0_) - (v3_ - v0_) := by rw [← hv2_]
       _=0 := by rw [h];abel)
   linarith
 have hv03 : v0_ ≠ v3_ := hv30.symm
 have hE0_param : ∀ z ∈ E 0,∃ t : ℝ,z=(1 - t)•v0_+t•v1_ := fun z hz => by
   refine ⟨X z,?_⟩
   have hZz : Z z=0 := hz.1.2;have hYz : Y z=0 := hz.2.2
   conv_lhs => rw [hcoord z]
   rw [hYz,hZz,zero_smul,zero_smul,add_zero,add_zero,sub_smul,one_smul,smul_sub];abel
 have hE1_param : ∀ z ∈ E 1,∃ t : ℝ,z=(1 - t)•v1_+t•v2_ := fun z hz => by
   refine ⟨Y z / b,?_⟩
   have hZz : Z z=0 := hz.1.2;have hf1z : b*(1 - X z - Z z)+(a - 1)*Y z=0 := hz.2.2
   have hXeq : (1 - Y z / b)+(Y z / b)*a=X z := by rw [hZz] at hf1z;field_simp [hb.ne'];linarith
   have hYeq : (Y z / b)*b=Y z := by field_simp [hb.ne']
   have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
   conv_lhs => rw [hcoord z]
   rw [hZz,zero_smul,add_zero]
   rw [hv2']
   calc v0_+X z•(v1_ - v0_)+Y z•(v3_ - v0_)
      =((1 - Y z / b)+Y z / b)•v0_+((1 - Y z / b)+(Y z / b)*a)•(v1_ - v0_)+((Y z / b)*b)•(v3_ - v0_) := by
         rw [show (1 - Y z / b)+Y z / b=1 by ring,one_smul,hXeq,hYeq]
     _=_ := by simp only [add_smul,smul_add,smul_sub,mul_smul];abel
 have hE2_param : ∀ z ∈ E 2,∃ t : ℝ,z=(1 - t)•v2_+t•v3_ := fun z hz => by
   refine ⟨1 - X z / a,?_⟩
   have hZz : Z z=0 := hz.1.2;have hf2z : a*(1 - Y z - Z z)+(b - 1)*X z=0 := hz.2.2
   have hXeq : (X z / a)*a=X z := by field_simp [ha.ne']
   have hYeq : (X z / a)*b+(1 - X z / a)=Y z := by rw [hZz] at hf2z;field_simp [ha.ne'];linarith
   have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
   conv_lhs => rw [hcoord z]
   rw [hZz,zero_smul,add_zero]
   rw [hv2',show 1 - (1 - X z / a)=X z / a by ring]
   calc v0_+X z•(v1_ - v0_)+Y z•(v3_ - v0_)
      =(X z / a+(1 - X z / a))•v0_+((X z / a)*a)•(v1_ - v0_)+((X z / a)*b+(1 - X z / a))•(v3_ - v0_) := by
         rw [show X z / a+(1 - X z / a)=1 by ring,one_smul,hXeq,hYeq]
     _=_ := by simp only [add_smul,smul_add,smul_sub,mul_smul];abel
 have hE3_param : ∀ z ∈ E 3,∃ t : ℝ,z=(1 - t)•v3_+t•v0_ := fun z hz => by
   refine ⟨1 - Y z,?_⟩
   have hZz : Z z=0 := hz.1.2;have hXz : X z=0 := hz.2.2
   conv_lhs => rw [hcoord z]
   rw [hXz,hZz,zero_smul,zero_smul,add_zero,add_zero]
   rw [show 1 - (1 - Y z)=Y z by ring,sub_smul,one_smul,smul_sub];abel
 have hE_mem : ∀ i : Fin 4,E i ∈ faces P 1 := fun i => by
   fin_cases i
   · have hv0E : v0_ ∈ E 0 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ0]⟩,⟨hv_memP _ (by simp),by simp [f0,hY0]⟩⟩
     have hv1E : v1_ ∈ E 0 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ1]⟩,⟨hv_memP _ (by simp),by simp [f0,hY1]⟩⟩
     have heq : E 0={q ∈ P | (L4+L0) q+(-(L4 v0_+L0 v0_))=0} := by
       ext q;simp only [E,F,Set.mem_inter_iff,Set.mem_setOf_eq,ContinuousLinearMap.add_apply]
       constructor
       · rintro ⟨⟨hqP,h4⟩,⟨_,h0⟩⟩
         exact ⟨hqP,by have e4 := hf4_eq q;have e0 := hf0_eq q;linarith⟩
       · rintro ⟨hqP,hsum⟩
         have hnn := (hmemP_iff q).mp hqP
         have e4 := hf4_eq q;have e0 := hf0_eq q
         exact ⟨⟨hqP,by linarith⟩,⟨hqP,by linarith⟩⟩
     refine ⟨(by change IsExposed ℝ P (E 0);rw [heq];exact hexp_zero (L4+L0) (-(L4 v0_+L0 v0_)) v0_ (hv_memP _ (by simp)) (by simp) (fun q hq => by have hnn := (hmemP_iff q).mp hq;have e4 := hf4_eq q;have e0 := hf0_eq q;simp;linarith)),
       ⟨v0_,hv0E⟩,hfinrank1 hv0E hv1E hv10 hE0_param⟩
   · have hv1E : v1_ ∈ E 1 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ1]⟩,⟨hv_memP _ (by simp),by simp [f1,hX1,hY1,hZ1]⟩⟩
     have hv2E : v2_ ∈ E 1 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ2]⟩,⟨hv_memP _ (by simp),by simp [f1,hX2,hY2,hZ2];ring⟩⟩
     have heq : E 1={q ∈ P | (L4+L1) q+(b - L4 v0_ - L1 v0_)=0} := by
       ext q;simp only [E,F,Set.mem_inter_iff,Set.mem_setOf_eq,ContinuousLinearMap.add_apply]
       constructor
       · rintro ⟨⟨hqP,h4⟩,⟨_,h1⟩⟩
         exact ⟨hqP,by have e4 := hf4_eq q;have e1 := hf1_eq q;linarith⟩
       · rintro ⟨hqP,hsum⟩
         have hnn := (hmemP_iff q).mp hqP
         have e4 := hf4_eq q;have e1 := hf1_eq q
         exact ⟨⟨hqP,by linarith⟩,⟨hqP,by linarith⟩⟩
     refine ⟨(by change IsExposed ℝ P (E 1);rw [heq];exact hexp_zero (L4+L1) (b - L4 v0_ - L1 v0_) v1_ (hv_memP _ (by simp)) (by have e4 := hf4_eq v1_;have e1 := hf1_eq v1_;simp [f4,f1,hX1,hY1,hZ1] at e4 e1 ⊢;linarith) (fun q hq => by have hnn := (hmemP_iff q).mp hq;have e4 := hf4_eq q;have e1 := hf1_eq q;simp;linarith)),
       ⟨v1_,hv1E⟩,hfinrank1 hv1E hv2E hv21 hE1_param⟩
   · have hv2E : v2_ ∈ E 2 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ2]⟩,⟨hv_memP _ (by simp),by simp [f2,hX2,hY2,hZ2];ring⟩⟩
     have hv3E : v3_ ∈ E 2 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ3]⟩,⟨hv_memP _ (by simp),by simp [f2,hX3,hY3,hZ3]⟩⟩
     have heq : E 2={q ∈ P | (L4+L2) q+(a - L4 v0_ - L2 v0_)=0} := by
       ext q;simp only [E,F,Set.mem_inter_iff,Set.mem_setOf_eq,ContinuousLinearMap.add_apply]
       constructor
       · rintro ⟨⟨hqP,h4⟩,⟨_,h2⟩⟩
         exact ⟨hqP,by have e4 := hf4_eq q;have e2 := hf2_eq q;linarith⟩
       · rintro ⟨hqP,hsum⟩
         have hnn := (hmemP_iff q).mp hqP
         have e4 := hf4_eq q;have e2 := hf2_eq q
         exact ⟨⟨hqP,by linarith⟩,⟨hqP,by linarith⟩⟩
     refine ⟨(by change IsExposed ℝ P (E 2);rw [heq];exact hexp_zero (L4+L2) (a - L4 v0_ - L2 v0_) v3_ (hv_memP _ (by simp)) (by have e4 := hf4_eq v3_;have e2 := hf2_eq v3_;simp [f4,f2,hX3,hY3,hZ3] at e4 e2 ⊢;linarith) (fun q hq => by have hnn := (hmemP_iff q).mp hq;have e4 := hf4_eq q;have e2 := hf2_eq q;simp;linarith)),
       ⟨v2_,hv2E⟩,hfinrank1 hv2E hv3E hv32 hE2_param⟩
   · have hv3E : v3_ ∈ E 3 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ3]⟩,⟨hv_memP _ (by simp),by simp [f3,hX3]⟩⟩
     have hv0E : v0_ ∈ E 3 := ⟨⟨hv_memP _ (by simp),by simp [f4,hZ0]⟩,⟨hv_memP _ (by simp),by simp [f3,hX0]⟩⟩
     have heq : E 3={q ∈ P | (L4+L3) q+(-(L4 v0_+L3 v0_))=0} := by
       ext q;simp only [E,F,Set.mem_inter_iff,Set.mem_setOf_eq,ContinuousLinearMap.add_apply]
       constructor
       · rintro ⟨⟨hqP,h4⟩,⟨_,h3⟩⟩
         exact ⟨hqP,by have e4 := hf4_eq q;have e3 := hf3_eq q;linarith⟩
       · rintro ⟨hqP,hsum⟩
         have hnn := (hmemP_iff q).mp hqP
         have e4 := hf4_eq q;have e3 := hf3_eq q
         exact ⟨⟨hqP,by linarith⟩,⟨hqP,by linarith⟩⟩
     refine ⟨(by change IsExposed ℝ P (E 3);rw [heq];exact hexp_zero (L4+L3) (-(L4 v0_+L3 v0_)) v0_ (hv_memP _ (by simp)) (by simp) (fun q hq => by have hnn := (hmemP_iff q).mp hq;have e4 := hf4_eq q;have e3 := hf3_eq q;simp;linarith)),
       ⟨v3_,hv3E⟩,hfinrank1 hv3E hv0E hv03 hE3_param⟩
 have hU_sub : U ⊆ faces P 1 := by rintro _ (rfl | rfl | rfl | rfl) <;> exact hE_mem _
 have hmemU_iff : ∀ i j : Fin 5,F i ∩ F j ∈ U ↔ (i=4 /\ j ≠ 4) \/ (j=4 /\ i ≠ 4) := by
   intro i j
   have hv4_side : ∀ k : Fin 5,k ≠ 4 -> v4_ ∈ F k := fun k hk => by
     fin_cases k
     · exact ⟨hv_memP _ (by simp),by simp [f0,hY4]⟩
     · exact ⟨hv_memP _ (by simp),by simp [f1,hX4,hY4,hZ4]⟩
     · exact ⟨hv_memP _ (by simp),by simp [f2,hX4,hY4,hZ4]⟩
     · exact ⟨hv_memP _ (by simp),by simp [f3,hX4]⟩
     · exact absurd rfl hk
   have hnot_side : ∀ i j : Fin 5,i ≠ 4 -> j ≠ 4 -> F i ∩ F j ∉ U := fun i j hi hj hm => by
     have hv4_in : v4_ ∈ F i ∩ F j := ⟨hv4_side i hi,hv4_side j hj⟩
     rcases hm with h | h | h | h
     all_goals
       rw [h] at hv4_in
       have hZ : Z v4_=0 := hv4_in.1.2
       rw [hZ4] at hZ;norm_num at hZ
   have hnot_44 : F 4 ∩ F 4 ∉ U := fun hm => by
     rw [Set.inter_self] at hm
     have h1 := (hU_sub hm).2.2;have h2 := (hF_mem 4).2.2;omega
   by_cases hi : i=4
   · subst hi
     by_cases hj : j=4
     · subst hj;exact ⟨fun h => absurd h hnot_44,by simp⟩
     · refine ⟨fun _ => Or.inl ⟨rfl,hj⟩,fun _ => ?_⟩
       fin_cases j
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl))
       · exact absurd rfl hj
   · by_cases hj : j=4
     · subst hj
       refine ⟨fun _ => Or.inr ⟨rfl,hi⟩,fun _ => ?_⟩
       rw [Set.inter_comm]
       fin_cases i
       · exact Or.inl rfl
       · exact Or.inr (Or.inl rfl)
       · exact Or.inr (Or.inr (Or.inl rfl))
       · exact Or.inr (Or.inr (Or.inr rfl))
       · exact absurd rfl hi
     · exact ⟨fun h => absurd h (hnot_side i j hi hj),fun h => by rcases h with ⟨h1,_⟩ | ⟨h2,_⟩;exact absurd h1 hi;exact absurd h2 hj⟩
 exact ⟨hU_sub,hmemU_iff,hE0_param,hE1_param,hE2_param,hE3_param⟩
private lemma quad_pyramid_int_coords {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=v0_+cx (q - v0_)•(v1_ - v0_)+cy (q - v0_)•(v3_ - v0_)+cz (q - v0_)•(v4_ - v0_))
   (hX1 : cx (v1_ - v0_)=1) (hY1 : cy (v1_ - v0_)=0) (hZ1 : cz (v1_ - v0_)=0)
   (hX3 : cx (v3_ - v0_)=0) (hY3 : cy (v3_ - v0_)=1) (hZ3 : cz (v3_ - v0_)=0)
   (hX4 : cx (v4_ - v0_)=0) (hY4 : cy (v4_ - v0_)=0) (hZ4 : cz (v4_ - v0_)=1)
   (hX2 : cx (v2_ - v0_)=a) (hY2 : cy (v2_ - v0_)=b) (hZ2 : cz (v2_ - v0_)=0)
   (hmemP_iff : ∀ q : E3,q ∈ convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3) ↔
     0 <= cy (q - v0_) ∧
     0 <= b*(1 - cx (q - v0_) - cz (q - v0_))+(a - 1)*cy (q - v0_) ∧
     0 <= a*(1 - cy (q - v0_) - cz (q - v0_))+(b - 1)*cx (q - v0_) ∧
     0 <= cx (q - v0_) /\ 0 <= cz (q - v0_))
   (φ0 φ1 φ2 φ3 : E3 -> E2) (p0_ p1_ p2_ p3_ : E2)
   (hφ0_0 : φ0 v0_=p0_) (hφ0_1 : φ0 v1_=p1_)
   (hφ0_aff : ∀ r s t : ℝ,r+s+t=1 -> φ0 (r•v0_+s•v1_+t•v4_)=r•φ0 v0_+s•φ0 v1_+t•φ0 v4_)
   (hφ1_1 : φ1 v1_=p1_) (hφ1_2 : φ1 v2_=p2_)
   (hφ1_aff : ∀ r s t : ℝ,r+s+t=1 -> φ1 (r•v1_+s•v2_+t•v4_)=r•φ1 v1_+s•φ1 v2_+t•φ1 v4_)
   (hφ2_2 : φ2 v2_=p2_) (hφ2_3 : φ2 v3_=p3_)
   (hφ2_aff : ∀ r s t : ℝ,r+s+t=1 -> φ2 (r•v2_+s•v3_+t•v4_)=r•φ2 v2_+s•φ2 v3_+t•φ2 v4_)
   (hφ3_3 : φ3 v3_=p3_) (hφ3_0 : φ3 v0_=p0_)
   (hφ3_aff : ∀ r s t : ℝ,r+s+t=1 -> φ3 (r•v3_+s•v0_+t•v4_)=r•φ3 v3_+s•φ3 v0_+t•φ3 v4_) :
   let P : Set E3 := convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - v0_)
   let Y : E3 -> ℝ := fun q => cy (q - v0_)
   let Z : E3 -> ℝ := fun q => cz (q - v0_)
   let f0 : E3 -> ℝ := fun q => Y q
   let f1 : E3 -> ℝ := fun q => b*(1 - X q - Z q)+(a - 1)*Y q
   let f2 : E3 -> ℝ := fun q => a*(1 - Y q - Z q)+(b - 1)*X q
   let f3 : E3 -> ℝ := fun q => X q
   let f4 : E3 -> ℝ := fun q => Z q
   let F : Fin 5 -> Set E3 := ![{q ∈ P | f0 q=0},{q ∈ P | f1 q=0},{q ∈ P | f2 q=0},{q ∈ P | f3 q=0},{q ∈ P | f4 q=0}]
   (∀ x ∈ intrinsicInterior ℝ (F 4),0 < f0 x /\ 0 < f1 x /\ 0 < f2 x /\ 0 < f3 x) ∧
   (∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p0_+t•p1_+r•φ0 v4_) ∧
   (∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p1_+t•p2_+r•φ1 v4_) ∧
   (∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p2_+t•p3_+r•φ2 v4_) ∧
   (∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p3_+t•p0_+r•φ3 v4_) := by
 intro P X Y Z f0 f1 f2 f3 f4 F
 change ∀ q : E3,q=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) at hcoord
 change X v1_=1 at hX1;change Y v1_=0 at hY1;change Z v1_=0 at hZ1
 change X v3_=0 at hX3;change Y v3_=1 at hY3;change Z v3_=0 at hZ3
 change X v4_=0 at hX4;change Y v4_=0 at hY4;change Z v4_=1 at hZ4
 change X v2_=a at hX2;change Y v2_=b at hY2;change Z v2_=0 at hZ2
 change ∀ q : E3,q ∈ P ↔ 0 <= f0 q /\ 0 <= f1 q /\ 0 <= f2 q /\ 0 <= f3 q /\ 0 <= f4 q at hmemP_iff
 have hX0 : X v0_=0 := by simp [X]
 have hY0 : Y v0_=0 := by simp [Y]
 have hZ0 : Z v0_=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy
 let L1 : E3 →L[ℝ] ℝ := (-b)•cx+(a - 1)•cy+(-b)•cz
 let L2 : E3 →L[ℝ] ℝ := (b - 1)•cx+(-a)•cy+(-a)•cz
 let L3 : E3 →L[ℝ] ℝ := cx
 let L4 : E3 →L[ℝ] ℝ := cz
 have hf0_eq : ∀ q,f0 q=L0 q+(-L0 v0_) := fun q => by simp [f0,L0,Y,map_sub];ring
 have hf1_eq : ∀ q,f1 q=L1 q+(b - L1 v0_) := fun q => by simp [f1,L1,X,Y,Z,map_sub];ring
 have hf2_eq : ∀ q,f2 q=L2 q+(a - L2 v0_) := fun q => by simp [f2,L2,X,Y,Z,map_sub];ring
 have hf3_eq : ∀ q,f3 q=L3 q+(-L3 v0_) := fun q => by simp [f3,L3,X,map_sub];ring
 have hf4_eq : ∀ q,f4 q=L4 q+(-L4 v0_) := fun q => by simp [f4,L4,Z,map_sub];ring
 have hv_memP : ∀ z ∈ ({v0_,v1_,v2_,v3_,v4_} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 let d0 := φ0 v4_;let d1 := φ1 v4_;let d2 := φ2 v4_;let d3 := φ3 v4_
 have hint_F4 : ∀ x ∈ intrinsicInterior ℝ (F 4),0 < f0 x /\ 0 < f1 x /\ 0 < f2 x /\ 0 < f3 x := fun x hx => by
   have hv0 : v0_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ0]⟩
   have hv1 : v1_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ1]⟩
   have hv2 : v2_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ2]⟩
   have hv3 : v3_ ∈ F 4 := ⟨hv_memP _ (by simp),by simp [f4,hZ3]⟩
   refine ⟨?_,?_,?_,?_⟩
   · rw [hf0_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L0 (-L0 v0_)
       (fun y hy => by rw [← hf0_eq];exact ((hmemP_iff y).mp hy.1).1) hx hv3 hv0
       (by rw [map_sub];have h0 := hf0_eq v0_;have h3 := hf0_eq v3_;simp [f0,hY0,hY3] at h0 h3;linarith)
   · rw [hf1_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L1 (b - L1 v0_)
       (fun y hy => by rw [← hf1_eq];exact ((hmemP_iff y).mp hy.1).2.1) hx hv0 hv1
       (by rw [map_sub];have h0 := hf1_eq v0_;have h1 := hf1_eq v1_;simp [f1,hX0,hY0,hZ0,hX1,hY1,hZ1] at h0 h1;linarith)
   · rw [hf2_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L2 (a - L2 v0_)
       (fun y hy => by rw [← hf2_eq];exact ((hmemP_iff y).mp hy.1).2.2.1) hx hv0 hv3
       (by rw [map_sub];have h0 := hf2_eq v0_;have h3 := hf2_eq v3_;simp [f2,hX0,hY0,hZ0,hX3,hY3,hZ3] at h0 h3;linarith)
   · rw [hf3_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L3 (-L3 v0_)
       (fun y hy => by rw [← hf3_eq];exact ((hmemP_iff y).mp hy.1).2.2.2.1) hx hv1 hv0
       (by rw [map_sub];have h0 := hf3_eq v0_;have h1 := hf3_eq v1_;simp [f3,hX0,hX1] at h0 h1;linarith)
 have hint_F0 : ∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),
     ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p0_+t•p1_+r•d0 := by
   rintro y ⟨x,hx,rfl⟩
   have hv0 : v0_ ∈ F 0 := ⟨hv_memP _ (by simp),by simp [f0,hY0]⟩
   have hv1 : v1_ ∈ F 0 := ⟨hv_memP _ (by simp),by simp [f0,hY1]⟩
   have hv4 : v4_ ∈ F 0 := ⟨hv_memP _ (by simp),by simp [f0,hY4]⟩
   have hYx : Y x=0 := (intrinsicInterior_subset hx).2
   have h1 : 0 < f1 x := by
     rw [hf1_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L1 (b - L1 v0_)
       (fun z hz => by rw [← hf1_eq];exact ((hmemP_iff z).mp hz.1).2.1) hx hv0 hv1
       (by rw [map_sub];have e0 := hf1_eq v0_;have e1 := hf1_eq v1_;simp [f1,hX0,hY0,hZ0,hX1,hY1,hZ1] at e0 e1;linarith)
   have h3 : 0 < X x := by
     change 0 < f3 x;rw [hf3_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L3 (-L3 v0_)
       (fun z hz => by rw [← hf3_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.1) hx hv1 hv0
       (by rw [map_sub];have e0 := hf3_eq v0_;have e1 := hf3_eq v1_;simp [f3,hX0,hX1] at e0 e1;linarith)
   have h4 : 0 < Z x := by
     change 0 < f4 x;rw [hf4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (-L4 v0_)
       (fun z hz => by rw [← hf4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2) hx hv4 hv0
       (by rw [map_sub];have e0 := hf4_eq v0_;have e4 := hf4_eq v4_;simp [f4,hZ0,hZ4] at e0 e4;linarith)
   have hs : 0 < 1 - X x - Z x := by dsimp only [f1] at h1;rw [hYx] at h1;nlinarith only [h1,hb]
   refine ⟨1 - X x - Z x,X x,Z x,hs,h3,h4,by ring,?_⟩
   have hx_eq : x=(1 - X x - Z x)•v0_+X x•v1_+Z x•v4_ := by
     conv_lhs => rw [hcoord x]
     rw [hYx,zero_smul,add_zero,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
   conv_lhs => rw [hx_eq]
   rw [hφ0_aff _ _ _ (by ring),hφ0_0,hφ0_1]
 have hint_F1 : ∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),
     ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p1_+t•p2_+r•d1 := by
   rintro y ⟨x,hx,rfl⟩
   have hv1 : v1_ ∈ F 1 := ⟨hv_memP _ (by simp),by simp [f1,hX1,hY1,hZ1]⟩
   have hv2 : v2_ ∈ F 1 := ⟨hv_memP _ (by simp),by simp [f1,hX2,hY2,hZ2];ring⟩
   have hv4 : v4_ ∈ F 1 := ⟨hv_memP _ (by simp),by simp [f1,hX4,hY4,hZ4]⟩
   have hf1x : b*(1 - X x - Z x)+(a - 1)*Y x=0 := (intrinsicInterior_subset hx).2
   have h0 : 0 < Y x := by
     change 0 < f0 x;rw [hf0_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L0 (-L0 v0_)
       (fun z hz => by rw [← hf0_eq];exact ((hmemP_iff z).mp hz.1).1) hx hv2 hv1
       (by rw [map_sub];have e1 := hf0_eq v1_;have e2 := hf0_eq v2_;simp [f0,hY1,hY2] at e1 e2;linarith)
   have h2 : 0 < f2 x := by
     rw [hf2_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L2 (a - L2 v0_)
       (fun z hz => by rw [← hf2_eq];exact ((hmemP_iff z).mp hz.1).2.2.1) hx hv1 hv2
       (by rw [map_sub];have e1 := hf2_eq v1_;have e2 := hf2_eq v2_;dsimp only [f2] at e1 e2;rw [hX1,hY1,hZ1] at e1;rw [hX2,hY2,hZ2] at e2;linarith)
   have h4 : 0 < Z x := by
     change 0 < f4 x;rw [hf4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (-L4 v0_)
       (fun z hz => by rw [← hf4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2) hx hv4 hv1
       (by rw [map_sub];have e1 := hf4_eq v1_;have e4 := hf4_eq v4_;simp [f4,hZ1,hZ4] at e1 e4;linarith)
   have hs : 0 < 1 - Y x / b - Z x := by
     have hrel : b*(1 - Y x / b - Z x)=b*X x - a*Y x := by field_simp [hb.ne'];linarith
     have hpos : 0 < b*X x - a*Y x := by
       have hcomb : b*(a*(1 - Y x - Z x)+(b - 1)*X x) - a*(b*(1 - X x - Z x)+(a - 1)*Y x) =
           (a+b - 1)*(b*X x - a*Y x) := by ring
       dsimp only [f2] at h2;nlinarith only [hcomb,h2,hf1x,hb,hab]
     exact pos_of_mul_pos_right (by linarith) hb.le
   refine ⟨1 - Y x / b - Z x,Y x / b,Z x,hs,div_pos h0 hb,h4,by ring,?_⟩
   have hx_eq : x=(1 - Y x / b - Z x)•v1_+(Y x / b)•v2_+Z x•v4_ := by
     have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
     have hXeq : (1 - Y x / b - Z x)+(Y x / b)*a=X x := by field_simp [hb.ne'];linarith
     have hYeq : (Y x / b)*b=Y x := by field_simp [hb.ne']
     conv_lhs => rw [hcoord x]
     rw [hv2']
     calc v0_+X x•(v1_ - v0_)+Y x•(v3_ - v0_)+Z x•(v4_ - v0_)
        =((1 - Y x / b - Z x)+Y x / b+Z x)•v0_ +
           ((1 - Y x / b - Z x)+(Y x / b)*a)•(v1_ - v0_)+((Y x / b)*b)•(v3_ - v0_)+Z x•(v4_ - v0_) := by
           rw [show (1 - Y x / b - Z x)+Y x / b+Z x=1 by ring,one_smul,hXeq,hYeq]
       _=_ := by module
   conv_lhs => rw [hx_eq]
   rw [hφ1_aff _ _ _ (by ring),hφ1_1,hφ1_2]
 have hint_F2 : ∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),
     ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p2_+t•p3_+r•d2 := by
   rintro y ⟨x,hx,rfl⟩
   have hv2 : v2_ ∈ F 2 := ⟨hv_memP _ (by simp),by simp [f2,hX2,hY2,hZ2];ring⟩
   have hv3 : v3_ ∈ F 2 := ⟨hv_memP _ (by simp),by simp [f2,hX3,hY3,hZ3]⟩
   have hv4 : v4_ ∈ F 2 := ⟨hv_memP _ (by simp),by simp [f2,hX4,hY4,hZ4]⟩
   have hf2x : a*(1 - Y x - Z x)+(b - 1)*X x=0 := (intrinsicInterior_subset hx).2
   have h3 : 0 < X x := by
     change 0 < f3 x;rw [hf3_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L3 (-L3 v0_)
       (fun z hz => by rw [← hf3_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.1) hx hv2 hv3
       (by rw [map_sub];have e2 := hf3_eq v2_;have e3 := hf3_eq v3_;simp [f3,hX2,hX3] at e2 e3;linarith)
   have h1 : 0 < f1 x := by
     rw [hf1_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L1 (b - L1 v0_)
       (fun z hz => by rw [← hf1_eq];exact ((hmemP_iff z).mp hz.1).2.1) hx hv3 hv2
       (by rw [map_sub];have e2 := hf1_eq v2_;have e3 := hf1_eq v3_;dsimp only [f1] at e2 e3;rw [hX2,hY2,hZ2] at e2;rw [hX3,hY3,hZ3] at e3;linarith)
   have h4 : 0 < Z x := by
     change 0 < f4 x;rw [hf4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (-L4 v0_)
       (fun z hz => by rw [← hf4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2) hx hv4 hv3
       (by rw [map_sub];have e3 := hf4_eq v3_;have e4 := hf4_eq v4_;simp [f4,hZ3,hZ4] at e3 e4;linarith)
   have ht : 0 < 1 - X x / a - Z x := by
     have hrel : a*(1 - X x / a - Z x)=a*Y x - b*X x := by field_simp [ha.ne'];linarith
     have hpos : 0 < a*Y x - b*X x := by
       have hcomb : a*(b*(1 - X x - Z x)+(a - 1)*Y x) - b*(a*(1 - Y x - Z x)+(b - 1)*X x) =
           (a+b - 1)*(a*Y x - b*X x) := by ring
       dsimp only [f1] at h1;nlinarith only [hcomb,h1,hf2x,ha,hab]
     exact pos_of_mul_pos_right (by linarith) ha.le
   refine ⟨X x / a,1 - X x / a - Z x,Z x,div_pos h3 ha,ht,h4,by ring,?_⟩
   have hx_eq : x=(X x / a)•v2_+(1 - X x / a - Z x)•v3_+Z x•v4_ := by
     have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
     have hXeq : (X x / a)*a=X x := by field_simp [ha.ne']
     have hYeq : (X x / a)*b+(1 - X x / a - Z x)=Y x := by field_simp [ha.ne'];linarith
     conv_lhs => rw [hcoord x]
     rw [hv2']
     calc v0_+X x•(v1_ - v0_)+Y x•(v3_ - v0_)+Z x•(v4_ - v0_)
        =(X x / a+(1 - X x / a - Z x)+Z x)•v0_ +
           ((X x / a)*a)•(v1_ - v0_)+((X x / a)*b+(1 - X x / a - Z x))•(v3_ - v0_)+Z x•(v4_ - v0_) := by
           rw [show X x / a+(1 - X x / a - Z x)+Z x=1 by ring,one_smul,hXeq,hYeq]
       _=_ := by module
   conv_lhs => rw [hx_eq]
   rw [hφ2_aff _ _ _ (by ring),hφ2_2,hφ2_3]
 have hint_F3 : ∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),
     ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p3_+t•p0_+r•d3 := by
   rintro y ⟨x,hx,rfl⟩
   have hv0 : v0_ ∈ F 3 := ⟨hv_memP _ (by simp),by simp [f3,hX0]⟩
   have hv3 : v3_ ∈ F 3 := ⟨hv_memP _ (by simp),by simp [f3,hX3]⟩
   have hv4 : v4_ ∈ F 3 := ⟨hv_memP _ (by simp),by simp [f3,hX4]⟩
   have hXx : X x=0 := (intrinsicInterior_subset hx).2
   have h0 : 0 < Y x := by
     change 0 < f0 x;rw [hf0_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L0 (-L0 v0_)
       (fun z hz => by rw [← hf0_eq];exact ((hmemP_iff z).mp hz.1).1) hx hv3 hv0
       (by rw [map_sub];have e0 := hf0_eq v0_;have e3 := hf0_eq v3_;simp [f0,hY0,hY3] at e0 e3;linarith)
   have h2 : 0 < f2 x := by
     rw [hf2_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L2 (a - L2 v0_)
       (fun z hz => by rw [← hf2_eq];exact ((hmemP_iff z).mp hz.1).2.2.1) hx hv0 hv3
       (by rw [map_sub];have e0 := hf2_eq v0_;have e3 := hf2_eq v3_;simp [f2,hX0,hY0,hZ0,hX3,hY3,hZ3] at e0 e3;linarith)
   have h4 : 0 < Z x := by
     change 0 < f4 x;rw [hf4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (-L4 v0_)
       (fun z hz => by rw [← hf4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2) hx hv4 hv0
       (by rw [map_sub];have e0 := hf4_eq v0_;have e4 := hf4_eq v4_;simp [f4,hZ0,hZ4] at e0 e4;linarith)
   have ht : 0 < 1 - Y x - Z x := by dsimp only [f2] at h2;rw [hXx] at h2;nlinarith only [h2,ha]
   refine ⟨Y x,1 - Y x - Z x,Z x,h0,ht,h4,by ring,?_⟩
   have hx_eq : x=Y x•v3_+(1 - Y x - Z x)•v0_+Z x•v4_ := by
     conv_lhs => rw [hcoord x]
     rw [hXx,zero_smul,add_zero,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
   conv_lhs => rw [hx_eq]
   rw [hφ3_aff _ _ _ (by ring),hφ3_3,hφ3_0]
 exact ⟨hint_F4,hint_F0,hint_F1,hint_F2,hint_F3⟩
private lemma quad_flap_disjoint {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_))
   {p0_ p1_ p2_ p3_ d0 d1 d2 d3 : E2}
   (hp2_eq : p2_ - p0_=a•(p1_ - p0_)+b•(p3_ - p0_))
   (hdet0 : det2 (p1_ - p0_) (p3_ - p0_) ≠ 0)
   (hdet_12_10 : det2 (p2_ - p1_) (p0_ - p1_)=b*det2 (p1_ - p0_) (p3_ - p0_))
   (hdet_23_20 : det2 (p3_ - p2_) (p0_ - p2_)=a*det2 (p1_ - p0_) (p3_ - p0_))
   (hdet_30_31 : det2 (p0_ - p3_) (p1_ - p3_)=det2 (p1_ - p0_) (p3_ - p0_))
   (hv10 : v1_ ≠ v0_) (hv21 : v2_ ≠ v1_) (hv32 : v3_ ≠ v2_) (hv03 : v0_ ≠ v3_)
   (hv40 : v4_ ≠ v0_) (hv41 : v4_ ≠ v1_) (hv42 : v4_ ≠ v2_) (hv43 : v4_ ≠ v3_)
   (hp10_ne : p1_ ≠ p0_) (hp21_ne : p2_ ≠ p1_) (hp32_ne : p3_ ≠ p2_) (hp03_ne : p0_ ≠ p3_)
   (hd0_p0 : d0 ≠ p0_) (hd0_p1 : d0 ≠ p1_) (hd1_p1 : d1 ≠ p1_) (hd1_p2 : d1 ≠ p2_)
   (hd2_p2 : d2 ≠ p2_) (hd2_p3 : d2 ≠ p3_) (hd3_p3 : d3 ≠ p3_) (hd3_p0 : d3 ≠ p0_)
   (hdist01 : dist p1_ p0_=dist v1_ v0_) (hdist12 : dist p2_ p1_=dist v2_ v1_)
   (hdist23 : dist p3_ p2_=dist v3_ v2_) (hdist30 : dist p0_ p3_=dist v0_ v3_)
   (hdist03 : dist p3_ p0_=dist v3_ v0_) (hdist13 : dist p1_ p3_=dist v1_ v3_) (hdist02 : dist p2_ p0_=dist v2_ v0_)
   (hd0_0 : dist d0 p0_=dist v4_ v0_) (hd0_1 : dist d0 p1_=dist v4_ v1_)
   (hd1_1 : dist d1 p1_=dist v4_ v1_) (hd1_2 : dist d1 p2_=dist v4_ v2_)
   (hd2_2 : dist d2 p2_=dist v4_ v2_) (hd2_3 : dist d2 p3_=dist v4_ v3_)
   (hd3_3 : dist d3 p3_=dist v4_ v3_) (hd3_0 : dist d3 p0_=dist v4_ v0_)
   (hsign_n0 : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0 - p0_) < 0)
   (hsign_n1 : det2 (p2_ - p1_) (p0_ - p1_)*det2 (p2_ - p1_) (d1 - p1_) < 0)
   (hsign_n2 : det2 (p3_ - p2_) (p0_ - p2_)*det2 (p3_ - p2_) (d2 - p2_) < 0)
   (hsign_n3 : det2 (p0_ - p3_) (p1_ - p3_)*det2 (p0_ - p3_) (d3 - p3_) < 0)
   {S0 S1 S2 S3 : Set E2}
   (hint_F0 : ∀ y ∈ S0,∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p0_+t•p1_+r•d0)
   (hint_F1 : ∀ y ∈ S1,∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p1_+t•p2_+r•d1)
   (hint_F2 : ∀ y ∈ S2,∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p2_+t•p3_+r•d2)
   (hint_F3 : ∀ y ∈ S3,∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p3_+t•p0_+r•d3) :
   Disjoint S0 S1 /\ Disjoint S1 S2 /\ Disjoint S2 S3 /\ Disjoint S3 S0 /\ Disjoint S0 S2 /\ Disjoint S1 S3 := by
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(v1_ - v0_)+r2_•(v3_ - v0_)+r3•(v4_ - v0_)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![v1_ - v0_,v3_ - v0_,v4_ - v0_] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hdisj_01 : Disjoint (S0) (S1) := by
   rw [Set.disjoint_left];intro y hy0 hy1
   have h0 := hint_F0 y hy0
   have h1' := hint_F1 y hy1
   have h1 : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•p2_+t'•p1_+r'•d1 := by
     rcases h1' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩;exact ⟨s',t',r',hs',ht',hr',by linarith,by abel⟩
   have hli1 : LinearIndependent ℝ ![v0_ - v1_,v2_ - v1_,v4_ - v1_] := by
     rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
     simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
     have hv01 : v0_ - v1_=(-1 : ℝ)•(v1_ - v0_) := by rw [neg_smul,one_smul];abel
     have hv21' : v2_ - v1_=(a - 1)•(v1_ - v0_)+b•(v3_ - v0_) := by
       have : v2_ - v1_=(v2_ - v0_) - (v1_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     have hv41' : v4_ - v1_=(-1 : ℝ)•(v1_ - v0_)+(v4_ - v0_) := by rw [neg_smul,one_smul];abel
     have hcomb : (-g 0+(a - 1)*g 1 - g 2)•(v1_ - v0_)+(b*g 1)•(v3_ - v0_)+g 2•(v4_ - v0_)=0 := by
       rw [← hg,hv01,hv21',hv41'];module
     obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
     have hg1 : g 1=0 := by nlinarith only [c2,hb]
     intro i;fin_cases i
     · show g 0=0;rw [hg1,c3] at c1;linarith
     · exact hg1
     · exact c3
   have hdet_1 : det2 (p0_ - p1_) (p2_ - p1_)=-b*det2 (p1_ - p0_) (p3_ - p0_) := by
     rw [det2_symm,hdet_12_10];ring
   have hdet_01_d0 : det2 (p0_ - p1_) (d0 - p1_)=-det2 (p1_ - p0_) (d0 - p0_) := by unfold det2;simp;ring
   have hopp1 : det2 (p0_ - p1_) (p2_ - p1_)*det2 (p0_ - p1_) (d0 - p1_) < 0 := by
     rw [hdet_1,hdet_01_d0]
     have : -b*det2 (p1_ - p0_) (p3_ - p0_)*-det2 (p1_ - p0_) (d0 - p0_) =
         b*(det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0 - p0_)) := by ring
     rw [this];exact mul_neg_of_pos_of_neg hb hsign_n0
   exact open_triangle_disjoint_flaps
     (linearIndependent_unit_3 (snz hv10.symm) (snz hv21) (snz hv41) hli1)
     hv10.symm hv21 hv41 hp10_ne.symm hp21_ne hd0_p1 hd1_p1
     (by rw [dist_comm p0_ p1_,dist_comm v0_ v1_];exact hdist01) hdist12
     (by rw [dist_comm p0_ p2_,dist_comm v0_ v2_];exact hdist02)
     hd0_1 (by rw [dist_comm p0_ d0,dist_comm v0_ v4_];exact hd0_0)
     hd1_1 (by rw [dist_comm p2_ d1,dist_comm v2_ v4_];exact hd1_2)
     (by rw [hdet_1];exact mul_ne_zero (by linarith) hdet0) hopp1 hsign_n1 y y h0 h1 rfl
 have hdisj_12 : Disjoint (S1) (S2) := by
   rw [Set.disjoint_left];intro y hy1 hy2
   have h1 := hint_F1 y hy1
   have h2' := hint_F2 y hy2
   have h2 : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•p3_+t'•p2_+r'•d2 := by
     rcases h2' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩;exact ⟨s',t',r',hs',ht',hr',by linarith,by abel⟩
   have hli2 : LinearIndependent ℝ ![v1_ - v2_,v3_ - v2_,v4_ - v2_] := by
     rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
     simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
     have hv12' : v1_ - v2_=(1 - a)•(v1_ - v0_)+(-b)•(v3_ - v0_) := by
       have : v1_ - v2_=(v1_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
     have hv32' : v3_ - v2_=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
       have : v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
     have hv42' : v4_ - v2_=(-a)•(v1_ - v0_)+(-b)•(v3_ - v0_)+(v4_ - v0_) := by
       have : v4_ - v2_=(v4_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,neg_smul,neg_smul];abel
     have hcomb : ((1 - a)*g 0 - a*g 1 - a*g 2)•(v1_ - v0_) +
         (-b*g 0+(1 - b)*g 1 - b*g 2)•(v3_ - v0_)+g 2•(v4_ - v0_)=0 := by
       rw [← hg,hv12',hv32',hv42'];module
     obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
     have hsum_det : (a+b - 1)*g 0=0 := by linear_combination (b - 1)*c1 - a*c2 - a*c3
     have hg0 : g 0=0 := by nlinarith only [hsum_det,hab]
     have hg1 : g 1=0 := by nlinarith only [c1,c2,c3,hg0,ha,hb]
     intro i;fin_cases i;exact hg0;exact hg1;exact c3
   have hdet_2 : det2 (p1_ - p2_) (p3_ - p2_)=-(a+b - 1)*det2 (p1_ - p0_) (p3_ - p0_) := by
     have h12 : p1_ - p2_=(1 - a)•(p1_ - p0_)+(-b)•(p3_ - p0_) := by
       have : p1_ - p2_=(p1_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_eq,sub_smul,one_smul,neg_smul];abel
     have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_eq,sub_smul,one_smul,neg_smul];abel
     rw [h12,h32,det2_add_left,det2_add_right,det2_add_right,det2_smul_left,det2_smul_left,
       det2_smul_left,det2_smul_left,det2_smul_right,det2_smul_right,det2_smul_right,
       det2_smul_right,det2_self,det2_self,det2_symm (p3_ - p0_) (p1_ - p0_)];ring
   have hdet_12_d1 : det2 (p1_ - p2_) (d1 - p2_)=-det2 (p2_ - p1_) (d1 - p1_) := by unfold det2;simp;ring
   have hopp1 : det2 (p1_ - p2_) (p3_ - p2_)*det2 (p1_ - p2_) (d1 - p2_) < 0 := by
     rw [hdet_2,hdet_12_d1]
     rw [hdet_12_10] at hsign_n1
     have hneg : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p2_ - p1_) (d1 - p1_) < 0 := by nlinarith only [hsign_n1,hb]
     nlinarith only [hneg,hab]
   have hopp2 : det2 (p3_ - p2_) (p1_ - p2_)*det2 (p3_ - p2_) (d2 - p2_) < 0 := by
     rw [det2_symm,hdet_2]
     rw [hdet_23_20] at hsign_n2
     have hneg : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p3_ - p2_) (d2 - p2_) < 0 := by nlinarith only [hsign_n2,ha]
     nlinarith only [hneg,hab]
   exact open_triangle_disjoint_flaps
     (linearIndependent_unit_3 (snz hv21.symm) (snz hv32) (snz hv42) hli2)
     hv21.symm hv32 hv42 hp21_ne.symm hp32_ne hd1_p2 hd2_p2
     (by rw [dist_comm p1_ p2_,dist_comm v1_ v2_];exact hdist12) hdist23 hdist13
     hd1_2 (by rw [dist_comm p1_ d1,dist_comm v1_ v4_];exact hd1_1)
     hd2_2 (by rw [dist_comm p3_ d2,dist_comm v3_ v4_];exact hd2_3)
     (by rw [hdet_2];exact mul_ne_zero (by linarith) hdet0) hopp1 hopp2 y y h1 h2 rfl
 have hdisj_23 : Disjoint (S2) (S3) := by
   rw [Set.disjoint_left];intro y hy2 hy3
   have h2 := hint_F2 y hy2
   have h3' := hint_F3 y hy3
   have h3 : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•p0_+t'•p3_+r'•d3 := by
     rcases h3' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩;exact ⟨s',t',r',hs',ht',hr',by linarith,by abel⟩
   have hli3 : LinearIndependent ℝ ![v2_ - v3_,v0_ - v3_,v4_ - v3_] := by
     rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
     simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
     have hv23' : v2_ - v3_=a•(v1_ - v0_)+(b - 1)•(v3_ - v0_) := by
       have : v2_ - v3_=(v2_ - v0_) - (v3_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     have hv03' : v0_ - v3_=(-1 : ℝ)•(v3_ - v0_) := by rw [neg_smul,one_smul];abel
     have hv43' : v4_ - v3_=(-1 : ℝ)•(v3_ - v0_)+(v4_ - v0_) := by rw [neg_smul,one_smul];abel
     have hcomb : (a*g 0)•(v1_ - v0_)+((b - 1)*g 0 - g 1 - g 2)•(v3_ - v0_)+g 2•(v4_ - v0_)=0 := by
       rw [← hg,hv23',hv03',hv43'];module
     obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
     have hg0 : g 0=0 := by nlinarith only [c1,ha]
     intro i;fin_cases i
     · exact hg0
     · show g 1=0;rw [hg0,c3] at c2;linarith
     · exact c3
   have hdet_3 : det2 (p2_ - p3_) (p0_ - p3_)=-a*det2 (p1_ - p0_) (p3_ - p0_) := by
     have h23 : p2_ - p3_=a•(p1_ - p0_)+(b - 1)•(p3_ - p0_) := by
       have : p2_ - p3_=(p2_ - p0_) - (p3_ - p0_) := by abel
       rw [this,hp2_eq,sub_smul,one_smul];abel
     have h03 : p0_ - p3_=(-1 : ℝ)•(p3_ - p0_) := by rw [neg_smul,one_smul];abel
     rw [h23,h03,det2_add_left,det2_smul_left,det2_smul_left,det2_smul_right,det2_smul_right,det2_self];ring
   have hdet_23_d2 : det2 (p2_ - p3_) (d2 - p3_)=-det2 (p3_ - p2_) (d2 - p2_) := by unfold det2;simp;ring
   have hopp1 : det2 (p2_ - p3_) (p0_ - p3_)*det2 (p2_ - p3_) (d2 - p3_) < 0 := by
     rw [hdet_3,hdet_23_d2];rw [hdet_23_20] at hsign_n2
     have hneg : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p3_ - p2_) (d2 - p2_) < 0 := by nlinarith only [hsign_n2,ha]
     nlinarith only [hneg,ha]
   have hopp2 : det2 (p0_ - p3_) (p2_ - p3_)*det2 (p0_ - p3_) (d3 - p3_) < 0 := by
     rw [det2_symm,hdet_3];rw [hdet_30_31] at hsign_n3
     nlinarith only [hsign_n3,ha]
   exact open_triangle_disjoint_flaps
     (linearIndependent_unit_3 (snz hv32.symm) (snz hv03) (snz hv43) hli3)
     hv32.symm hv03 hv43 hp32_ne.symm hp03_ne hd2_p3 hd3_p3
     (by rw [dist_comm p2_ p3_,dist_comm v2_ v3_];exact hdist23) hdist30 hdist02
     hd2_3 (by rw [dist_comm p2_ d2,dist_comm v2_ v4_];exact hd2_2)
     hd3_3 (by rw [dist_comm p0_ d3,dist_comm v0_ v4_];exact hd3_0)
     (by rw [hdet_3];exact mul_ne_zero (by linarith) hdet0) hopp1 hopp2 y y h2 h3 rfl
 have hdisj_30 : Disjoint (S3) (S0) := by
   rw [Set.disjoint_left];intro y hy3 hy0
   have h3 := hint_F3 y hy3
   have h0' := hint_F0 y hy0
   have h0 : ∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•p1_+t'•p0_+r'•d0 := by
     rcases h0' with ⟨t',s',r',ht',hs',hr',hsum,rfl⟩;exact ⟨s',t',r',hs',ht',hr',by linarith,by abel⟩
   have hli0 : LinearIndependent ℝ ![v3_ - v0_,v1_ - v0_,v4_ - v0_] := by
     let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
     have hcomp := hli.comp σ σ.injective
     have heq : ![v1_ - v0_,v3_ - v0_,v4_ - v0_] ∘ σ=![v3_ - v0_,v1_ - v0_,v4_ - v0_] := by
       ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]
     rwa [heq] at hcomp
   have hdet_0 : det2 (p3_ - p0_) (p1_ - p0_)=-det2 (p1_ - p0_) (p3_ - p0_) := det2_symm _ _
   have hdet_30_d3 : det2 (p3_ - p0_) (d3 - p0_)=-det2 (p0_ - p3_) (d3 - p3_) := by unfold det2;simp;ring
   have hopp1 : det2 (p3_ - p0_) (p1_ - p0_)*det2 (p3_ - p0_) (d3 - p0_) < 0 := by
     rw [hdet_0,hdet_30_d3];rw [hdet_30_31] at hsign_n3;linarith
   have hopp2 : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0 - p0_) < 0 := hsign_n0
   exact open_triangle_disjoint_flaps
     (linearIndependent_unit_3 (snz hv03.symm) (snz hv10) (snz hv40) hli0)
     hv03.symm hv10 hv40 hp03_ne.symm hp10_ne hd3_p0 hd0_p0
     hdist03 hdist01 (by rw [dist_comm p3_ p1_,dist_comm v3_ v1_];exact hdist13)
     hd3_0 (by rw [dist_comm p3_ d3,dist_comm v3_ v4_];exact hd3_3)
     hd0_0 (by rw [dist_comm p1_ d0,dist_comm v1_ v4_];exact hd0_1)
     (by rw [hdet_0];exact neg_ne_zero.mpr hdet0) hopp1 hopp2 y y h3 h0 rfl
 have hdisj_02 : Disjoint (S0) (S2) := by
   rw [Set.disjoint_left];intro y hy0 hy2
   exact open_triangle_disjoint_opposite_quad_flaps ha hb hab hv2_ hli hp2_eq hdet0
     hdist01 hdist03 hdist13 hd0_0 hd0_1 hd2_2 hd2_3 hsign_n0 hsign_n2 y y (hint_F0 y hy0) (hint_F2 y hy2) rfl
 have hdisj_13 : Disjoint (S1) (S3) := by
   rw [Set.disjoint_left];intro y hy1 hy3
   have hli_sw : LinearIndependent ℝ ![v3_ - v0_,v1_ - v0_,v4_ - v0_] := by
     let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
     have hcomp := hli.comp σ σ.injective
     have heq : ![v1_ - v0_,v3_ - v0_,v4_ - v0_] ∘ σ=![v3_ - v0_,v1_ - v0_,v4_ - v0_] := by
       ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]
     rwa [heq] at hcomp
   have hsign3' : det2 (p3_ - p0_) (p1_ - p0_)*det2 (p3_ - p0_) (d3 - p0_) < 0 := by
     have h1 : det2 (p3_ - p0_) (p1_ - p0_)=-det2 (p1_ - p0_) (p3_ - p0_) := det2_symm _ _
     have h2 : det2 (p3_ - p0_) (d3 - p0_)=-det2 (p0_ - p3_) (d3 - p3_) := by unfold det2;simp;ring
     rw [h1,h2];rw [hdet_30_31] at hsign_n3;linarith
   have hsign1' : det2 (p1_ - p2_) (p0_ - p2_)*det2 (p1_ - p2_) (d1 - p2_) < 0 := by
     have h1 : det2 (p1_ - p2_) (p0_ - p2_)=-det2 (p2_ - p1_) (p0_ - p1_) := by unfold det2;simp;ring
     have h2 : det2 (p1_ - p2_) (d1 - p2_)=-det2 (p2_ - p1_) (d1 - p1_) := by unfold det2;simp;ring
     rw [h1,h2];linarith
   have h3_sw : ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p0_+t•p3_+r•d3 := by
     rcases hint_F3 y hy3 with ⟨t,s,r,ht,hs,hr,hsum,rfl⟩;exact ⟨s,t,r,hs,ht,hr,by linarith,by abel⟩
   have h1_sw : ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p2_+t•p1_+r•d1 := by
     rcases hint_F1 y hy1 with ⟨t,s,r,ht,hs,hr,hsum,rfl⟩;exact ⟨s,t,r,hs,ht,hr,by linarith,by abel⟩
   exact open_triangle_disjoint_opposite_quad_flaps hb ha (by linarith)
     (by rw [hv2_,add_comm]) hli_sw (by rw [hp2_eq,add_comm])
     (by rw [det2_symm];exact neg_ne_zero.mpr hdet0)
     hdist03 hdist01 (by rw [dist_comm p3_ p1_,dist_comm v3_ v1_];exact hdist13)
     hd3_0 hd3_3 hd1_2 hd1_1 hsign3' hsign1' y y h3_sw h1_sw rfl
 exact ⟨hdisj_01,hdisj_12,hdisj_23,hdisj_30,hdisj_02,hdisj_13⟩
private lemma quad_base_disjoint {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (ha : 0 < a) (hb : 0 < b)
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=v0_+cx (q - v0_)•(v1_ - v0_)+cy (q - v0_)•(v3_ - v0_)+cz (q - v0_)•(v4_ - v0_))
   {φB φ0 φ1 φ2 φ3 : E3 -> E2} {p0_ p1_ p2_ p3_ n0 n1 n2 n3 : E2}
   (hp2_eq : p2_ - p0_=a•(p1_ - p0_)+b•(p3_ - p0_))
   (hp10_ne : p1_ ≠ p0_) (hp21_ne : p2_ ≠ p1_) (hp32_ne : p3_ ≠ p2_) (hp03_ne : p0_ ≠ p3_)
   (hφB_0 : φB v0_=p0_) (hφB_1 : φB v1_=p1_) (hφB_3 : φB v3_=p3_)
   (hφB_aff : ∀ r s t : ℝ,r+s+t=1 -> φB (r•v0_+s•v1_+t•v3_)=r•φB v0_+s•φB v1_+t•φB v3_)
   (hn0_orth : inner ℝ (‖p1_ - p0_‖⁻¹•(p1_ - p0_)) n0=0) (hn0_neg : inner ℝ (p3_ - p0_) n0 < 0)
   (hn1_orth : inner ℝ (‖p2_ - p1_‖⁻¹•(p2_ - p1_)) n1=0) (hn1_neg : inner ℝ (p0_ - p1_) n1 < 0)
   (hn2_orth : inner ℝ (‖p3_ - p2_‖⁻¹•(p3_ - p2_)) n2=0) (hn2_neg : inner ℝ (p0_ - p2_) n2 < 0)
   (hn3_orth : inner ℝ (‖p0_ - p3_‖⁻¹•(p0_ - p3_)) n3=0) (hn3_neg : inner ℝ (p1_ - p3_) n3 < 0)
   (hφ0_4n : 0 < inner ℝ (φ0 v4_ - p0_) n0)
   (hφ1_4n : 0 < inner ℝ (φ1 v4_ - p1_) n1)
   (hφ2_4n : 0 < inner ℝ (φ2 v4_ - p2_) n2)
   (hφ3_4n : 0 < inner ℝ (φ3 v4_ - p3_) n3) :
   let P : Set E3 := convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - v0_)
   let Y : E3 -> ℝ := fun q => cy (q - v0_)
   let Z : E3 -> ℝ := fun q => cz (q - v0_)
   let f0 : E3 -> ℝ := fun q => Y q
   let f1 : E3 -> ℝ := fun q => b*(1 - X q - Z q)+(a - 1)*Y q
   let f2 : E3 -> ℝ := fun q => a*(1 - Y q - Z q)+(b - 1)*X q
   let f3 : E3 -> ℝ := fun q => X q
   let f4 : E3 -> ℝ := fun q => Z q
   let F : Fin 5 -> Set E3 := ![{q ∈ P | f0 q=0},{q ∈ P | f1 q=0},{q ∈ P | f2 q=0},{q ∈ P | f3 q=0},{q ∈ P | f4 q=0}]
   (∀ x ∈ intrinsicInterior ℝ (F 4),0 < f0 x /\ 0 < f1 x /\ 0 < f2 x /\ 0 < f3 x) →
   (∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p0_+t•p1_+r•φ0 v4_) →
   (∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p1_+t•p2_+r•φ1 v4_) →
   (∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p2_+t•p3_+r•φ2 v4_) →
   (∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p3_+t•p0_+r•φ3 v4_) →
   Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ0 '' intrinsicInterior ℝ (F 0)) ∧
   Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ1 '' intrinsicInterior ℝ (F 1)) ∧
   Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ2 '' intrinsicInterior ℝ (F 2)) ∧
   Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ3 '' intrinsicInterior ℝ (F 3)) := by
 intro P X Y Z f0 f1 f2 f3 f4 F hint_F4 hint_F0 hint_F1 hint_F2 hint_F3
 change ∀ q : E3,q=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) at hcoord
 let d0 := φ0 v4_;let d1 := φ1 v4_;let d2 := φ2 v4_;let d3 := φ3 v4_
 have hbase_neg : ∀ {q : E3},q ∈ intrinsicInterior ℝ (F 4) →
     inner ℝ (φB q - p0_) n0 < 0 /\ inner ℝ (φB q - p1_) n1 < 0 ∧
     inner ℝ (φB q - p2_) n2 < 0 /\ inner ℝ (φB q - p3_) n3 < 0 := fun {q} hq => by
   obtain ⟨h0,h1,h2,h3⟩ := hint_F4 q hq
   have hZq : Z q=0 := (intrinsicInterior_subset hq).2
   have hφBq : φB q=p0_+X q•(p1_ - p0_)+Y q•(p3_ - p0_) := by
     have hq_comb : q=(1 - X q - Y q)•v0_+X q•v1_+Y q•v3_ := by
       conv_lhs => rw [hcoord q]
       rw [hZq,zero_smul,add_zero,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
     conv_lhs => rw [hq_comb]
     rw [hφB_aff _ _ _ (by ring),hφB_0,hφB_1,hφB_3,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
   have hq0_orth : inner ℝ (p1_ - p0_) n0=0 := by
     have := hn0_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
     exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp10_ne)))
   have hq1_orth : inner ℝ (p2_ - p1_) n1=0 := by
     have := hn1_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
     exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp21_ne)))
   have hq2_orth : inner ℝ (p3_ - p2_) n2=0 := by
     have := hn2_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
     exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp32_ne)))
   have hq3_orth : inner ℝ (p0_ - p3_) n3=0 := by
     have := hn3_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
     exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp03_ne)))
   refine ⟨?_,?_,?_,?_⟩
   · have : φB q - p0_=X q•(p1_ - p0_)+Y q•(p3_ - p0_) := by rw [hφBq];abel
     rw [this,inner_add_left,inner_smul_left,inner_smul_left]
     simp only [conj_trivial,hq0_orth,mul_zero,zero_add];exact mul_neg_of_pos_of_neg h0 hn0_neg
   · have h21 : p2_ - p1_=(a - 1)•(p1_ - p0_)+b•(p3_ - p0_) := by
       have : p2_ - p1_=(p2_ - p0_) - (p1_ - p0_) := by abel
       rw [this,hp2_eq,sub_smul,one_smul];abel
     have hsub : φB q - p1_=(Y q / b)•(p2_ - p1_)+(f1 q / b)•(p0_ - p1_) := by
       rw [hφBq,h21];dsimp only [f1];rw [hZq]
       have h1' : Y q / b*(a - 1) - (b*(1 - X q - 0)+(a - 1)*Y q) / b=X q - 1 := by field_simp [hb.ne'];ring
       have h2' : Y q / b*b=Y q := by field_simp [hb.ne']
       have : p0_ - p1_=-(p1_ - p0_) := by abel
       rw [this,smul_add,smul_neg,smul_smul,smul_smul,h2']
       calc p0_+X q•(p1_ - p0_)+Y q•(p3_ - p0_) - p1_
          =(X q - 1)•(p1_ - p0_)+Y q•(p3_ - p0_) := by rw [sub_smul,one_smul];abel
         _=_ := by rw [← h1',sub_smul];abel
     rw [hsub,inner_add_left,inner_smul_left,inner_smul_left]
     simp only [conj_trivial,hq1_orth,mul_zero,zero_add]
     exact mul_neg_of_pos_of_neg (div_pos h1 hb) hn1_neg
   · have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
       have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
       rw [this,hp2_eq,sub_smul,one_smul,neg_smul];abel
     have h02 : p0_ - p2_=(-a)•(p1_ - p0_)+(-b)•(p3_ - p0_) := by
       have : p0_ - p2_=-(p2_ - p0_) := by abel
       rw [this,hp2_eq,neg_add,← neg_smul,← neg_smul]
     have hsub : φB q - p2_=((a*Y q - b*X q) / a)•(p3_ - p2_)+(f2 q / a)•(p0_ - p2_) := by
       rw [hφBq,h32,h02];dsimp only [f2];rw [hZq]
       have h1' : (a*Y q - b*X q) / a*(-a)+(a*(1 - Y q - 0)+(b - 1)*X q) / a*(-a)=X q - a := by
         field_simp [ha.ne'];ring
       have h2' : (a*Y q - b*X q) / a*(1 - b)+(a*(1 - Y q - 0)+(b - 1)*X q) / a*(-b)=Y q - b := by
         field_simp [ha.ne'];ring
       have hp2_sub : p0_+X q•(p1_ - p0_)+Y q•(p3_ - p0_) - p2_ =
           (X q - a)•(p1_ - p0_)+(Y q - b)•(p3_ - p0_) := by
         have : p2_=p0_+a•(p1_ - p0_)+b•(p3_ - p0_) := by rw [eq_add_of_sub_eq hp2_eq];abel
         conv_lhs => rw [this]
         rw [sub_smul,sub_smul];abel
       rw [hp2_sub,← h1',← h2']
       simp only [add_smul,smul_add,smul_smul];abel
     rw [hsub,inner_add_left,inner_smul_left,inner_smul_left]
     simp only [conj_trivial,hq2_orth,mul_zero,zero_add]
     exact mul_neg_of_pos_of_neg (div_pos h2 ha) hn2_neg
   · have hsub : φB q - p3_=(1 - Y q - X q)•(p0_ - p3_)+X q•(p1_ - p3_) := by
       rw [hφBq];module
     rw [hsub,inner_add_left,inner_smul_left,inner_smul_left]
     simp only [conj_trivial,hq3_orth,mul_zero,zero_add]
     exact mul_neg_of_pos_of_neg h3 hn3_neg
 have hflap_pos : ∀ {u2 v2 w2 n : E2},inner ℝ (v2 - u2) n=0 -> 0 < inner ℝ (w2 - u2) n →
     ∀ {y : E2},(∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•u2+t•v2+r•w2) →
     0 < inner ℝ (y - u2) n := by
   rintro u2 v2 w2 n horth hw y ⟨s,t,r,_,_,hr,hstr,rfl⟩
   have hsub : (s•u2+t•v2+r•w2) - u2=t•(v2 - u2)+r•(w2 - u2) := by
     calc (s•u2+t•v2+r•w2) - u2=(s•u2+t•v2+r•w2) - (s+t+r)•u2 := by rw [hstr,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [hsub,inner_add_left,inner_smul_left,inner_smul_left]
   simp only [conj_trivial,horth,mul_zero,zero_add];exact mul_pos hr hw
 have hq0_orth' : inner ℝ (p1_ - p0_) n0=0 := by
   have := hn0_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
   exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp10_ne)))
 have hq1_orth' : inner ℝ (p2_ - p1_) n1=0 := by
   have := hn1_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
   exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp21_ne)))
 have hq2_orth' : inner ℝ (p3_ - p2_) n2=0 := by
   have := hn2_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
   exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp32_ne)))
 have hq3_orth' : inner ℝ (p0_ - p3_) n3=0 := by
   have := hn3_orth;rw [inner_smul_left] at this;simp only [conj_trivial] at this
   exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (snz hp03_ne)))
 have hdisj_40 : Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ0 '' intrinsicInterior ℝ (F 0)) := by
   rw [Set.disjoint_left];rintro y ⟨x,hx,rfl⟩ hy
   linarith [(hbase_neg hx).1,hflap_pos hq0_orth' hφ0_4n (hint_F0 (φB x) hy)]
 have hdisj_41 : Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ1 '' intrinsicInterior ℝ (F 1)) := by
   rw [Set.disjoint_left];rintro y ⟨x,hx,rfl⟩ hy
   linarith [(hbase_neg hx).2.1,hflap_pos hq1_orth' hφ1_4n (hint_F1 (φB x) hy)]
 have hdisj_42 : Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ2 '' intrinsicInterior ℝ (F 2)) := by
   rw [Set.disjoint_left];rintro y ⟨x,hx,rfl⟩ hy
   linarith [(hbase_neg hx).2.2.1,hflap_pos hq2_orth' hφ2_4n (hint_F2 (φB x) hy)]
 have hdisj_43 : Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ3 '' intrinsicInterior ℝ (F 3)) := by
   rw [Set.disjoint_left];rintro y ⟨x,hx,rfl⟩ hy
   linarith [(hbase_neg hx).2.2.2,hflap_pos hq3_orth' hφ3_4n (hint_F3 (φB x) hy)]
 exact ⟨hdisj_40,hdisj_41,hdisj_42,hdisj_43⟩
private lemma unfold_quad_pyramid {v0_ v1_ v2_ v3_ v4_ : E3} {a b : ℝ}
   (hli : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_,v4_ - v0_])
   (ha : 0 < a) (hb : 0 < b) (hab : 1 < a+b)
   (hv2_ : v2_ - v0_=a•(v1_ - v0_)+b•(v3_ - v0_)) :
   HasNonOverlappingEdgeUnfolding (convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)) := by
 classical
 let P : Set E3 := convexHull ℝ ({v0_,v1_,v2_,v3_,v4_} : Set E3)
 obtain ⟨cx,cy,cz,hcoord,hX1,hY1,hZ1,hX3,hY3,hZ3,hX4,hY4,hZ4,hX2,hY2,hZ2⟩ :=
   quad_coords_exist hli hv2_
 let X : E3 -> ℝ := fun q => cx (q - v0_)
 let Y : E3 -> ℝ := fun q => cy (q - v0_)
 let Z : E3 -> ℝ := fun q => cz (q - v0_)
 change ∀ q : E3,q=v0_+X q•(v1_ - v0_)+Y q•(v3_ - v0_)+Z q•(v4_ - v0_) at hcoord
 change X v1_=1 at hX1;change Y v1_=0 at hY1;change Z v1_=0 at hZ1
 change X v3_=0 at hX3;change Y v3_=1 at hY3;change Z v3_=0 at hZ3
 change X v4_=0 at hX4;change Y v4_=0 at hY4;change Z v4_=1 at hZ4
 change X v2_=a at hX2;change Y v2_=b at hY2;change Z v2_=0 at hZ2
 have hX0 : X v0_=0 := by simp [X]
 have hY0 : Y v0_=0 := by simp [Y]
 have hZ0 : Z v0_=0 := by simp [Z]
 let f0 : E3 -> ℝ := fun q => Y q
 let f1 : E3 -> ℝ := fun q => b*(1 - X q - Z q)+(a - 1)*Y q
 let f2 : E3 -> ℝ := fun q => a*(1 - Y q - Z q)+(b - 1)*X q
 let f3 : E3 -> ℝ := fun q => X q
 let f4 : E3 -> ℝ := fun q => Z q
 let F : Fin 5 -> Set E3 := ![{q ∈ P | f0 q=0},{q ∈ P | f1 q=0},{q ∈ P | f2 q=0},{q ∈ P | f3 q=0},{q ∈ P | f4 q=0}]
 let E : Fin 4 -> Set E3 := fun i => F 4 ∩ F i.castSucc
 let U : Set (Set E3) := {E 0,E 1,E 2,E 3}
 have hhrep := quad_pyramid_hrep hli ha hb hab hv2_ cx cy cz hcoord hX1 hY1 hZ1 hX3 hY3 hZ3 hX4 hY4 hZ4 hX2 hY2 hZ2
 change (∀ q : E3,q ∈ P ↔ 0 <= f0 q /\ 0 <= f1 q /\ 0 <= f2 q /\ 0 <= f3 q /\ 0 <= f4 q) ∧
   (∀ k : Fin 5,F k ∈ faces P 2) /\ Function.Injective F at hhrep
 obtain ⟨hmemP_iff,hF_mem,hF_inj⟩ := hhrep
 have hfaces2_eq : ∀ G ∈ faces P 2,∃ k : Fin 5,G=F k :=
   quad_pyramid_faces hli ha hb hab hv2_ cx cy cz hcoord hX1 hY1 hZ1 hX3 hY3 hZ3 hX4 hY4 hZ4 hX2 hY2 hZ2
 have hedges := quad_pyramid_edges hli ha hb hab hv2_ cx cy cz hcoord hX1 hY1 hZ1 hX3 hY3 hZ3 hX4 hY4 hZ4 hX2 hY2 hZ2
 change U ⊆ faces P 1 ∧
   (∀ i j : Fin 5,F i ∩ F j ∈ U ↔ (i=4 /\ j ≠ 4) \/ (j=4 /\ i ≠ 4)) ∧
   (∀ z ∈ E 0,∃ t : ℝ,z=(1 - t)•v0_+t•v1_) ∧
   (∀ z ∈ E 1,∃ t : ℝ,z=(1 - t)•v1_+t•v2_) ∧
   (∀ z ∈ E 2,∃ t : ℝ,z=(1 - t)•v2_+t•v3_) ∧
   (∀ z ∈ E 3,∃ t : ℝ,z=(1 - t)•v3_+t•v0_) at hedges
 obtain ⟨hU_sub,hmemU_iff,hE0_param,hE1_param,hE2_param,hE3_param⟩ := hedges
 have hv_memP : ∀ z ∈ ({v0_,v1_,v2_,v3_,v4_} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(v1_ - v0_)+r2_•(v3_ - v0_)+r3•(v4_ - v0_)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![v1_ - v0_,v3_ - v0_,v4_ - v0_] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hli_01_04 : LinearIndependent ℝ ![v1_ - v0_,v4_ - v0_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have ⟨h1,_,h3⟩ := hli_coeff (g 0) 0 (g 1) (by simpa using hg)
   intro i;fin_cases i <;> assumption
 have hli_03_04 : LinearIndependent ℝ ![v3_ - v0_,v4_ - v0_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have ⟨_,h2,h3⟩ := hli_coeff 0 (g 0) (g 1) (by simpa using hg)
   intro i;fin_cases i <;> assumption
 have hli_01_03 : LinearIndependent ℝ ![v1_ - v0_,v3_ - v0_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have ⟨h1,h2,_⟩ := hli_coeff (g 0) (g 1) 0 (by simpa using hg)
   intro i;fin_cases i <;> assumption
 have hli_12_14 : LinearIndependent ℝ ![v2_ - v1_,v4_ - v1_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have hv21 : v2_ - v1_=(a - 1)•(v1_ - v0_)+b•(v3_ - v0_) := by
     rw [show v2_ - v1_=(v2_ - v0_) - (v1_ - v0_) by abel,hv2_];module
   have hv41 : v4_ - v1_=(-1 : ℝ)•(v1_ - v0_)+(v4_ - v0_) := by rw [neg_smul,one_smul];abel
   have hcomb : ((a - 1)*g 0 - g 1)•(v1_ - v0_)+(b*g 0)•(v3_ - v0_)+g 1•(v4_ - v0_)=0 := by
     rw [← hg,hv21,hv41];simp only [Matrix.cons_val_zero,Matrix.cons_val_one];module
   obtain ⟨_,h2,h3⟩ := hli_coeff _ _ _ hcomb
   have hg0 : g 0=0 := (mul_eq_zero.mp h2).resolve_left hb.ne'
   intro i;fin_cases i <;> assumption
 have hli_23_24 : LinearIndependent ℝ ![v3_ - v2_,v4_ - v2_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have hv32 : v3_ - v2_=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
     rw [show v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) by abel,hv2_];module
   have hv42 : v4_ - v2_=(-a)•(v1_ - v0_)+(-b)•(v3_ - v0_)+(v4_ - v0_) := by
     rw [show v4_ - v2_=(v4_ - v0_) - (v2_ - v0_) by abel,hv2_];module
   have hcomb : (-a*g 0 - a*g 1)•(v1_ - v0_)+((1 - b)*g 0 - b*g 1)•(v3_ - v0_)+g 1•(v4_ - v0_)=0 := by
     rw [← hg,hv32,hv42];simp only [Matrix.cons_val_zero,Matrix.cons_val_one];module
   obtain ⟨h1,_,h3⟩ := hli_coeff _ _ _ hcomb
   have hg0 : g 0=0 := by rw [h3] at h1;exact (mul_eq_zero.mp (by linarith : a*g 0=0)).resolve_left ha.ne'
   intro i;fin_cases i <;> assumption
 have hv10 : v1_ ≠ v0_ := fun h => by have := hli_01_03.ne_zero 0;simp [h] at this
 have hv30 : v3_ ≠ v0_ := fun h => by have := hli_01_03.ne_zero 1;simp [h] at this
 have hv40 : v4_ ≠ v0_ := fun h => by have := hli_01_04.ne_zero 1;simp [h] at this
 have hv21 : v2_ ≠ v1_ := fun h => by have := hli_12_14.ne_zero 0;simp [h] at this
 have hv41 : v4_ ≠ v1_ := fun h => by have := hli_12_14.ne_zero 1;simp [h] at this
 have hv32 : v3_ ≠ v2_ := fun h => by have := hli_23_24.ne_zero 0;simp [h] at this
 have hv42 : v4_ ≠ v2_ := fun h => by have := hli_23_24.ne_zero 1;simp [h] at this
 have hv43 : v4_ ≠ v3_ := fun h => by have ⟨_,h2,h3⟩ := hli_coeff 0 (-1) 1 (by simp [h]);linarith
 have hv03 : v0_ ≠ v3_ := hv30.symm
 let p0_ : E2 := 0
 let p1_ : E2 := WithLp.toLp 2 ![‖v1_ - v0_‖,0]
 let nB : E2 := WithLp.toLp 2 ![0,1]
 have hp1_norm : ‖p1_ - p0_‖=‖v1_ - v0_‖ := by
   rw [sub_zero];have hsq : ‖p1_‖^2=‖v1_ - v0_‖^2 := by rw [norm_sq_e2];simp [p1_]
   nlinarith [norm_nonneg p1_,norm_nonneg (v1_ - v0_)]
 have hnB_norm : ‖nB‖=1 := by
   have hsq : ‖nB‖^2=1 := by rw [norm_sq_e2];simp [nB]
   nlinarith [norm_nonneg nB]
 have hnB_orth : inner ℝ (‖p1_ - p0_‖⁻¹•(p1_ - p0_)) nB=0 := by rw [inner_smul_left,inner_e2];simp [p0_,p1_,nB]
 let φB : E3 -> E2 := frameMap v0_ v1_ v3_ p0_ p1_ nB
 obtain ⟨hφB_0,hφB_1,hφB_3n,hφB_isom,hφB_aff⟩ :=
   frameMap_props hv10 (noncollinear_of_li2 hli_01_03) hp1_norm hnB_norm hnB_orth
 change φB v0_=p0_ at hφB_0;change φB v1_=p1_ at hφB_1
 change ∀ r s t : ℝ,r+s+t=1 -> φB (r•v0_+s•v1_+t•v3_)=r•φB v0_+s•φB v1_+t•φB v3_ at hφB_aff
 let p3_ : E2 := φB v3_
 let p2_ : E2 := φB v2_
 have hp2_eq : p2_ - p0_=a•(p1_ - p0_)+b•(p3_ - p0_) := by
   have hv2_comb : v2_=(1 - a - b)•v0_+a•v1_+b•v3_ := by
     have : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
     rw [this,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
   have h := hφB_aff (1 - a - b) a b (by ring)
   rw [← hv2_comb,hφB_0,hφB_1] at h
   change p2_=(1 - a - b)•p0_+a•p1_+b•p3_ at h
   rw [h,sub_smul,sub_smul,one_smul,smul_sub,smul_sub];abel
 have hv2_spanB : v2_ ∈ affineSpan ℝ ({v0_,v1_,v3_} : Set E3) := by
   have h0 : v0_ ∈ affineSpan ℝ ({v0_,v1_,v3_} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hd1 : v1_ - v0_ ∈ (affineSpan ℝ ({v0_,v1_,v3_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have hd3 : v3_ - v0_ ∈ (affineSpan ℝ ({v0_,v1_,v3_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have : (a•(v1_ - v0_)+b•(v3_ - v0_)) +ᵥ v0_=v2_ := by rw [vadd_eq_add,← hv2_];abel
   rw [← this]
   exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ a hd1) (Submodule.smul_mem _ b hd3)) h0
 have hdet0 : det2 (p1_ - p0_) (p3_ - p0_) ≠ 0 := by
   have hp3_y : 0 < p3_ 1 := by
     have : inner ℝ (p3_ - p0_) nB=p3_ 1 := by rw [inner_e2];simp [p0_,nB]
     linarith [hφB_3n]
   have hpos : 0 < ‖v1_ - v0_‖ := norm_pos_iff.mpr (snz hv10)
   have : det2 (p1_ - p0_) (p3_ - p0_)=‖v1_ - v0_‖*p3_ 1 := by unfold det2;simp [p0_,p1_]
   rw [this];exact (mul_pos hpos hp3_y).ne'
 have hdet_01_03 : det2 (p1_ - p0_) (p3_ - p0_) ≠ 0 := hdet0
 have hdet_12_10 : det2 (p2_ - p1_) (p0_ - p1_)=b*det2 (p1_ - p0_) (p3_ - p0_) := by
   have h21 : p2_ - p1_=(a - 1)•(p1_ - p0_)+b•(p3_ - p0_) := by
     have : p2_ - p1_=(p2_ - p0_) - (p1_ - p0_) := by abel
     rw [this,hp2_eq,sub_smul,one_smul];abel
   have h01 : p0_ - p1_=(-1 : ℝ)•(p1_ - p0_) := by rw [neg_smul,one_smul];abel
   rw [h21,h01,det2_add_left,det2_smul_left,det2_smul_left,det2_smul_right,det2_smul_right,
     det2_self,det2_symm (p3_ - p0_) (p1_ - p0_)];ring
 have hdet_23_20 : det2 (p3_ - p2_) (p0_ - p2_)=a*det2 (p1_ - p0_) (p3_ - p0_) := by
   have h32 : p3_ - p2_=(-a)•(p1_ - p0_)+(1 - b)•(p3_ - p0_) := by
     have : p3_ - p2_=(p3_ - p0_) - (p2_ - p0_) := by abel
     rw [this,hp2_eq,sub_smul,one_smul,neg_smul];abel
   have h02 : p0_ - p2_=(-a)•(p1_ - p0_)+(-b)•(p3_ - p0_) := by
     have : p0_ - p2_=-(p2_ - p0_) := by abel
     rw [this,hp2_eq,neg_add,← neg_smul,← neg_smul]
   rw [h32,h02,det2_add_left,det2_add_right,det2_add_right,det2_smul_left,det2_smul_left,
     det2_smul_left,det2_smul_left,det2_smul_right,det2_smul_right,det2_smul_right,
     det2_smul_right,det2_self,det2_self,det2_symm (p3_ - p0_) (p1_ - p0_)];ring
 have hdet_30_31 : det2 (p0_ - p3_) (p1_ - p3_)=det2 (p1_ - p0_) (p3_ - p0_) := by
   unfold det2;simp;ring
 have hdist01 : dist p1_ p0_=dist v1_ v0_ := by simp only [dist_eq_norm,hp1_norm]
 have hdist03 : dist p3_ p0_=dist v3_ v0_ := by
   rw [← hφB_0];exact hφB_isom v3_ v0_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hdist13 : dist p1_ p3_=dist v1_ v3_ := by
   rw [← hφB_1];exact hφB_isom v1_ v3_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hdist12 : dist p2_ p1_=dist v2_ v1_ := by
   rw [← hφB_1];exact hφB_isom v2_ v1_ hv2_spanB (subset_affineSpan ℝ _ (by simp))
 have hdist23 : dist p3_ p2_=dist v3_ v2_ :=
   hφB_isom v3_ v2_ (subset_affineSpan ℝ _ (by simp)) hv2_spanB
 have hdist30 : dist p0_ p3_=dist v0_ v3_ := by rw [dist_comm p0_ p3_,dist_comm v0_ v3_];exact hdist03
 have hp10_ne : p1_ ≠ p0_ := fun h => hv10 (dist_eq_zero.mp (by rw [← hdist01,h,dist_self]))
 have hp21_ne : p2_ ≠ p1_ := fun h => hv21 (dist_eq_zero.mp (by rw [← hdist12,h,dist_self]))
 have hp32_ne : p3_ ≠ p2_ := fun h => hv32 (dist_eq_zero.mp (by rw [← hdist23,h,dist_self]))
 have hp03_ne : p0_ ≠ p3_ := fun h => hv03 (dist_eq_zero.mp (by rw [← hdist30,h,dist_self]))
 let n0 := outwardNormal p0_ p1_ p3_
 let n1 := outwardNormal p1_ p2_ p0_
 let n2 := outwardNormal p2_ p3_ p0_
 let n3 := outwardNormal p3_ p0_ p1_
 obtain ⟨hn0_norm,hn0_orth,hn0_neg⟩ := outwardNormal_props hp10_ne hdet0
 obtain ⟨hn1_norm,hn1_orth,hn1_neg⟩ := outwardNormal_props hp21_ne (by rw [hdet_12_10];exact mul_ne_zero hb.ne' hdet0)
 obtain ⟨hn2_norm,hn2_orth,hn2_neg⟩ := outwardNormal_props hp32_ne (by rw [hdet_23_20];exact mul_ne_zero ha.ne' hdet0)
 obtain ⟨hn3_norm,hn3_orth,hn3_neg⟩ := outwardNormal_props hp03_ne (by rw [hdet_30_31];exact hdet0)
 let φ0 : E3 -> E2 := frameMap v0_ v1_ v4_ p0_ p1_ n0
 let φ1 : E3 -> E2 := frameMap v1_ v2_ v4_ p1_ p2_ n1
 let φ2 : E3 -> E2 := frameMap v2_ v3_ v4_ p2_ p3_ n2
 let φ3 : E3 -> E2 := frameMap v3_ v0_ v4_ p3_ p0_ n3
 obtain ⟨hφ0_0,hφ0_1,hφ0_4n,hφ0_isom,hφ0_aff⟩ :=
   frameMap_props hv10 (noncollinear_of_li2 hli_01_04) (by simpa [dist_eq_norm] using hdist01) hn0_norm hn0_orth
 change φ0 v0_=p0_ at hφ0_0;change φ0 v1_=p1_ at hφ0_1
 change ∀ r s t : ℝ,r+s+t=1 -> φ0 (r•v0_+s•v1_+t•v4_)=r•φ0 v0_+s•φ0 v1_+t•φ0 v4_ at hφ0_aff
 obtain ⟨hφ1_1,hφ1_2,hφ1_4n,hφ1_isom,hφ1_aff⟩ :=
   frameMap_props hv21 (noncollinear_of_li2 hli_12_14) (by simpa [dist_eq_norm] using hdist12) hn1_norm hn1_orth
 change φ1 v1_=p1_ at hφ1_1;change φ1 v2_=p2_ at hφ1_2
 change ∀ r s t : ℝ,r+s+t=1 -> φ1 (r•v1_+s•v2_+t•v4_)=r•φ1 v1_+s•φ1 v2_+t•φ1 v4_ at hφ1_aff
 obtain ⟨hφ2_2,hφ2_3,hφ2_4n,hφ2_isom,hφ2_aff⟩ :=
   frameMap_props hv32 (noncollinear_of_li2 hli_23_24) (by simpa [dist_eq_norm] using hdist23) hn2_norm hn2_orth
 change φ2 v2_=p2_ at hφ2_2;change φ2 v3_=p3_ at hφ2_3
 change ∀ r s t : ℝ,r+s+t=1 -> φ2 (r•v2_+s•v3_+t•v4_)=r•φ2 v2_+s•φ2 v3_+t•φ2 v4_ at hφ2_aff
 have hli_30_34 : LinearIndependent ℝ ![v0_ - v3_,v4_ - v3_] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
   have h03 : v0_ - v3_=(-1 : ℝ)•(v3_ - v0_) := by rw [neg_smul,one_smul];abel
   have h43 : v4_ - v3_=(-1 : ℝ)•(v3_ - v0_)+(v4_ - v0_) := by rw [neg_smul,one_smul];abel
   have hcomb : (0 : ℝ)•(v1_ - v0_)+(-g 0 - g 1)•(v3_ - v0_)+g 1•(v4_ - v0_)=0 := by
     rw [← hg,h03,h43];simp only [Matrix.cons_val_zero,Matrix.cons_val_one];module
   obtain ⟨_,h2,h3⟩ := hli_coeff _ _ _ hcomb
   intro i;fin_cases i
   · show g 0=0;linarith
   · exact h3
 obtain ⟨hφ3_3,hφ3_0,hφ3_4n,hφ3_isom,hφ3_aff⟩ :=
   frameMap_props hv03 (noncollinear_of_li2 hli_30_34) (by simpa [dist_eq_norm] using hdist30) hn3_norm hn3_orth
 change φ3 v3_=p3_ at hφ3_3;change φ3 v0_=p0_ at hφ3_0
 change ∀ r s t : ℝ,r+s+t=1 -> φ3 (r•v3_+s•v0_+t•v4_)=r•φ3 v3_+s•φ3 v0_+t•φ3 v4_ at hφ3_aff
 let φ : Set E3 -> E3 -> E2 := fun G =>
   if G=F 4 then φB else if G=F 0 then φ0 else if G=F 1 then φ1 else if G=F 2 then φ2 else φ3
 have hφ_eq4 : φ (F 4)=φB := if_pos rfl
 have hφ_eq0 : φ (F 0)=φ0 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq1 : φ (F 1)=φ1 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq2 : φ (F 2)=φ2 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),
     if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq3 : φ (F 3)=φ3 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),
     if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide))]
 have hF0_sub : F 0 ⊆ affineSpan ℝ ({v0_,v1_,v4_} : Set E3) := fun q hq => by
   have hYq : Y q=0 := hq.2
   have h0 : v0_ ∈ affineSpan ℝ ({v0_,v1_,v4_} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hd1 : v1_ - v0_ ∈ (affineSpan ℝ ({v0_,v1_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have hd4 : v4_ - v0_ ∈ (affineSpan ℝ ({v0_,v1_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have : (X q•(v1_ - v0_)+Z q•(v4_ - v0_)) +ᵥ v0_=q := by
     rw [vadd_eq_add]
     conv_rhs => rw [hcoord q]
     rw [hYq,zero_smul];abel
   rw [← this];exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ _ hd1) (Submodule.smul_mem _ _ hd4)) h0
 have hF1_sub : F 1 ⊆ affineSpan ℝ ({v1_,v2_,v4_} : Set E3) := fun q hq => by
   have hf1q : b*(1 - X q - Z q)+(a - 1)*Y q=0 := hq.2
   have h1 : v1_ ∈ affineSpan ℝ ({v1_,v2_,v4_} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hd2 : v2_ - v1_ ∈ (affineSpan ℝ ({v1_,v2_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h1
   have hd4 : v4_ - v1_ ∈ (affineSpan ℝ ({v1_,v2_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h1
   have : ((Y q / b)•(v2_ - v1_)+Z q•(v4_ - v1_)) +ᵥ v1_=q := by
     rw [vadd_eq_add];conv_rhs => rw [hcoord q]
     have hv21' : v2_ - v1_=(a - 1)•(v1_ - v0_)+b•(v3_ - v0_) := by
       have : v2_ - v1_=(v2_ - v0_) - (v1_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul];abel
     have hv41' : v4_ - v1_=(v4_ - v0_) - (v1_ - v0_) := by abel
     have hXeq : (Y q / b)*(a - 1) - Z q+1=X q := by field_simp [hb.ne'];linarith
     have hYeq : (Y q / b)*b=Y q := by field_simp [hb.ne']
     generalize Y q / b=t at hXeq hYeq ⊢
     rw [hv21',hv41',← hXeq,← hYeq];module
   rw [← this];exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ _ hd2) (Submodule.smul_mem _ _ hd4)) h1
 have hF2_sub : F 2 ⊆ affineSpan ℝ ({v2_,v3_,v4_} : Set E3) := fun q hq => by
   have hf2q : a*(1 - Y q - Z q)+(b - 1)*X q=0 := hq.2
   have h2 : v2_ ∈ affineSpan ℝ ({v2_,v3_,v4_} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hd3 : v3_ - v2_ ∈ (affineSpan ℝ ({v2_,v3_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h2
   have hd4 : v4_ - v2_ ∈ (affineSpan ℝ ({v2_,v3_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h2
   have : ((1 - X q / a - Z q)•(v3_ - v2_)+Z q•(v4_ - v2_)) +ᵥ v2_=q := by
     rw [vadd_eq_add];conv_rhs => rw [hcoord q]
     have hv2' : v2_=v0_+a•(v1_ - v0_)+b•(v3_ - v0_) := by rw [eq_add_of_sub_eq hv2_];abel
     have hv32' : v3_ - v2_=(-a)•(v1_ - v0_)+(1 - b)•(v3_ - v0_) := by
       have : v3_ - v2_=(v3_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,sub_smul,one_smul,neg_smul];abel
     have hv42' : v4_ - v2_=(-a)•(v1_ - v0_)+(-b)•(v3_ - v0_)+(v4_ - v0_) := by
       have : v4_ - v2_=(v4_ - v0_) - (v2_ - v0_) := by abel
       rw [this,hv2_,neg_smul,neg_smul];abel
     have hXeq : (1 - X q / a - Z q)*(-a)+Z q*(-a)+a=X q := by field_simp [ha.ne'];ring
     have hYeq : (1 - X q / a - Z q)*(1 - b)+Z q*(-b)+b=Y q := by field_simp [ha.ne'];linarith
     generalize 1 - X q / a - Z q=t at hXeq hYeq ⊢
     rw [hv32',hv42']
     conv_lhs => rw [hv2']
     rw [← hXeq,← hYeq];module
   rw [← this];exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ _ hd3) (Submodule.smul_mem _ _ hd4)) h2
 have hF3_sub : F 3 ⊆ affineSpan ℝ ({v3_,v0_,v4_} : Set E3) := fun q hq => by
   have hXq : X q=0 := hq.2
   have h0 : v0_ ∈ affineSpan ℝ ({v3_,v0_,v4_} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hd3 : v3_ - v0_ ∈ (affineSpan ℝ ({v3_,v0_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have hd4 : v4_ - v0_ ∈ (affineSpan ℝ ({v3_,v0_,v4_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have : (Y q•(v3_ - v0_)+Z q•(v4_ - v0_)) +ᵥ v0_=q := by
     rw [vadd_eq_add]
     conv_rhs => rw [hcoord q]
     rw [hXq,zero_smul];abel
   rw [← this];exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ _ hd3) (Submodule.smul_mem _ _ hd4)) h0
 have hF4_sub : F 4 ⊆ affineSpan ℝ ({v0_,v1_,v3_} : Set E3) := fun q hq => by
   have hZz : Z q=0 := hq.2
   have h0 : v0_ ∈ affineSpan ℝ ({v0_,v1_,v3_} : Set E3) := subset_affineSpan ℝ _ (by simp)
   have hd1 : v1_ - v0_ ∈ (affineSpan ℝ ({v0_,v1_,v3_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have hd3 : v3_ - v0_ ∈ (affineSpan ℝ ({v0_,v1_,v3_} : Set E3)).direction := by
     rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) h0
   have : (X q•(v1_ - v0_)+Y q•(v3_ - v0_)) +ᵥ v0_=q := by
     rw [vadd_eq_add]
     conv_rhs => rw [hcoord q]
     rw [hZz,zero_smul];abel
   rw [← this];exact AffineSubspace.vadd_mem_of_mem_direction
     (Submodule.add_mem _ (Submodule.smul_mem _ _ hd1) (Submodule.smul_mem _ _ hd3)) h0
 refine ⟨U,φ,hU_sub,?_,?_,?_,?_⟩
 · -- 1. Dual graph is star K_{1,4} centered at F 4
   let eF : Fin 5 ≃ faces P 2 :=
     Equiv.ofBijective (fun k => ⟨F k,hF_mem k⟩)
       ⟨fun i j h => hF_inj (congrArg Subtype.val h),fun ⟨G,hG⟩ => by obtain ⟨k,rfl⟩ := hfaces2_eq G hG;exact ⟨k,rfl⟩⟩
   let iso : SimpleGraph.Iso
       (SimpleGraph.fromRel (fun i j : Fin 5 => (i=4 /\ j ≠ 4) \/ (j=4 /\ i ≠ 4)))
       (SimpleGraph.fromRel (fun G H : faces P 2 => (G : Set E3) ∩ H ∈ U)) := {
     toEquiv := eF
     map_rel_iff' := fun {i j} => by
       rw [SimpleGraph.fromRel_adj,SimpleGraph.fromRel_adj,eF.injective.ne_iff]
       change (i ≠ j /\ (F i ∩ F j ∈ U \/ F j ∩ F i ∈ U)) ↔ _
       rw [hmemU_iff i j,hmemU_iff j i] }
   exact iso.isTree_iff.mp (star_graph_isTree_fin 4)
 · -- 2. Isometry on each facet
   intro G hG x hx y hy;obtain ⟨k,rfl⟩ := hfaces2_eq G hG
   fin_cases k
   · change dist (φ (F 0) x) (φ (F 0) y)=dist x y;rw [hφ_eq0];exact hφ0_isom x y (hF0_sub hx) (hF0_sub hy)
   · change dist (φ (F 1) x) (φ (F 1) y)=dist x y;rw [hφ_eq1];exact hφ1_isom x y (hF1_sub hx) (hF1_sub hy)
   · change dist (φ (F 2) x) (φ (F 2) y)=dist x y;rw [hφ_eq2];exact hφ2_isom x y (hF2_sub hx) (hF2_sub hy)
   · change dist (φ (F 3) x) (φ (F 3) y)=dist x y;rw [hφ_eq3];exact hφ3_isom x y (hF3_sub hx) (hF3_sub hy)
   · change dist (φ (F 4) x) (φ (F 4) y)=dist x y;rw [hφ_eq4];exact hφB_isom x y (hF4_sub hx) (hF4_sub hy)
 · -- 3. Gluing along the 4 base edges
   intro G hG H hH hGH x hx
   obtain ⟨i,rfl⟩ := hfaces2_eq G hG;obtain ⟨j,rfl⟩ := hfaces2_eq H hH
   have hglue : ∀ k : Fin 4,∀ z ∈ E k,φ (F 4) z=φ (F k.castSucc) z := fun k z hz => by
     fin_cases k
     · change φ (F 4) z=φ (F 0) z;rw [hφ_eq4,hφ_eq0];obtain ⟨t,rfl⟩ := hE0_param z hz
       rw [show φB _=(1 - t)•φB v0_+t•φB v1_ from frameMap_aff_linear _ _ _,
         show φ0 _=(1 - t)•φ0 v0_+t•φ0 v1_ from frameMap_aff_linear _ _ _,hφB_0,hφB_1,hφ0_0,hφ0_1]
     · change φ (F 4) z=φ (F 1) z;rw [hφ_eq4,hφ_eq1];obtain ⟨t,rfl⟩ := hE1_param z hz
       rw [show φB _=(1 - t)•φB v1_+t•φB v2_ from frameMap_aff_linear _ _ _,
         show φ1 _=(1 - t)•φ1 v1_+t•φ1 v2_ from frameMap_aff_linear _ _ _,hφB_1,hφ1_1,hφ1_2]
     · change φ (F 4) z=φ (F 2) z;rw [hφ_eq4,hφ_eq2];obtain ⟨t,rfl⟩ := hE2_param z hz
       rw [show φB _=(1 - t)•φB v2_+t•φB v3_ from frameMap_aff_linear _ _ _,
         show φ2 _=(1 - t)•φ2 v2_+t•φ2 v3_ from frameMap_aff_linear _ _ _,hφ2_2,hφ2_3]
     · change φ (F 4) z=φ (F 3) z;rw [hφ_eq4,hφ_eq3];obtain ⟨t,rfl⟩ := hE3_param z hz
       rw [show φB _=(1 - t)•φB v3_+t•φB v0_ from frameMap_aff_linear _ _ _,
         show φ3 _=(1 - t)•φ3 v3_+t•φ3 v0_ from frameMap_aff_linear _ _ _,hφB_0,hφ3_3,hφ3_0]
   rcases (hmemU_iff i j).mp hGH with ⟨rfl,hj4⟩ | ⟨rfl,hi4⟩
   · fin_cases j
     · exact hglue 0 x hx
     · exact hglue 1 x hx
     · exact hglue 2 x hx
     · exact hglue 3 x hx
     · exact absurd rfl hj4
   · fin_cases i
     · exact (hglue 0 x ⟨hx.2,hx.1⟩).symm
     · exact (hglue 1 x ⟨hx.2,hx.1⟩).symm
     · exact (hglue 2 x ⟨hx.2,hx.1⟩).symm
     · exact (hglue 3 x ⟨hx.2,hx.1⟩).symm
     · exact absurd rfl hi4
 · -- 4. Pairwise disjointness of open unfolded facets (10 pairs)
   let d0 := φ0 v4_;let d1 := φ1 v4_;let d2 := φ2 v4_;let d3 := φ3 v4_
   have hints := quad_pyramid_int_coords ha hb hab hv2_ cx cy cz hcoord hX1 hY1 hZ1 hX3 hY3 hZ3 hX4 hY4 hZ4 hX2 hY2 hZ2 hmemP_iff φ0 φ1 φ2 φ3 p0_ p1_ p2_ p3_ hφ0_0 hφ0_1 hφ0_aff hφ1_1 hφ1_2 hφ1_aff hφ2_2 hφ2_3 hφ2_aff hφ3_3 hφ3_0 hφ3_aff
   change (∀ x ∈ intrinsicInterior ℝ (F 4),0 < f0 x /\ 0 < f1 x /\ 0 < f2 x /\ 0 < f3 x) ∧
     (∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p0_+t•p1_+r•d0) ∧
     (∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p1_+t•p2_+r•d1) ∧
     (∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p2_+t•p3_+r•d2) ∧
     (∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•p3_+t•p0_+r•d3) at hints
   obtain ⟨hint_F4,hint_F0,hint_F1,hint_F2,hint_F3⟩ := hints
   have hbd := quad_base_disjoint ha hb cx cy cz hcoord hp2_eq hp10_ne hp21_ne hp32_ne hp03_ne
     hφB_0 hφB_1 rfl hφB_aff hn0_orth hn0_neg hn1_orth hn1_neg hn2_orth hn2_neg hn3_orth hn3_neg
     hφ0_4n hφ1_4n hφ2_4n hφ3_4n hint_F4 hint_F0 hint_F1 hint_F2 hint_F3
   change Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ0 '' intrinsicInterior ℝ (F 0)) ∧
     Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ1 '' intrinsicInterior ℝ (F 1)) ∧
     Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ2 '' intrinsicInterior ℝ (F 2)) ∧
     Disjoint (φB '' intrinsicInterior ℝ (F 4)) (φ3 '' intrinsicInterior ℝ (F 3)) at hbd
   obtain ⟨hdisj_40,hdisj_41,hdisj_42,hdisj_43⟩ := hbd
   have hd0_0 : dist d0 p0_=dist v4_ v0_ := by rw [← hφ0_0];exact hφ0_isom v4_ v0_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd0_1 : dist d0 p1_=dist v4_ v1_ := by rw [← hφ0_1];exact hφ0_isom v4_ v1_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd1_1 : dist d1 p1_=dist v4_ v1_ := by rw [← hφ1_1];exact hφ1_isom v4_ v1_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd1_2 : dist d1 p2_=dist v4_ v2_ := by rw [← hφ1_2];exact hφ1_isom v4_ v2_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd2_2 : dist d2 p2_=dist v4_ v2_ := by rw [← hφ2_2];exact hφ2_isom v4_ v2_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd2_3 : dist d2 p3_=dist v4_ v3_ := by rw [← hφ2_3];exact hφ2_isom v4_ v3_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd3_3 : dist d3 p3_=dist v4_ v3_ := by rw [← hφ3_3];exact hφ3_isom v4_ v3_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd3_0 : dist d3 p0_=dist v4_ v0_ := by rw [← hφ3_0];exact hφ3_isom v4_ v0_ (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have hd0_p0 : d0 ≠ p0_ := fun h => hv40 (dist_eq_zero.mp (by rw [← hd0_0,h,dist_self]))
   have hd0_p1 : d0 ≠ p1_ := fun h => hv41 (dist_eq_zero.mp (by rw [← hd0_1,h,dist_self]))
   have hd1_p1 : d1 ≠ p1_ := fun h => hv41 (dist_eq_zero.mp (by rw [← hd1_1,h,dist_self]))
   have hd1_p2 : d1 ≠ p2_ := fun h => hv42 (dist_eq_zero.mp (by rw [← hd1_2,h,dist_self]))
   have hd2_p2 : d2 ≠ p2_ := fun h => hv42 (dist_eq_zero.mp (by rw [← hd2_2,h,dist_self]))
   have hd2_p3 : d2 ≠ p3_ := fun h => hv43 (dist_eq_zero.mp (by rw [← hd2_3,h,dist_self]))
   have hd3_p3 : d3 ≠ p3_ := fun h => hv43 (dist_eq_zero.mp (by rw [← hd3_3,h,dist_self]))
   have hd3_p0 : d3 ≠ p0_ := fun h => hv40 (dist_eq_zero.mp (by rw [← hd3_0,h,dist_self]))
   have hdist02 : dist p2_ p0_=dist v2_ v0_ := by rw [← hφB_0];exact hφB_isom v2_ v0_ hv2_spanB (subset_affineSpan ℝ _ (by simp))
   have hsign_n0 : det2 (p1_ - p0_) (p3_ - p0_)*det2 (p1_ - p0_) (d0 - p0_) < 0 :=
     det2_mul_sign_of_outwardNormal hp10_ne hdet0 hφ0_4n
   have hsign_n1 : det2 (p2_ - p1_) (p0_ - p1_)*det2 (p2_ - p1_) (d1 - p1_) < 0 :=
     det2_mul_sign_of_outwardNormal hp21_ne (by rw [hdet_12_10];exact mul_ne_zero hb.ne' hdet0) hφ1_4n
   have hsign_n2 : det2 (p3_ - p2_) (p0_ - p2_)*det2 (p3_ - p2_) (d2 - p2_) < 0 :=
     det2_mul_sign_of_outwardNormal hp32_ne (by rw [hdet_23_20];exact mul_ne_zero ha.ne' hdet0) hφ2_4n
   have hsign_n3 : det2 (p0_ - p3_) (p1_ - p3_)*det2 (p0_ - p3_) (d3 - p3_) < 0 :=
     det2_mul_sign_of_outwardNormal hp03_ne (by rw [hdet_30_31];exact hdet0) hφ3_4n
   obtain ⟨hdisj_01,hdisj_12,hdisj_23,hdisj_30,hdisj_02,hdisj_13⟩ :=
     quad_flap_disjoint hli ha hb hab hv2_ hp2_eq hdet0 hdet_12_10 hdet_23_20 hdet_30_31
       hv10 hv21 hv32 hv03 hv40 hv41 hv42 hv43 hp10_ne hp21_ne hp32_ne hp03_ne
       hd0_p0 hd0_p1 hd1_p1 hd1_p2 hd2_p2 hd2_p3 hd3_p3 hd3_p0
       hdist01 hdist12 hdist23 hdist30 hdist03 hdist13 hdist02
       hd0_0 hd0_1 hd1_1 hd1_2 hd2_2 hd2_3 hd3_3 hd3_0
       hsign_n0 hsign_n1 hsign_n2 hsign_n3 hint_F0 hint_F1 hint_F2 hint_F3
   intro G hG H hH hGH
   obtain ⟨i,rfl⟩ := hfaces2_eq G hG;obtain ⟨j,rfl⟩ := hfaces2_eq H hH
   have hij : i ≠ j := fun h => hGH (congrArg F h)
   have hfin5 : ∀ k : Fin 5,k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 := fun k => by fin_cases k <;> simp
   rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> rcases hfin5 j with rfl | rfl | rfl | rfl | rfl
   · exact absurd rfl hij
   · rw [hφ_eq0,hφ_eq1];exact hdisj_01
   · rw [hφ_eq0,hφ_eq2];exact hdisj_02
   · rw [hφ_eq0,hφ_eq3];exact hdisj_30.symm
   · rw [hφ_eq0,hφ_eq4];exact hdisj_40.symm
   · rw [hφ_eq1,hφ_eq0];exact hdisj_01.symm
   · exact absurd rfl hij
   · rw [hφ_eq1,hφ_eq2];exact hdisj_12
   · rw [hφ_eq1,hφ_eq3];exact hdisj_13
   · rw [hφ_eq1,hφ_eq4];exact hdisj_41.symm
   · rw [hφ_eq2,hφ_eq0];exact hdisj_02.symm
   · rw [hφ_eq2,hφ_eq1];exact hdisj_12.symm
   · exact absurd rfl hij
   · rw [hφ_eq2,hφ_eq3];exact hdisj_23
   · rw [hφ_eq2,hφ_eq4];exact hdisj_42.symm
   · rw [hφ_eq3,hφ_eq0];exact hdisj_30
   · rw [hφ_eq3,hφ_eq1];exact hdisj_13.symm
   · rw [hφ_eq3,hφ_eq2];exact hdisj_23.symm
   · exact absurd rfl hij
   · rw [hφ_eq3,hφ_eq4];exact hdisj_43.symm
   · rw [hφ_eq4,hφ_eq0];exact hdisj_40
   · rw [hφ_eq4,hφ_eq1];exact hdisj_41
   · rw [hφ_eq4,hφ_eq2];exact hdisj_42
   · rw [hφ_eq4,hφ_eq3];exact hdisj_43
   · exact absurd rfl hij
/- ## Part 5: Triangular Bipyramid Unfolding -/
private lemma voronoi_bisector_disjoint {a1_ d1_ e1_ b2_ c2_ e4_ : E2}
   (ha : ‖a1_ - e1_‖^2 < ‖a1_ - e4_‖^2)
   (hd : ‖d1_ - e1_‖^2 < ‖d1_ - e4_‖^2)
   (hb : ‖b2_ - e4_‖^2 < ‖b2_ - e1_‖^2)
   (hc : ‖c2_ - e4_‖^2 < ‖c2_ - e1_‖^2) :
   ∀ (x y : E2),
     (∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ x=s•a1_+t•d1_+r•e1_) →
     (∃ s' t' r' : ℝ,0 < s' /\ 0 < t' /\ 0 < r' /\ s'+t'+r'=1 /\ y=s'•b2_+t'•c2_+r'•e4_) →
     x ≠ y := by
 let g : E2 -> ℝ := fun z => ‖z - e4_‖^2 - ‖z - e1_‖^2
 have hg_lin : ∀ z : E2,g z=2*inner ℝ z (e1_ - e4_)+(‖e4_‖^2 - ‖e1_‖^2) := fun z => by
   dsimp only [g]
   rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_right]
   ring
 have hg_aff : ∀ (p q u : E2) (s t r : ℝ),s+t+r=1 →
     g (s•p+t•q+r•u)=s*g p+t*g q+r*g u := fun p q u s t r hstr => by
   rw [hg_lin,hg_lin,hg_lin,hg_lin,inner_add_left,inner_add_left,
     inner_smul_left,inner_smul_left,inner_smul_left]
   simp only [conj_trivial]
   calc 2*(s*inner ℝ p (e1_ - e4_)+t*inner ℝ q (e1_ - e4_)+r*inner ℝ u (e1_ - e4_))+(‖e4_‖^2 - ‖e1_‖^2)
      =2*(s*inner ℝ p (e1_ - e4_)+t*inner ℝ q (e1_ - e4_)+r*inner ℝ u (e1_ - e4_)) +
         (s+t+r)*(‖e4_‖^2 - ‖e1_‖^2) := by rw [hstr,one_mul]
     _=_ := by ring
 rintro x y ⟨s,t,r,hs,ht,hr,hstr,rfl⟩ ⟨s',t',r',hs',ht',hr',hstr',rfl⟩ heq
 have hx : 0 < g (s•a1_+t•d1_+r•e1_) := by
   rw [hg_aff _ _ _ _ _ _ hstr]
   have hga : 0 < g a1_ := by dsimp only [g];linarith
   have hgd : 0 < g d1_ := by dsimp only [g];linarith
   have hge : 0 <= g e1_ := by dsimp only [g];rw [sub_self,norm_zero,zero_pow two_ne_zero];nlinarith only [sq_nonneg ‖e1_ - e4_‖]
   nlinarith only [hs,ht,hr,hga,hgd,hge]
 have hy : g (s'•b2_+t'•c2_+r'•e4_) < 0 := by
   rw [hg_aff _ _ _ _ _ _ hstr']
   have hgb : g b2_ < 0 := by dsimp only [g];linarith
   have hgc : g c2_ < 0 := by dsimp only [g];linarith
   have hge : g e4_ <= 0 := by dsimp only [g];rw [sub_self,norm_zero,zero_pow two_ne_zero];nlinarith only [sq_nonneg ‖e4_ - e1_‖]
   nlinarith only [hs',ht',hr',hgb,hgc,hge]
 rw [heq] at hx;linarith
private lemma bipyramid_eq_cone_sum_lt_two_pi {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c)))) :
   let uA := ‖a - c‖⁻¹•(a - c)
   let uD := ‖d - c‖⁻¹•(d - c)
   let uB := ‖b - c‖⁻¹•(b - c)
   let uE := ‖e - c‖⁻¹•(e - c)
   Real.arccos (inner ℝ uA uD)+Real.arccos (inner ℝ uD uB) +
     Real.arccos (inner ℝ uB uE)+Real.arccos (inner ℝ uE uA) < 2*Real.pi := by
 intro uA uD uB uE
 set m : ℝ := l1_+l2_
 have hm_pos : 0 < m := by linarith
 set q0_ : E3 := c+m⁻¹•(a - c)
 set q2_ : E3 := c+m⁻¹•(b - c)
 set α' : ℝ := (1+s)*l1_ / m
 set β' : ℝ := (1+s)*l2_ / m
 have hα' : 0 < α' := div_pos (mul_pos (by linarith) hl1) hm_pos
 have hβ' : 0 < β' := div_pos (mul_pos (by linarith) hl2) hm_pos
 have hαβ' : 1 < α'+β' := by
   dsimp only [α',β'];rw [← add_div,← mul_add,mul_div_cancel_right₀ _ hm_pos.ne'];linarith
 have hq2_eq_ : q2_ - q0_=α'•(d - q0_)+β'•(e - q0_) := by
   set p : E3 := c+l1_•(d - c)+l2_•(e - c)
   have hbp : b - c=(1+s)•(p - c) - s•(a - c) := by
     have h1 : b - p=(-s)•(a - p) := hb
     have h2 : b - c=(b - p)+(p - c) := by abel
     rw [h2,h1,show a - p=(a - c) - (p - c) by abel,smul_sub,neg_smul,neg_smul,add_smul,one_smul]
     abel
   have hp_sub : p - c=l1_•(d - c)+l2_•(e - c) := by dsimp only [p];abel
   have hq20 : q2_ - q0_=m⁻¹•((b - c) - (a - c)) := by dsimp only [q2_,q0_];module
   have hba : (b - c) - (a - c)=(1+s)•(p - c) - (1+s)•(a - c) := by rw [hbp];module
   have h1 : m⁻¹*((1+s)*l1_)=α' := by dsimp only [α'];ring
   have h2 : m⁻¹*((1+s)*l2_)=β' := by dsimp only [β'];ring
   have h3 : α'+β'=1+s := by dsimp only [α',β'];rw [← add_div,← mul_add,mul_div_cancel_right₀ _ hm_pos.ne']
   have hdq : d - q0_=(d - c) - m⁻¹•(a - c) := by dsimp only [q0_];abel
   have heq : e - q0_=(e - c) - m⁻¹•(a - c) := by dsimp only [q0_];abel
   rw [hq20,hba,hp_sub,hdq,heq,← h1,← h2]
   have h3' : m⁻¹*(1+s)=(m⁻¹*((1+s)*l1_)+m⁻¹*((1+s)*l2_))*m⁻¹ := by
     rw [h1,h2,h3];ring
   calc m⁻¹•((1+s)•(l1_•(d - c)+l2_•(e - c)) - (1+s)•(a - c))
      =(m⁻¹*((1+s)*l1_))•(d - c)+(m⁻¹*((1+s)*l2_))•(e - c) -
         (m⁻¹*(1+s))•(a - c) := by module
     _=(m⁻¹*((1+s)*l1_))•(d - c)+(m⁻¹*((1+s)*l2_))•(e - c) -
         ((m⁻¹*((1+s)*l1_)+m⁻¹*((1+s)*l2_))*m⁻¹)•(a - c) := by rw [h3']
     _=_ := by module
 have hli_q : LinearIndependent ℝ ![q0_ - c,d - q0_,e - q0_] := by
   have hli_coeff : ∀ r1_ r2_ r3 : ℝ,
       r1_•(d - c)+r2_•(e - c)+r3•(a - (c+l1_•(d - c)+l2_•(e - c)))=0 →
       r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
     have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))] k)=0 := by
       rw [Fin.sum_univ_three];simpa [add_assoc] using h
     exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
       by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
       by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   set p : E3 := c+l1_•(d - c)+l2_•(e - c)
   have hac : a - c=(a - p)+l1_•(d - c)+l2_•(e - c) := by dsimp only [p];abel
   have hq0c : q0_ - c=m⁻¹•(a - c) := by dsimp only [q0_];abel
   have hdq : d - q0_=(d - c) - m⁻¹•(a - c) := by dsimp only [q0_];abel
   have heq : e - q0_=(e - c) - m⁻¹•(a - c) := by dsimp only [q0_];abel
   have hcomb : (g 1+(g 0 - g 1 - g 2)*m⁻¹*l1_)•(d - c) +
       (g 2+(g 0 - g 1 - g 2)*m⁻¹*l2_)•(e - c) +
       ((g 0 - g 1 - g 2)*m⁻¹)•(a - p)=0 := by
     rw [← hg,hq0c,hdq,heq,hac];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   have hdiff : g 0 - g 1 - g 2=0 := (mul_eq_zero.mp c3).resolve_right (inv_ne_zero hm_pos.ne')
   have hg1 : g 1=0 := by rw [hdiff] at c1;simpa using c1
   have hg2 : g 2=0 := by rw [hdiff] at c2;simpa using c2
   intro i;fin_cases i
   · show g 0=0;linarith
   · exact hg1
   · exact hg2
 have hres := quad_cone_angle_sum_lt_two_pi hα' hβ' hαβ' hq2_eq_ hli_q
 have hu0 : ‖q0_ - c‖⁻¹•(q0_ - c)=uA := by
   have hq : q0_ - c=m⁻¹•(a - c) := by dsimp only [q0_];abel
   rw [hq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),mul_inv,inv_inv,smul_smul]
   have : m*‖a - c‖⁻¹*m⁻¹=‖a - c‖⁻¹ := by field_simp [hm_pos.ne']
   rw [this]
 have hu2 : ‖q2_ - c‖⁻¹•(q2_ - c)=uB := by
   have hq : q2_ - c=m⁻¹•(b - c) := by dsimp only [q2_];abel
   rw [hq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),mul_inv,inv_inv,smul_smul]
   have : m*‖b - c‖⁻¹*m⁻¹=‖b - c‖⁻¹ := by field_simp [hm_pos.ne']
   rw [this]
 rwa [hu0,hu2] at hres
private lemma bipyramid_coords_exist {a b c d e : E3} {l1_ l2_ s : ℝ}
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c)))) :
   let p : E3 := c+l1_•(d - c)+l2_•(e - c)
   ∃ (cx cy cz : E3 →L[ℝ] ℝ),
     (∀ q : E3,q=c+cx (q - c)•(d - c)+cy (q - c)•(e - c)+cz (q - c)•(a - p)) ∧
     cx (d - c)=1 /\ cy (d - c)=0 /\ cz (d - c)=0 ∧
     cx (e - c)=0 /\ cy (e - c)=1 /\ cz (e - c)=0 ∧
     cx (a - c)=l1_ /\ cy (a - c)=l2_ /\ cz (a - c)=1 ∧
     cx (b - c)=l1_ /\ cy (b - c)=l2_ /\ cz (b - c)=-s := by
 intro p
 let B : Module.Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hli (by simp [E3])
 let cx : E3 →L[ℝ] ℝ := (B.coord 0).toContinuousLinearMap
 let cy : E3 →L[ℝ] ℝ := (B.coord 1).toContinuousLinearMap
 let cz : E3 →L[ℝ] ℝ := (B.coord 2).toContinuousLinearMap
 have hB0 : B 0=d - c := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
 have hB1 : B 1=e - c := by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]
 have hB2 : B 2=a - p := by simp [B,p,coe_basisOfLinearIndependentOfCardEqFinrank]
 have hXd : cx (d - c)=1 := by change B.repr (d - c) 0=1;rw [← hB0,B.repr_self];simp
 have hYd : cy (d - c)=0 := by change B.repr (d - c) 1=0;rw [← hB0,B.repr_self];simp
 have hZd : cz (d - c)=0 := by change B.repr (d - c) 2=0;rw [← hB0,B.repr_self];simp
 have hXe : cx (e - c)=0 := by change B.repr (e - c) 0=0;rw [← hB1,B.repr_self];simp
 have hYe : cy (e - c)=1 := by change B.repr (e - c) 1=1;rw [← hB1,B.repr_self];simp
 have hZe : cz (e - c)=0 := by change B.repr (e - c) 2=0;rw [← hB1,B.repr_self];simp
 have hXp : cx (a - p)=0 := by change B.repr (a - p) 0=0;rw [← hB2,B.repr_self];simp
 have hYp : cy (a - p)=0 := by change B.repr (a - p) 1=0;rw [← hB2,B.repr_self];simp
 have hZp : cz (a - p)=1 := by change B.repr (a - p) 2=1;rw [← hB2,B.repr_self];simp
 have hac_eq : a - c=l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
 have hbc_eq : b - c=l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by
   have : b - c=(p - c)+(b - p) := by abel
   rw [this,hb];dsimp only [p];abel
 refine ⟨cx,cy,cz,fun q => ?_,hXd,hYd,hZd,hXe,hYe,hZe,?_,?_,?_,?_,?_,?_⟩
 · have htot := B.sum_repr (q - c);rw [Fin.sum_univ_three,hB0,hB1,hB2] at htot
   change q=c+B.repr (q - c) 0•(d - c)+B.repr (q - c) 1•(e - c)+B.repr (q - c) 2•(a - p)
   calc q=c+(q - c) := by abel
     _=c+(B.repr (q - c) 0•(d - c)+B.repr (q - c) 1•(e - c)+B.repr (q - c) 2•(a - p)) := by rw [htot]
     _=_ := by abel
 · rw [hac_eq,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hXd,hXe,hXp];ring
 · rw [hac_eq,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hYd,hYe,hYp];ring
 · rw [hac_eq,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hZd,hZe,hZp];ring
 · rw [hbc_eq,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hXd,hXe,hXp];ring
 · rw [hbc_eq,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hYd,hYe,hYp];ring
 · rw [hbc_eq,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hZd,hZe,hZp];ring
private lemma bipyramid_hrep {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=c+cx (q - c)•(d - c)+cy (q - c)•(e - c)+cz (q - c)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (hXd : cx (d - c)=1) (hYd : cy (d - c)=0) (hZd : cz (d - c)=0)
   (hXe : cx (e - c)=0) (hYe : cy (e - c)=1) (hZe : cz (e - c)=0)
   (hXa : cx (a - c)=l1_) (hYa : cy (a - c)=l2_) (hZa : cz (a - c)=1)
   (hXb : cx (b - c)=l1_) (hYb : cy (b - c)=l2_) (hZb : cz (b - c)=-s) :
   let P : Set E3 := convexHull ℝ ({a,b,c,d,e} : Set E3)
   let p : E3 := c+l1_•(d - c)+l2_•(e - c)
   let X : E3 -> ℝ := fun q => cx (q - c)
   let Y : E3 -> ℝ := fun q => cy (q - c)
   let Z : E3 -> ℝ := fun q => cz (q - c)
   let g0 : E3 -> ℝ := fun q => Y q - l2_*Z q
   let g1 : E3 -> ℝ := fun q => 1 - X q - Y q - l0_*Z q
   let g2 : E3 -> ℝ := fun q => X q - l1_*Z q
   let g3 : E3 -> ℝ := fun q => s*Y q+l2_*Z q
   let g4 : E3 -> ℝ := fun q => s*(1 - X q - Y q)+l0_*Z q
   let g5 : E3 -> ℝ := fun q => s*X q+l1_*Z q
   let F : Fin 6 -> Set E3 := ![{q ∈ P | g0 q=0},{q ∈ P | g1 q=0},{q ∈ P | g2 q=0},
     {q ∈ P | g3 q=0},{q ∈ P | g4 q=0},{q ∈ P | g5 q=0}]
   (∀ q : E3,q ∈ P ↔ 0 <= g0 q /\ 0 <= g1 q /\ 0 <= g2 q /\ 0 <= g3 q /\ 0 <= g4 q /\ 0 <= g5 q) ∧
   LinearIndependent ℝ ![c - a,d - a,e - a] ∧
   LinearIndependent ℝ ![c - b,d - b,e - b] ∧
   LinearIndependent ℝ ![d - c,a - c] ∧
   LinearIndependent ℝ ![d - c,b - c] ∧
   (∀ k : Fin 6,F k ∈ faces P 2) ∧
   (∀ q ∈ F 0,q=(1 - X q - l0_*Z q - l2_*Z q)•c+(X q - l1_*Z q)•d+Z q•a) ∧
   (∀ q ∈ F 1,q=(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 2,q=(1 - X q - Y q - l0_*Z q)•c+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 3,q=(g4 q / s)•c+(g5 q / s)•d+((-Z q) / s)•b) ∧
   (∀ q ∈ F 4,q=(g5 q / s)•d+(g3 q / s)•e+((-Z q) / s)•b) ∧
   (∀ q ∈ F 5,q=(g4 q / s)•c+(g3 q / s)•e+((-Z q) / s)•b) := by
 classical
 intro P p X Y Z g0 g1 g2 g3 g4 g5 F
 change ∀ q : E3,q=c+X q•(d - c)+Y q•(e - c)+Z q•(a - p) at hcoord
 change X d=1 at hXd;change Y d=0 at hYd;change Z d=0 at hZd
 change X e=0 at hXe;change Y e=1 at hYe;change Z e=0 at hZe
 change X a=l1_ at hXa;change Y a=l2_ at hYa;change Z a=1 at hZa
 change X b=l1_ at hXb;change Y b=l2_ at hYb;change Z b=-s at hZb
 have hXc : X c=0 := by simp [X]
 have hYc : Y c=0 := by simp [Y]
 have hZc : Z c=0 := by simp [Z]
 have hac_eq : a - c=l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
 have hbc_eq : b - c=l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by
   have : b - c=(p - c)+(b - p) := by abel
   rw [this,hb];dsimp only [p];abel
 let L0 : E3 →L[ℝ] ℝ := cy+(-l2_)•cz
 let L1 : E3 →L[ℝ] ℝ := (-1 : ℝ)•cx+(-1 : ℝ)•cy+(-l0_)•cz
 let L2 : E3 →L[ℝ] ℝ := cx+(-l1_)•cz
 let L3 : E3 →L[ℝ] ℝ := s•cy+l2_•cz
 let L4 : E3 →L[ℝ] ℝ := (-s)•cx+(-s)•cy+l0_•cz
 let L5 : E3 →L[ℝ] ℝ := s•cx+l1_•cz
 have hg0_eq : ∀ q,g0 q=L0 q+(-L0 c) := fun q => by simp [g0,L0,Y,Z,map_sub];ring
 have hg1_eq : ∀ q,g1 q=L1 q+(1 - L1 c) := fun q => by simp [g1,L1,X,Y,Z,map_sub];ring
 have hg2_eq : ∀ q,g2 q=L2 q+(-L2 c) := fun q => by simp [g2,L2,X,Z,map_sub];ring
 have hg3_eq : ∀ q,g3 q=L3 q+(-L3 c) := fun q => by simp [g3,L3,Y,Z,map_sub];ring
 have hg4_eq : ∀ q,g4 q=L4 q+(s - L4 c) := fun q => by simp [g4,L4,X,Y,Z,map_sub];ring
 have hg5_eq : ∀ q,g5 q=L5 q+(-L5 c) := fun q => by simp [g5,L5,X,Z,map_sub];ring
 have hmemP_iff : ∀ q : E3,q ∈ P ↔ 0 <= g0 q /\ 0 <= g1 q /\ 0 <= g2 q /\ 0 <= g3 q /\ 0 <= g4 q /\ 0 <= g5 q := by
   intro q
   constructor
   · intro hq
     have hlin_conv : ∀ (L : E3 →L[ℝ] ℝ) (k : ℝ),Convex ℝ {z : E3 | 0 <= L z+k} := fun L k x hx y hy r1_ r2_ hr1_ hr2_ hr12 => by
       change 0 <= L (r1_•x+r2_•y)+k
       rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
       have : r1_*L x+r2_*L y+k=r1_*(L x+k)+r2_*(L y+k) := by
         calc r1_*L x+r2_*L y+k=r1_*L x+r2_*L y+(r1_+r2_)*k := by rw [hr12,one_mul]
           _=_ := by ring
       rw [this];nlinarith [show 0 <= L x+k from hx,show 0 <= L y+k from hy]
     have hsub : P ⊆ {z : E3 | 0 <= g0 z /\ 0 <= g1 z /\ 0 <= g2 z /\ 0 <= g3 z /\ 0 <= g4 z /\ 0 <= g5 z} := by
       refine convexHull_min ?_ ?_
       · rintro _ (rfl | rfl | rfl | rfl | rfl)
         · exact ⟨by dsimp only [g0];rw [hYa,hZa];linarith,
             by dsimp only [g1];rw [hXa,hYa,hZa];linarith,
             by dsimp only [g2];rw [hXa,hZa];linarith,
             by dsimp only [g3];rw [hYa,hZa];nlinarith only [hl2,hs],
             by dsimp only [g4];rw [hXa,hYa,hZa];nlinarith only [hl0,hl1,hl2,hl,hs],
             by dsimp only [g5];rw [hXa,hZa];nlinarith only [hl1,hs]⟩
         · exact ⟨by dsimp only [g0];rw [hYb,hZb];nlinarith only [hl2,hs],
             by dsimp only [g1];rw [hXb,hYb,hZb];nlinarith only [hl0,hl1,hl2,hl,hs],
             by dsimp only [g2];rw [hXb,hZb];nlinarith only [hl1,hs],
             by dsimp only [g3];rw [hYb,hZb];linarith,
             by dsimp only [g4];rw [hXb,hYb,hZb];nlinarith only [hl0,hl1,hl2,hl,hs],
             by dsimp only [g5];rw [hXb,hZb];linarith⟩
         · exact ⟨by dsimp only [g0];rw [hYc,hZc];linarith,
             by dsimp only [g1];rw [hXc,hYc,hZc];linarith,
             by dsimp only [g2];rw [hXc,hZc];linarith,
             by dsimp only [g3];rw [hYc,hZc];linarith,
             by dsimp only [g4];rw [hXc,hYc,hZc];linarith,
             by dsimp only [g5];rw [hXc,hZc];linarith⟩
         · exact ⟨by dsimp only [g0];rw [hYd,hZd];linarith,
             by dsimp only [g1];rw [hXd,hYd,hZd];linarith,
             by dsimp only [g2];rw [hXd,hZd];linarith,
             by dsimp only [g3];rw [hYd,hZd];linarith,
             by dsimp only [g4];rw [hXd,hYd,hZd];linarith,
             by dsimp only [g5];rw [hXd,hZd];linarith⟩
         · exact ⟨by dsimp only [g0];rw [hYe,hZe];linarith,
             by dsimp only [g1];rw [hXe,hYe,hZe];linarith,
             by dsimp only [g2];rw [hXe,hZe];linarith,
             by dsimp only [g3];rw [hYe,hZe];linarith,
             by dsimp only [g4];rw [hXe,hYe,hZe];linarith,
             by dsimp only [g5];rw [hXe,hZe];linarith⟩
       · intro x hx y hy r1_ r2_ hr1_ hr2_ hr12
         refine ⟨?_,?_,?_,?_,?_,?_⟩
         · rw [hg0_eq];exact hlin_conv L0 (-L0 c) (show 0 <= L0 x+(-L0 c) by rw [← hg0_eq];exact hx.1) (show 0 <= L0 y+(-L0 c) by rw [← hg0_eq];exact hy.1) hr1_ hr2_ hr12
         · rw [hg1_eq];exact hlin_conv L1 (1 - L1 c) (show 0 <= L1 x+(1 - L1 c) by rw [← hg1_eq];exact hx.2.1) (show 0 <= L1 y+(1 - L1 c) by rw [← hg1_eq];exact hy.2.1) hr1_ hr2_ hr12
         · rw [hg2_eq];exact hlin_conv L2 (-L2 c) (show 0 <= L2 x+(-L2 c) by rw [← hg2_eq];exact hx.2.2.1) (show 0 <= L2 y+(-L2 c) by rw [← hg2_eq];exact hy.2.2.1) hr1_ hr2_ hr12
         · rw [hg3_eq];exact hlin_conv L3 (-L3 c) (show 0 <= L3 x+(-L3 c) by rw [← hg3_eq];exact hx.2.2.2.1) (show 0 <= L3 y+(-L3 c) by rw [← hg3_eq];exact hy.2.2.2.1) hr1_ hr2_ hr12
         · rw [hg4_eq];exact hlin_conv L4 (s - L4 c) (show 0 <= L4 x+(s - L4 c) by rw [← hg4_eq];exact hx.2.2.2.2.1) (show 0 <= L4 y+(s - L4 c) by rw [← hg4_eq];exact hy.2.2.2.2.1) hr1_ hr2_ hr12
         · rw [hg5_eq];exact hlin_conv L5 (-L5 c) (show 0 <= L5 x+(-L5 c) by rw [← hg5_eq];exact hx.2.2.2.2.2) (show 0 <= L5 y+(-L5 c) by rw [← hg5_eq];exact hy.2.2.2.2.2) hr1_ hr2_ hr12
     exact hsub hq
   · rintro ⟨h0,h1,h2,h3,h4,h5⟩
     by_cases hz : 0 <= Z q
     · -- q in conv{c,d,e,a}
       let w : Fin 4 -> ℝ := ![g1 q,g2 q,g0 q,Z q]
       let u : Fin 4 -> E3 := ![c,d,e,a]
       have hsum1 : 1 - X q - Y q - l0_*Z q+(X q - l1_*Z q)+(Y q - l2_*Z q)+Z q=1 := by
         linear_combination -Z q*hl
       have hsum : ∑ i : Fin 4,w i=1 := by
         rw [Fin.sum_univ_four];simp only [w,g0,g1,g2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];exact hsum1
       have hrepr : ∑ i : Fin 4,w i•u i=q := by
         rw [Fin.sum_univ_four];simp only [w,u,g0,g1,g2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
         have ha' : a=c+l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
         conv_rhs => rw [hcoord q]
         conv_lhs => rw [ha']
         calc (1 - X q - Y q - l0_*Z q)•c+(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e +
               Z q•(c+l1_•(d - c)+l2_•(e - c)+(a - p))
            =(1 - X q - Y q - l0_*Z q+(X q - l1_*Z q)+(Y q - l2_*Z q)+Z q)•c +
               ((X q - l1_*Z q)+Z q*l1_)•(d - c)+((Y q - l2_*Z q)+Z q*l2_)•(e - c)+Z q•(a - p) := by module
           _=_ := by
               rw [hsum1,one_smul,show (X q - l1_*Z q)+Z q*l1_=X q by ring,
                 show (Y q - l2_*Z q)+Z q*l2_=Y q by ring]
       have hcm := (convex_convexHull ℝ ({a,b,c,d,e} : Set E3)).sum_mem (t := Finset.univ)
         (w := w) (z := u) (fun i _ => by fin_cases i <;> simpa [w] using ‹_›) hsum
         (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [u]))
       rw [hrepr] at hcm;simpa using hcm
     · -- q in conv{c,d,e,b}
       push Not at hz
       let w : Fin 4 -> ℝ := ![g4 q / s,g5 q / s,g3 q / s,(-Z q) / s]
       let u : Fin 4 -> E3 := ![c,d,e,b]
       have hsum' : (s*(1 - X q - Y q)+l0_*Z q) / s+(s*X q+l1_*Z q) / s +
           (s*Y q+l2_*Z q) / s+(-Z q) / s=1 := by
         field_simp [hs.ne'];linear_combination Z q*hl
       have hsum : ∑ i : Fin 4,w i=1 := by
         rw [Fin.sum_univ_four];simp only [w,g3,g4,g5,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];exact hsum'
       have hrepr : ∑ i : Fin 4,w i•u i=q := by
         rw [Fin.sum_univ_four];simp only [w,u,g3,g4,g5,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
         have hb' : b=c+l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by rw [eq_add_of_sub_eq hb];dsimp only [p];abel
         conv_rhs => rw [hcoord q]
         conv_lhs => rw [hb']
         have hX' : (s*X q+l1_*Z q) / s+(-Z q) / s*l1_=X q := by field_simp [hs.ne'];ring
         have hY' : (s*Y q+l2_*Z q) / s+(-Z q) / s*l2_=Y q := by field_simp [hs.ne'];ring
         have hZ' : (-Z q) / s*(-s)=Z q := by field_simp [hs.ne']
         calc ((s*(1 - X q - Y q)+l0_*Z q) / s)•c+((s*X q+l1_*Z q) / s)•d +
               ((s*Y q+l2_*Z q) / s)•e+((-Z q) / s)•(c+l1_•(d - c)+l2_•(e - c)+(-s)•(a - p))
            =((s*(1 - X q - Y q)+l0_*Z q) / s+(s*X q+l1_*Z q) / s +
                 (s*Y q+l2_*Z q) / s+(-Z q) / s)•c +
               ((s*X q+l1_*Z q) / s+(-Z q) / s*l1_)•(d - c) +
               ((s*Y q+l2_*Z q) / s+(-Z q) / s*l2_)•(e - c) +
               ((-Z q) / s*(-s))•(a - p) := by
               module
           _=_ := by rw [hsum',hX',hY',hZ',one_smul]
       have hcm := (convex_convexHull ℝ ({a,b,c,d,e} : Set E3)).sum_mem (t := Finset.univ)
         (w := w) (z := u)
         (fun i _ => by fin_cases i;exact div_nonneg h4 hs.le;exact div_nonneg h5 hs.le;exact div_nonneg h3 hs.le;exact div_nonneg (by linarith) hs.le)
         hsum (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [u]))
       rw [hrepr] at hcm;simpa using hcm
 have hv_memP : ∀ z ∈ ({a,b,c,d,e} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(d - c)+r2_•(e - c)+r3•(a - p)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![d - c,e - c,a - p] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hli_a_cde : LinearIndependent ℝ ![c - a,d - a,e - a] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hca : c - a=(-l1_)•(d - c)+(-l2_)•(e - c)+(-1 : ℝ)•(a - p) := by
     rw [← neg_sub a c,hac_eq];simp only [neg_add,← neg_smul,neg_one_smul]
   have hda : d - a=(1 - l1_)•(d - c)+(-l2_)•(e - c)+(-1 : ℝ)•(a - p) := by
     rw [show d - a=(d - c) - (a - c) by abel,hac_eq];module
   have hea : e - a=(-l1_)•(d - c)+(1 - l2_)•(e - c)+(-1 : ℝ)•(a - p) := by
     rw [show e - a=(e - c) - (a - c) by abel,hac_eq];module
   have hcomb : (-l1_*g 0+(1 - l1_)*g 1 - l1_*g 2)•(d - c) +
       (-l2_*g 0 - l2_*g 1+(1 - l2_)*g 2)•(e - c) +
       (-(g 0+g 1+g 2))•(a - p)=0 := by
     rw [← hg,hca,hda,hea];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   have hsum0 : g 0+g 1+g 2=0 := by linarith
   have hg1 : g 1=0 := by linear_combination c1+l1_*hsum0
   have hg2 : g 2=0 := by linear_combination c2+l2_*hsum0
   intro i;fin_cases i
   · show g 0=0;linarith
   · exact hg1
   · exact hg2
 have hli_b_cde : LinearIndependent ℝ ![c - b,d - b,e - b] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hcb : c - b=(-l1_)•(d - c)+(-l2_)•(e - c)+s•(a - p) := by
     rw [← neg_sub b c,hbc_eq];simp only [neg_add,← neg_smul,neg_neg]
   have hdb : d - b=(1 - l1_)•(d - c)+(-l2_)•(e - c)+s•(a - p) := by
     rw [show d - b=(d - c) - (b - c) by abel,hbc_eq];module
   have heb : e - b=(-l1_)•(d - c)+(1 - l2_)•(e - c)+s•(a - p) := by
     rw [show e - b=(e - c) - (b - c) by abel,hbc_eq];module
   have hcomb : (-l1_*g 0+(1 - l1_)*g 1 - l1_*g 2)•(d - c) +
       (-l2_*g 0 - l2_*g 1+(1 - l2_)*g 2)•(e - c) +
       (s*(g 0+g 1+g 2))•(a - p)=0 := by
     rw [← hg,hcb,hdb,heb];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   have hsum0 : g 0+g 1+g 2=0 := (mul_eq_zero.mp c3).resolve_left hs.ne'
   have hg1 : g 1=0 := by linear_combination c1+l1_*hsum0
   have hg2 : g 2=0 := by linear_combination c2+l2_*hsum0
   intro i;fin_cases i
   · show g 0=0;linarith
   · exact hg1
   · exact hg2
 have hli_pair_of_3 : ∀ {u v w : E3},LinearIndependent ℝ ![u,v,w] →
     LinearIndependent ℝ ![u,v] /\ LinearIndependent ℝ ![u,w] /\ LinearIndependent ℝ ![v,w] ∧
     LinearIndependent ℝ ![v - u,w - u] := by
   intro u v w hl
   refine ⟨?_,?_,?_,?_⟩
   · have h := hl.comp (![0,1] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![0,1]=![u,v] by ext i;fin_cases i <;> simp] at h
   · have h := hl.comp (![0,2] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![0,2]=![u,w] by ext i;fin_cases i <;> simp] at h
   · have h := hl.comp (![1,2] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![1,2]=![v,w] by ext i;fin_cases i <;> simp] at h
   · rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_two] at hg
     have hsum : ∑ k : Fin 3,(![-(g 0+g 1),g 0,g 1] k)•(![u,v,w] k)=0 := by
       rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg ⊢
       rw [← hg,smul_sub,smul_sub,neg_add,add_smul,neg_smul,neg_smul];abel
     have h1 := Fintype.linearIndependent_iff.mp hl ![-(g 0+g 1),g 0,g 1] hsum 1
     have h2 := Fintype.linearIndependent_iff.mp hl ![-(g 0+g 1),g 0,g 1] hsum 2
     intro i;fin_cases i;simpa using h1;simpa using h2
 have hca_ne : c ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 0)
 have hda_ne : d ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 1)
 have hea_ne : e ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 2)
 have hcb_ne : c ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 0)
 have hdb_ne : d ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 1)
 have heb_ne : e ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 2)
 have hdc_ne : d ≠ c := sub_ne_zero.mp (hli.ne_zero 0)
 have hec_ne : e ≠ c := sub_ne_zero.mp (hli.ne_zero 1)
 have hed_ne : e ≠ d := fun h => by
   have ⟨h1,_,_⟩ := hli_coeff (-1) 1 0 (by simp [h])
   linarith
 have hli_cd_ca : LinearIndependent ℝ ![d - c,a - c] := by
   have h := (hli_pair_of_3 hli_a_cde).1
   rw [Fintype.linearIndependent_iff] at h ⊢;intro g hg;rw [Fin.sum_univ_two] at hg
   have hsum : ∑ k : Fin 2,(![-g 0 - g 1,g 0] k)•(![c - a,d - a] k)=0 := by
     rw [Fin.sum_univ_two];simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hg ⊢
     rw [← hg,show d - c=(d - a) - (c - a) by abel,show a - c=-(c - a) by abel];module
   have h1 := h ![-g 0 - g 1,g 0] hsum 1;have h0 := h ![-g 0 - g 1,g 0] hsum 0
   simp at h0 h1;intro i;fin_cases i
   · exact h1
   · show g 1=0;linarith
 have hli_cd_cb : LinearIndependent ℝ ![d - c,b - c] := by
   have h := (hli_pair_of_3 hli_b_cde).1
   rw [Fintype.linearIndependent_iff] at h ⊢;intro g hg;rw [Fin.sum_univ_two] at hg
   have hsum : ∑ k : Fin 2,(![-g 0 - g 1,g 0] k)•(![c - b,d - b] k)=0 := by
     rw [Fin.sum_univ_two];simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hg ⊢
     rw [← hg,show d - c=(d - b) - (c - b) by abel,show b - c=-(c - b) by abel];module
   have h1 := h ![-g 0 - g 1,g 0] hsum 1;have h0 := h ![-g 0 - g 1,g 0] hsum 0
   simp at h0 h1;intro i;fin_cases i
   · exact h1
   · show g 1=0;linarith
 have hli_ad_ae : LinearIndependent ℝ ![d - a,e - a] := (hli_pair_of_3 hli_a_cde).2.2.1
 have hli_ac_ae : LinearIndependent ℝ ![c - a,e - a] := (hli_pair_of_3 hli_a_cde).2.1
 have hli_bd_be : LinearIndependent ℝ ![d - b,e - b] := (hli_pair_of_3 hli_b_cde).2.2.1
 have hli_bc_be : LinearIndependent ℝ ![c - b,e - b] := (hli_pair_of_3 hli_b_cde).2.1
 have hexp_zero : ∀ (L : E3 →L[ℝ] ℝ) (k : ℝ) (q0_ : E3),q0_ ∈ P -> L q0_+k=0 →
     (∀ q ∈ P,0 <= L q+k) -> IsExposed ℝ P {q ∈ P | L q+k=0} := fun L k q0_ hq0P_ hq00 hnn _ => by
   refine ⟨-L,?_⟩;ext q;simp only [Set.mem_ofPred_eq,ContinuousLinearMap.neg_apply]
   constructor
   · rintro ⟨hqP,hq0⟩;exact ⟨hqP,fun y hyP => by linarith [hnn y hyP]⟩
   · rintro ⟨hqP,hmax⟩;exact ⟨hqP,by linarith [hmax q0_ hq0P_,hnn q hqP]⟩
 have hfinrank2 : ∀ {Sset : Set E3} {u0 u1 u2 : E3},u0 ∈ Sset -> u1 ∈ Sset -> u2 ∈ Sset →
     LinearIndependent ℝ ![u1 - u0,u2 - u0] →
     (∀ z ∈ Sset,z - u0 ∈ Submodule.span ℝ (Set.range ![u1 - u0,u2 - u0])) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=2 := by
   intro Sset u0 u1 u2 hu0 hu1 hu2 hli2 hsub
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![u1 - u0,u2 - u0]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le];rintro _ ⟨x,hx,y,hy,rfl⟩
       change x -ᵥ y ∈ _;rw [vsub_eq_sub,show x - y=(x - u0) - (y - u0) by abel]
       exact Submodule.sub_mem _ (hsub x hx) (hsub y hy)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe]
       fin_cases i;exact vsub_mem_vectorSpan ℝ hu1 hu0;exact vsub_mem_vectorSpan ℝ hu2 hu0
   rw [heq,finrank_span_eq_card hli2];simp
 have hfinrank1 : ∀ {Sset : Set E3} {u0 u1 : E3},u0 ∈ Sset -> u1 ∈ Sset -> u1 ≠ u0 →
     (∀ z ∈ Sset,∃ t : ℝ,z=(1 - t)•u0+t•u1) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=1 := by
   intro Sset u0 u1 hu0 hu1 hu10 hparam
   have hli1 : LinearIndependent ℝ ![u1 - u0] := by
     rw [Fintype.linearIndependent_iff];intro g hg i;rw [Fin.sum_univ_one] at hg;fin_cases i
     exact (smul_eq_zero.mp hg).resolve_right (snz hu10)
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![u1 - u0]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le];rintro _ ⟨x,hx,y,hy,rfl⟩
       change x -ᵥ y ∈ _;rw [vsub_eq_sub]
       obtain ⟨tx,rfl⟩ := hparam x hx;obtain ⟨ty,rfl⟩ := hparam y hy
       have : ((1 - tx)•u0+tx•u1) - ((1 - ty)•u0+ty•u1)=(tx - ty)•(u1 - u0) := by module
       rw [this];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;fin_cases i;exact vsub_mem_vectorSpan ℝ hu1 hu0
   rw [heq,finrank_span_eq_card hli1];simp
 have hF0_repr : ∀ q ∈ F 0,q=(1 - X q - l0_*Z q - l2_*Z q)•c+(X q - l1_*Z q)•d+Z q•a := fun q hq => by
   have h0 : Y q=l2_*Z q := by have := hq.2;dsimp only [g0] at this;linarith
   have ha' : a=c+l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
   have hsum' : 1 - X q - l0_*Z q - l2_*Z q+(X q - l1_*Z q)+Z q=1 := by linear_combination -Z q*hl
   conv_lhs => rw [hcoord q]
   conv_rhs => rw [ha']
   rw [h0]
   calc c+X q•(d - c)+(l2_*Z q)•(e - c)+Z q•(a - p)
      =(1 - X q - l0_*Z q - l2_*Z q+(X q - l1_*Z q)+Z q)•c +
         ((X q - l1_*Z q)+Z q*l1_)•(d - c)+(Z q*l2_)•(e - c)+Z q•(a - p) := by
         rw [hsum',one_smul,show (X q - l1_*Z q)+Z q*l1_=X q by ring,mul_comm (Z q) l2_]
     _=_ := by module
 have hF1_repr : ∀ q ∈ F 1,q=(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e+Z q•a := fun q hq => by
   have h1 : 1 - X q - Y q=l0_*Z q := by have := hq.2;dsimp only [g1] at this;linarith
   have ha' : a=c+l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
   have hsum' : (X q - l1_*Z q)+(Y q - l2_*Z q)+Z q=1 := by linear_combination -h1 - Z q*hl
   conv_lhs => rw [hcoord q]
   conv_rhs => rw [ha']
   calc c+X q•(d - c)+Y q•(e - c)+Z q•(a - p)
      =((X q - l1_*Z q)+(Y q - l2_*Z q)+Z q)•c +
         ((X q - l1_*Z q)+Z q*l1_)•(d - c)+((Y q - l2_*Z q)+Z q*l2_)•(e - c)+Z q•(a - p) := by
         rw [hsum',one_smul,show (X q - l1_*Z q)+Z q*l1_=X q by ring,show (Y q - l2_*Z q)+Z q*l2_=Y q by ring]
     _=_ := by module
 have hF2_repr : ∀ q ∈ F 2,q=(1 - X q - Y q - l0_*Z q)•c+(Y q - l2_*Z q)•e+Z q•a := fun q hq => by
   have h2 : X q=l1_*Z q := by have := hq.2;dsimp only [g2] at this;linarith
   have ha' : a=c+l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
   have hsum' : (1 - l1_*Z q - Y q - l0_*Z q)+(Y q - l2_*Z q)+Z q=1 := by linear_combination -Z q*hl
   conv_lhs => rw [hcoord q]
   conv_rhs => rw [ha']
   rw [h2]
   calc c+(l1_*Z q)•(d - c)+Y q•(e - c)+Z q•(a - p)
      =((1 - l1_*Z q - Y q - l0_*Z q)+(Y q - l2_*Z q)+Z q)•c +
         (Z q*l1_)•(d - c)+((Y q - l2_*Z q)+Z q*l2_)•(e - c)+Z q•(a - p) := by
         rw [hsum',one_smul,mul_comm (Z q) l1_,show (Y q - l2_*Z q)+Z q*l2_=Y q by ring]
     _=_ := by module
 have hF3_repr : ∀ q ∈ F 3,q=(g4 q / s)•c+(g5 q / s)•d+((-Z q) / s)•b := fun q hq => by
   have h3 : s*Y q+l2_*Z q=0 := hq.2
   have hb' : b=c+l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by rw [eq_add_of_sub_eq hb];dsimp only [p];abel
   conv_lhs => rw [hcoord q]
   conv_rhs => rw [hb']
   dsimp only [g4,g5]
   have hsum' : (s*(1 - X q - Y q)+l0_*Z q) / s+(s*X q+l1_*Z q) / s+(-Z q) / s=1 := by
     field_simp [hs.ne'];linear_combination Z q*hl - h3
   have hX' : (s*X q+l1_*Z q) / s+(-Z q) / s*l1_=X q := by field_simp [hs.ne'];ring
   have hY' : (-Z q) / s*l2_=Y q := by field_simp [hs.ne'];linarith
   have hZ' : (-Z q) / s*(-s)=Z q := by field_simp [hs.ne']
   calc c+X q•(d - c)+Y q•(e - c)+Z q•(a - p)
      =((s*(1 - X q - Y q)+l0_*Z q) / s+(s*X q+l1_*Z q) / s+(-Z q) / s)•c +
         ((s*X q+l1_*Z q) / s+(-Z q) / s*l1_)•(d - c) +
         ((-Z q) / s*l2_)•(e - c)+((-Z q) / s*(-s))•(a - p) := by rw [hsum',hX',hY',hZ',one_smul]
     _=_ := by module
 have hF4_repr : ∀ q ∈ F 4,q=(g5 q / s)•d+(g3 q / s)•e+((-Z q) / s)•b := fun q hq => by
   have h4 : s*(1 - X q - Y q)+l0_*Z q=0 := hq.2
   have hb' : b=c+l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by rw [eq_add_of_sub_eq hb];dsimp only [p];abel
   conv_lhs => rw [hcoord q]
   conv_rhs => rw [hb']
   dsimp only [g3,g5]
   have hsum' : (s*X q+l1_*Z q) / s+(s*Y q+l2_*Z q) / s+(-Z q) / s=1 := by
     field_simp [hs.ne'];linear_combination Z q*hl - h4
   have hX' : (s*X q+l1_*Z q) / s+(-Z q) / s*l1_=X q := by field_simp [hs.ne'];ring
   have hY' : (s*Y q+l2_*Z q) / s+(-Z q) / s*l2_=Y q := by field_simp [hs.ne'];ring
   have hZ' : (-Z q) / s*(-s)=Z q := by field_simp [hs.ne']
   calc c+X q•(d - c)+Y q•(e - c)+Z q•(a - p)
      =((s*X q+l1_*Z q) / s+(s*Y q+l2_*Z q) / s+(-Z q) / s)•c +
         ((s*X q+l1_*Z q) / s+(-Z q) / s*l1_)•(d - c) +
         ((s*Y q+l2_*Z q) / s+(-Z q) / s*l2_)•(e - c)+((-Z q) / s*(-s))•(a - p) := by
         rw [hsum',hX',hY',hZ',one_smul]
     _=_ := by module
 have hF5_repr : ∀ q ∈ F 5,q=(g4 q / s)•c+(g3 q / s)•e+((-Z q) / s)•b := fun q hq => by
   have h5 : s*X q+l1_*Z q=0 := hq.2
   have hb' : b=c+l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by rw [eq_add_of_sub_eq hb];dsimp only [p];abel
   conv_lhs => rw [hcoord q]
   conv_rhs => rw [hb']
   dsimp only [g3,g4]
   have hsum' : (s*(1 - X q - Y q)+l0_*Z q) / s+(s*Y q+l2_*Z q) / s+(-Z q) / s=1 := by
     field_simp [hs.ne'];linear_combination Z q*hl - h5
   have hX' : (-Z q) / s*l1_=X q := by field_simp [hs.ne'];linarith
   have hY' : (s*Y q+l2_*Z q) / s+(-Z q) / s*l2_=Y q := by field_simp [hs.ne'];ring
   have hZ' : (-Z q) / s*(-s)=Z q := by field_simp [hs.ne']
   calc c+X q•(d - c)+Y q•(e - c)+Z q•(a - p)
      =((s*(1 - X q - Y q)+l0_*Z q) / s+(s*Y q+l2_*Z q) / s+(-Z q) / s)•c +
         ((-Z q) / s*l1_)•(d - c)+((s*Y q+l2_*Z q) / s+(-Z q) / s*l2_)•(e - c) +
         ((-Z q) / s*(-s))•(a - p) := by rw [hsum',hX',hY',hZ',one_smul]
     _=_ := by module
 have hF_mem : ∀ k : Fin 6,F k ∈ faces P 2 := fun k => by
   have hspan_of_comb : ∀ {u0 u1 u2 z : E3} {r0 r1 r2 : ℝ},r0+r1+r2=1 →
       z=r0•u0+r1•u1+r2•u2 →
       z - u0 ∈ Submodule.span ℝ (Set.range ![u1 - u0,u2 - u0]) := fun {u0 u1 u2 z r0 r1 r2} h1 hz => by
     have : z - u0=r1•(u1 - u0)+r2•(u2 - u0) := by
       calc z - u0=(r0•u0+r1•u1+r2•u2) - (r0+r1+r2)•u0 := by rw [hz,h1,one_smul]
         _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
     rw [this];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
       (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
   fin_cases k
   · have hcF : c ∈ F 0 := ⟨hv_memP _ (by simp),by simp [g0,hYc,hZc]⟩
     have hdF : d ∈ F 0 := ⟨hv_memP _ (by simp),by simp [g0,hYd,hZd]⟩
     have haF : a ∈ F 0 := ⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩
     refine ⟨(by simpa [F,hg0_eq] using hexp_zero L0 (-L0 c) c (hv_memP _ (by simp)) (by rw [← hg0_eq];simp [g0,hYc,hZc]) (fun q hq => by rw [← hg0_eq];exact ((hmemP_iff q).mp hq).1)),
       ⟨c,hcF⟩,hfinrank2 hcF hdF haF hli_cd_ca fun z hz =>
         hspan_of_comb (by linear_combination -Z z*hl) (hF0_repr z hz)⟩
   · have haF : a ∈ F 1 := ⟨hv_memP _ (by simp),by simp [g1,hXa,hYa,hZa];linarith⟩
     have hdF : d ∈ F 1 := ⟨hv_memP _ (by simp),by simp [g1,hXd,hYd,hZd]⟩
     have heF : e ∈ F 1 := ⟨hv_memP _ (by simp),by simp [g1,hXe,hYe,hZe]⟩
     refine ⟨(by simpa [F,hg1_eq] using hexp_zero L1 (1 - L1 c) d (hv_memP _ (by simp)) (by rw [← hg1_eq];simp [g1,hXd,hYd,hZd]) (fun q hq => by rw [← hg1_eq];exact ((hmemP_iff q).mp hq).2.1)),
       ⟨a,haF⟩,hfinrank2 haF hdF heF hli_ad_ae fun z hz => by
         have h1 : 1 - X z - Y z=l0_*Z z := by have := hz.2;dsimp only [g1] at this;linarith
         refine hspan_of_comb (r0 := Z z) (r1 := X z - l1_*Z z) (r2 := Y z - l2_*Z z) (by linear_combination -h1 - Z z*hl) ?_
         conv_lhs => rw [hF1_repr z hz]
         abel⟩
   · have haF : a ∈ F 2 := ⟨hv_memP _ (by simp),by simp [g2,hXa,hZa]⟩
     have hcF : c ∈ F 2 := ⟨hv_memP _ (by simp),by simp [g2,hXc,hZc]⟩
     have heF : e ∈ F 2 := ⟨hv_memP _ (by simp),by simp [g2,hXe,hZe]⟩
     refine ⟨(by simpa [F,hg2_eq] using hexp_zero L2 (-L2 c) c (hv_memP _ (by simp)) (by rw [← hg2_eq];simp [g2,hXc,hZc]) (fun q hq => by rw [← hg2_eq];exact ((hmemP_iff q).mp hq).2.2.1)),
       ⟨a,haF⟩,hfinrank2 haF hcF heF hli_ac_ae fun z hz => by
         have h2 : X z=l1_*Z z := by have := hz.2;dsimp only [g2] at this;linarith
         refine hspan_of_comb (r0 := Z z) (r1 := 1 - X z - Y z - l0_*Z z) (r2 := Y z - l2_*Z z) (by linear_combination -h2 - Z z*hl) ?_
         conv_lhs => rw [hF2_repr z hz]
         abel⟩
   · have hcF : c ∈ F 3 := ⟨hv_memP _ (by simp),by simp [g3,hYc,hZc]⟩
     have hdF : d ∈ F 3 := ⟨hv_memP _ (by simp),by simp [g3,hYd,hZd]⟩
     have hbF : b ∈ F 3 := ⟨hv_memP _ (by simp),by simp [g3,hYb,hZb];ring⟩
     refine ⟨(by simpa [F,hg3_eq] using hexp_zero L3 (-L3 c) c (hv_memP _ (by simp)) (by rw [← hg3_eq];simp [g3,hYc,hZc]) (fun q hq => by rw [← hg3_eq];exact ((hmemP_iff q).mp hq).2.2.2.1)),
       ⟨c,hcF⟩,hfinrank2 hcF hdF hbF hli_cd_cb fun z hz =>
         hspan_of_comb (by have h3 : s*Y z+l2_*Z z=0 := hz.2;dsimp only [g4,g5];field_simp [hs.ne'];linear_combination Z z*hl - h3)
           (hF3_repr z hz)⟩
   · have hbF : b ∈ F 4 := ⟨hv_memP _ (by simp),by dsimp only [g4];rw [hXb,hYb,hZb];linear_combination -s*hl⟩
     have hdF : d ∈ F 4 := ⟨hv_memP _ (by simp),by simp [g4,hXd,hYd,hZd]⟩
     have heF : e ∈ F 4 := ⟨hv_memP _ (by simp),by simp [g4,hXe,hYe,hZe]⟩
     refine ⟨(by simpa [F,hg4_eq] using hexp_zero L4 (s - L4 c) d (hv_memP _ (by simp)) (by rw [← hg4_eq];simp [g4,hXd,hYd,hZd]) (fun q hq => by rw [← hg4_eq];exact ((hmemP_iff q).mp hq).2.2.2.2.1)),
       ⟨b,hbF⟩,hfinrank2 hbF hdF heF hli_bd_be fun z hz => by
         have h4 : s*(1 - X z - Y z)+l0_*Z z=0 := hz.2
         refine hspan_of_comb (r0 := (-Z z) / s) (r1 := g5 z / s) (r2 := g3 z / s)
           (by dsimp only [g3,g5];field_simp [hs.ne'];linear_combination Z z*hl - h4) ?_
         conv_lhs => rw [hF4_repr z hz]
         abel⟩
   · have hbF : b ∈ F 5 := ⟨hv_memP _ (by simp),by simp [g5,hXb,hZb];ring⟩
     have hcF : c ∈ F 5 := ⟨hv_memP _ (by simp),by simp [g5,hXc,hZc]⟩
     have heF : e ∈ F 5 := ⟨hv_memP _ (by simp),by simp [g5,hXe,hZe]⟩
     refine ⟨(by simpa [F,hg5_eq] using hexp_zero L5 (-L5 c) c (hv_memP _ (by simp)) (by rw [← hg5_eq];simp [g5,hXc,hZc]) (fun q hq => by rw [← hg5_eq];exact ((hmemP_iff q).mp hq).2.2.2.2.2)),
       ⟨b,hbF⟩,hfinrank2 hbF hcF heF hli_bc_be fun z hz => by
         have h5 : s*X z+l1_*Z z=0 := hz.2
         refine hspan_of_comb (r0 := (-Z z) / s) (r1 := g4 z / s) (r2 := g3 z / s)
           (by dsimp only [g3,g4];field_simp [hs.ne'];linear_combination Z z*hl - h5) ?_
         conv_lhs => rw [hF5_repr z hz]
         abel⟩
 exact ⟨hmemP_iff,hli_a_cde,hli_b_cde,hli_cd_ca,hli_cd_cb,hF_mem,
   hF0_repr,hF1_repr,hF2_repr,hF3_repr,hF4_repr,hF5_repr⟩
private lemma bipyramid_F_inj {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hXd : cx (d - c)=1) (hYd : cy (d - c)=0) (hZd : cz (d - c)=0)
   (hXa : cx (a - c)=l1_) (hYa : cy (a - c)=l2_) (hZa : cz (a - c)=1) :
   let P : Set E3 := convexHull ℝ ({a,b,c,d,e} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - c)
   let Y : E3 -> ℝ := fun q => cy (q - c)
   let Z : E3 -> ℝ := fun q => cz (q - c)
   let g0 : E3 -> ℝ := fun q => Y q - l2_*Z q
   let g1 : E3 -> ℝ := fun q => 1 - X q - Y q - l0_*Z q
   let g2 : E3 -> ℝ := fun q => X q - l1_*Z q
   let g3 : E3 -> ℝ := fun q => s*Y q+l2_*Z q
   let g4 : E3 -> ℝ := fun q => s*(1 - X q - Y q)+l0_*Z q
   let g5 : E3 -> ℝ := fun q => s*X q+l1_*Z q
   let F : Fin 6 -> Set E3 := ![{q ∈ P | g0 q=0},{q ∈ P | g1 q=0},{q ∈ P | g2 q=0},
     {q ∈ P | g3 q=0},{q ∈ P | g4 q=0},{q ∈ P | g5 q=0}]
   Function.Injective F := by
 intro P X Y Z g0 g1 g2 g3 g4 g5 F
 change X d=1 at hXd;change Y d=0 at hYd;change Z d=0 at hZd
 change X a=l1_ at hXa;change Y a=l2_ at hYa;change Z a=1 at hZa
 have hXc : X c=0 := by simp [X]
 have hYc : Y c=0 := by simp [Y]
 have hZc : Z c=0 := by simp [Z]
 have hv_memP : ∀ z ∈ ({a,b,c,d,e} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hF_inj : Function.Injective F := by
   have ha_iff : ∀ k : Fin 6,a ∈ F k ↔ k=0 \/ k=1 \/ k=2 := fun k => by
     fin_cases k
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g1,hXa,hYa,hZa];linarith⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g2,hXa,hZa]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change g3 a ≠ 0;simp [g3,hYa,hZa];nlinarith only [hl2,hs]),fun h => by simp at h⟩
     · exact ⟨fun h => absurd h.2 (by change g4 a ≠ 0;simp [g4,hXa,hYa,hZa];nlinarith only [hl0,hl1,hl2,hl,hs]),fun h => by simp at h⟩
     · exact ⟨fun h => absurd h.2 (by change g5 a ≠ 0;simp [g5,hXa,hZa];nlinarith only [hl1,hs]),fun h => by simp at h⟩
   have hc_iff : ∀ k : Fin 6,c ∈ F k ↔ k=0 \/ k=2 \/ k=3 \/ k=5 := fun k => by
     fin_cases k
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g0,hYc,hZc]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change g1 c ≠ 0;simp [g1,hXc,hYc,hZc]),fun h => by simp at h⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g2,hXc,hZc]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g3,hYc,hZc]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change g4 c ≠ 0;simp [g4,hXc,hYc,hZc];linarith),fun h => by simp at h⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g5,hXc,hZc]⟩⟩
   have hd_iff : ∀ k : Fin 6,d ∈ F k ↔ k=0 \/ k=1 \/ k=3 \/ k=4 := fun k => by
     fin_cases k
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g0,hYd,hZd]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g1,hXd,hYd,hZd]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change g2 d ≠ 0;simp [g2,hXd,hZd]),fun h => by simp at h⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g3,hYd,hZd]⟩⟩
     · exact ⟨fun _ => by decide,fun _ => ⟨hv_memP _ (by simp),by simp [g4,hXd,hYd,hZd]⟩⟩
     · exact ⟨fun h => absurd h.2 (by change g5 d ≠ 0;simp [g5,hXd,hZd];linarith),fun h => by simp at h⟩
   intro i j hij
   have ha' : (i=0 \/ i=1 \/ i=2) ↔ (j=0 \/ j=1 \/ j=2) := by rw [← ha_iff i,← ha_iff j,hij]
   have hc' : (i=0 \/ i=2 \/ i=3 \/ i=5) ↔ (j=0 \/ j=2 \/ j=3 \/ j=5) := by rw [← hc_iff i,← hc_iff j,hij]
   have hd' : (i=0 \/ i=1 \/ i=3 \/ i=4) ↔ (j=0 \/ j=1 \/ j=3 \/ j=4) := by rw [← hd_iff i,← hd_iff j,hij]
   fin_cases i <;> fin_cases j <;> simp at ha' hc' hd' ⊢
 exact hF_inj
private lemma bipyramid_faces {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=c+cx (q - c)•(d - c)+cy (q - c)•(e - c)+cz (q - c)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (hXd : cx (d - c)=1) (hYd : cy (d - c)=0) (hZd : cz (d - c)=0)
   (hXe : cx (e - c)=0) (hYe : cy (e - c)=1) (hZe : cz (e - c)=0)
   (hXa : cx (a - c)=l1_) (hYa : cy (a - c)=l2_) (hZa : cz (a - c)=1)
   (hXb : cx (b - c)=l1_) (hYb : cy (b - c)=l2_) (hZb : cz (b - c)=-s) :
   let P : Set E3 := convexHull ℝ ({a,b,c,d,e} : Set E3)
   let p : E3 := c+l1_•(d - c)+l2_•(e - c)
   let X : E3 -> ℝ := fun q => cx (q - c)
   let Y : E3 -> ℝ := fun q => cy (q - c)
   let Z : E3 -> ℝ := fun q => cz (q - c)
   let g0 : E3 -> ℝ := fun q => Y q - l2_*Z q
   let g1 : E3 -> ℝ := fun q => 1 - X q - Y q - l0_*Z q
   let g2 : E3 -> ℝ := fun q => X q - l1_*Z q
   let g3 : E3 -> ℝ := fun q => s*Y q+l2_*Z q
   let g4 : E3 -> ℝ := fun q => s*(1 - X q - Y q)+l0_*Z q
   let g5 : E3 -> ℝ := fun q => s*X q+l1_*Z q
   let F : Fin 6 -> Set E3 := ![{q ∈ P | g0 q=0},{q ∈ P | g1 q=0},{q ∈ P | g2 q=0},
     {q ∈ P | g3 q=0},{q ∈ P | g4 q=0},{q ∈ P | g5 q=0}]
   ∀ G ∈ faces P 2,∃ k : Fin 6,G=F k := by
 classical
 intro P p X Y Z g0 g1 g2 g3 g4 g5 F
 have hhrep := bipyramid_hrep hl0 hl1 hl2 hl hs hli hb cx cy cz hcoord hXd hYd hZd hXe hYe hZe hXa hYa hZa hXb hYb hZb
 change (∀ q : E3,q ∈ P ↔ 0 <= g0 q /\ 0 <= g1 q /\ 0 <= g2 q /\ 0 <= g3 q /\ 0 <= g4 q /\ 0 <= g5 q) ∧
   LinearIndependent ℝ ![c - a,d - a,e - a] ∧
   LinearIndependent ℝ ![c - b,d - b,e - b] ∧
   LinearIndependent ℝ ![d - c,a - c] ∧
   LinearIndependent ℝ ![d - c,b - c] ∧
   (∀ k : Fin 6,F k ∈ faces P 2) ∧
   (∀ q ∈ F 0,q=(1 - X q - l0_*Z q - l2_*Z q)•c+(X q - l1_*Z q)•d+Z q•a) ∧
   (∀ q ∈ F 1,q=(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 2,q=(1 - X q - Y q - l0_*Z q)•c+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 3,q=(g4 q / s)•c+(g5 q / s)•d+((-Z q) / s)•b) ∧
   (∀ q ∈ F 4,q=(g5 q / s)•d+(g3 q / s)•e+((-Z q) / s)•b) ∧
   (∀ q ∈ F 5,q=(g4 q / s)•c+(g3 q / s)•e+((-Z q) / s)•b) at hhrep
 obtain ⟨hmemP_iff,hli_a_cde,hli_b_cde,hli_cd_ca,hli_cd_cb,hF_mem,
   hF0_repr,hF1_repr,hF2_repr,hF3_repr,hF4_repr,hF5_repr⟩ := hhrep
 change ∀ q : E3,q=c+X q•(d - c)+Y q•(e - c)+Z q•(a - p) at hcoord
 change X d=1 at hXd;change Y d=0 at hYd;change Z d=0 at hZd
 change X e=0 at hXe;change Y e=1 at hYe;change Z e=0 at hZe
 change X a=l1_ at hXa;change Y a=l2_ at hYa;change Z a=1 at hZa
 change X b=l1_ at hXb;change Y b=l2_ at hYb;change Z b=-s at hZb
 have hXc : X c=0 := by simp [X]
 have hYc : Y c=0 := by simp [Y]
 have hZc : Z c=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy+(-l2_)•cz
 let L1 : E3 →L[ℝ] ℝ := (-1 : ℝ)•cx+(-1 : ℝ)•cy+(-l0_)•cz
 let L2 : E3 →L[ℝ] ℝ := cx+(-l1_)•cz
 let L3 : E3 →L[ℝ] ℝ := s•cy+l2_•cz
 let L4 : E3 →L[ℝ] ℝ := (-s)•cx+(-s)•cy+l0_•cz
 let L5 : E3 →L[ℝ] ℝ := s•cx+l1_•cz
 have hg0_eq : ∀ q,g0 q=L0 q+(-L0 c) := fun q => by simp [g0,L0,Y,Z,map_sub];ring
 have hg1_eq : ∀ q,g1 q=L1 q+(1 - L1 c) := fun q => by simp [g1,L1,X,Y,Z,map_sub];ring
 have hg2_eq : ∀ q,g2 q=L2 q+(-L2 c) := fun q => by simp [g2,L2,X,Z,map_sub];ring
 have hg3_eq : ∀ q,g3 q=L3 q+(-L3 c) := fun q => by simp [g3,L3,Y,Z,map_sub];ring
 have hg4_eq : ∀ q,g4 q=L4 q+(s - L4 c) := fun q => by simp [g4,L4,X,Y,Z,map_sub];ring
 have hg5_eq : ∀ q,g5 q=L5 q+(-L5 c) := fun q => by simp [g5,L5,X,Z,map_sub];ring
 have hv_memP : ∀ z ∈ ({a,b,c,d,e} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hca_ne : c ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 0)
 have hda_ne : d ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 1)
 have hcb_ne : c ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 0)
 have hdb_ne : d ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 1)
 have hdc_ne : d ≠ c := sub_ne_zero.mp (hli.ne_zero 0)
 have hexp_zero : ∀ (L : E3 →L[ℝ] ℝ) (k : ℝ) (q0_ : E3),q0_ ∈ P -> L q0_+k=0 →
     (∀ q ∈ P,0 <= L q+k) -> IsExposed ℝ P {q ∈ P | L q+k=0} := fun L k q0_ hq0P_ hq00 hnn _ => by
   refine ⟨-L,?_⟩;ext q;simp only [Set.mem_ofPred_eq,ContinuousLinearMap.neg_apply]
   constructor
   · rintro ⟨hqP,hq0⟩;exact ⟨hqP,fun y hyP => by linarith [hnn y hyP]⟩
   · rintro ⟨hqP,hmax⟩;exact ⟨hqP,by linarith [hmax q0_ hq0P_,hnn q hqP]⟩
 have hfinrank1 : ∀ {Sset : Set E3} {u0 u1 : E3},u0 ∈ Sset -> u1 ∈ Sset -> u1 ≠ u0 →
     (∀ z ∈ Sset,∃ t : ℝ,z=(1 - t)•u0+t•u1) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=1 := by
   intro Sset u0 u1 hu0 hu1 hu10 hparam
   have hli1 : LinearIndependent ℝ ![u1 - u0] := by
     rw [Fintype.linearIndependent_iff];intro g hg i;rw [Fin.sum_univ_one] at hg;fin_cases i
     exact (smul_eq_zero.mp hg).resolve_right (snz hu10)
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![u1 - u0]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le];rintro _ ⟨x,hx,y,hy,rfl⟩
       change x -ᵥ y ∈ _;rw [vsub_eq_sub]
       obtain ⟨tx,rfl⟩ := hparam x hx;obtain ⟨ty,rfl⟩ := hparam y hy
       have : ((1 - tx)•u0+tx•u1) - ((1 - ty)•u0+ty•u1)=(tx - ty)•(u1 - u0) := by module
       rw [this];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;fin_cases i;exact vsub_mem_vectorSpan ℝ hu1 hu0
   rw [heq,finrank_span_eq_card hli1];simp
 have hfaces2_eq : ∀ G ∈ faces P 2,∃ k : Fin 6,G=F k := by
   rintro G ⟨hexp,hne,hdim⟩
   let v : Fin 5 -> E3 := ![a,b,c,d,e]
   have hrange_v : Set.range v={a,b,c,d,e} := by
     ext x;constructor
     · rintro ⟨i,rfl⟩;fin_cases i <;> simp [v]
     · rintro (rfl | rfl | rfl | rfl | rfl)
       · exact ⟨0,rfl⟩
       · exact ⟨1,rfl⟩
       · exact ⟨2,rfl⟩
       · exact ⟨3,rfl⟩
       · exact ⟨4,rfl⟩
   dsimp only [P] at hexp;rw [← hrange_v] at hexp
   obtain ⟨L,M,hleM,hIne,hGeq⟩ := exposed_eq_convexHull_filter hexp hne
   let I : Finset (Fin 5) := Finset.univ.filter (fun i => L (v i)=M)
   change G=convexHull ℝ (v '' (I : Set (Fin 5))) at hGeq
   have hI_card_ge : 3 <= I.card := by
     by_contra hlt;obtain ⟨i0,hi0⟩ := hIne
     have hsub : vectorSpan ℝ G <= Submodule.span ℝ ((I.erase i0).image (fun i => v i - v i0) : Set E3) := by
       rw [hGeq,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan,vectorSpan_def,Submodule.span_le]
       rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
       change v i -ᵥ v j ∈ _;rw [vsub_eq_sub,show v i - v j=(v i - v i0) - (v j - v i0) by abel]
       have hmem : ∀ k ∈ I,v k - v i0 ∈ Submodule.span ℝ ((I.erase i0).image (fun i => v i - v i0) : Set E3) := fun k hk => by
         by_cases hki : k=i0
         · rw [hki,sub_self];exact Submodule.zero_mem _
         · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hki,hk⟩,rfl⟩))
       exact Submodule.sub_mem _ (hmem i hi) (hmem j hj)
     have h1 := Submodule.finrank_mono hsub
     have h2 : Module.finrank ℝ (Submodule.span ℝ ((I.erase i0).image (fun i => v i - v i0) : Set E3)) ≤
         ((I.erase i0).image (fun i => v i - v i0)).card := finrank_span_finset_le_card _
     have h3 : ((I.erase i0).image (fun i => v i - v i0)).card <= (I.erase i0).card := Finset.card_image_le
     have h4 : (I.erase i0).card=I.card - 1 := Finset.card_erase_of_mem hi0
     have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨i0,hi0⟩
     omega
   have hI_lt5 : I.card < 5 := by
     by_contra hge
     have hle5 : I.card <= 5 := by simpa using Finset.card_le_univ I
     have hIuniv : I=Finset.univ := Finset.eq_univ_of_card I (by simp;omega)
     have hGP : G=P := by rw [hGeq,hIuniv,Finset.coe_univ,Set.image_univ,hrange_v]
     have hdim3 : Module.finrank ℝ (vectorSpan ℝ P)=3 := by
       have htop : Submodule.span ℝ (Set.range ![c - a,d - a,e - a]) <= vectorSpan ℝ P := by
         rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe]
         fin_cases i
         · exact vsub_mem_vectorSpan ℝ (hv_memP _ (by simp)) (hv_memP _ (by simp))
         · exact vsub_mem_vectorSpan ℝ (hv_memP _ (by simp)) (hv_memP _ (by simp))
         · exact vsub_mem_vectorSpan ℝ (hv_memP _ (by simp)) (hv_memP _ (by simp))
       have h1 := Submodule.finrank_mono htop;rw [finrank_span_eq_card hli_a_cde] at h1
       have h2 : Module.finrank ℝ (vectorSpan ℝ P) <= Module.finrank ℝ E3 := Submodule.finrank_le _
       have h3 : Module.finrank ℝ E3=3 := finrank_euclideanSpace_fin
       simp only [Fintype.card_fin] at h1;omega
     rw [hGP,hdim3] at hdim;omega
   have hrelL : s*L (v 0)+L (v 1)=(1+s)*(l0_*L (v 2)+l1_*L (v 3)+l2_*L (v 4)) := by
     have hvec : s•a+b=(1+s)•(l0_•c+l1_•d+l2_•e) := by
       have hp_eq : p=l0_•c+l1_•d+l2_•e := by
         dsimp only [p]
         calc c+l1_•(d - c)+l2_•(e - c)
            =(l0_+l1_+l2_)•c+l1_•(d - c)+l2_•(e - c) := by rw [hl,one_smul]
           _=l0_•c+l1_•d+l2_•e := by module
       have h1 : b - p=(-s)•(a - p) := hb
       rw [smul_sub,neg_smul,neg_smul] at h1
       have h2 : s•a+b=(1+s)•p := by
         rw [add_smul,one_smul]
         calc s•a+b=(b - p)+p+s•a := by abel
           _=(-(s•a) - -(s•p))+p+s•a := by rw [h1]
           _=_ := by abel
       rwa [hp_eq] at h2
     have hL := congrArg L hvec
     simp only [map_add,map_smul,smul_eq_mul] at hL
     exact hL
   have hnot_ab : ¬ ((0 : Fin 5) ∈ I /\ (1 : Fin 5) ∈ I) := fun ⟨h0,h1⟩ => by
     have hm0 : L (v 0)=M := (Finset.mem_filter.mp h0).2
     have hm1 : L (v 1)=M := (Finset.mem_filter.mp h1).2
     have hsum : (1+s)*(l0_*(M - L (v 2))+l1_*(M - L (v 3))+l2_*(M - L (v 4)))=0 := by
       linear_combination hrelL - s*hm0 - hm1+(1+s)*M*hl
     have hsum' : l0_*(M - L (v 2))+l1_*(M - L (v 3))+l2_*(M - L (v 4))=0 := by nlinarith only [hsum,hs]
     have h2le := hleM 2;have h3le := hleM 3;have h4le := hleM 4
     have h2 : (2 : Fin 5) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ 2,by nlinarith only [hsum',hl0,hl1,hl2,h2le,h3le,h4le]⟩
     have h3 : (3 : Fin 5) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ 3,by nlinarith only [hsum',hl0,hl1,hl2,h2le,h3le,h4le]⟩
     have h4 : (4 : Fin 5) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ 4,by nlinarith only [hsum',hl0,hl1,hl2,h2le,h3le,h4le]⟩
     have : I=Finset.univ := by ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
     rw [this] at hI_lt5;simp at hI_lt5
   have hnot_cde : ¬ ((2 : Fin 5) ∈ I /\ (3 : Fin 5) ∈ I /\ (4 : Fin 5) ∈ I) := fun ⟨h2,h3,h4⟩ => by
     have hm2 : L (v 2)=M := (Finset.mem_filter.mp h2).2
     have hm3 : L (v 3)=M := (Finset.mem_filter.mp h3).2
     have hm4 : L (v 4)=M := (Finset.mem_filter.mp h4).2
     have hsum : s*(M - L (v 0))+(M - L (v 1))=0 := by linear_combination -hrelL - (1+s)*(l0_*hm2+l1_*hm3+l2_*hm4) - (1+s)*M*hl
     have h0le := hleM 0;have h1le := hleM 1
     exact hnot_ab ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0,by nlinarith only [hsum,hs,h0le,h1le]⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ 1,by nlinarith only [hsum,hs,h0le,h1le]⟩⟩
   have hI_cases : I={0,2,3} \/ I={0,3,4} \/ I={0,2,4} ∨
       I={1,2,3} \/ I={1,3,4} \/ I={1,2,4} := by
     by_cases h0 : (0 : Fin 5) ∈ I
     · have h1 : (1 : Fin 5) ∉ I := fun h1 => hnot_ab ⟨h0,h1⟩
       by_cases h2 : (2 : Fin 5) ∈ I
       · by_cases h3 : (3 : Fin 5) ∈ I
         · have h4 : (4 : Fin 5) ∉ I := fun h4 => hnot_cde ⟨h2,h3,h4⟩
           left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
         · by_cases h4 : (4 : Fin 5) ∈ I
           · right;right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
           · exfalso;have hle : I ⊆ {0,2} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
             have := Finset.card_le_card hle;simp at this;omega
       · by_cases h3 : (3 : Fin 5) ∈ I
         · by_cases h4 : (4 : Fin 5) ∈ I
           · right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
           · exfalso;have hle : I ⊆ {0,3} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
             have := Finset.card_le_card hle;simp at this;omega
         · exfalso;have hle : I ⊆ {0,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
           have := Finset.card_le_card hle;simp at this;omega
     · by_cases h1 : (1 : Fin 5) ∈ I
       · by_cases h2 : (2 : Fin 5) ∈ I
         · by_cases h3 : (3 : Fin 5) ∈ I
           · have h4 : (4 : Fin 5) ∉ I := fun h4 => hnot_cde ⟨h2,h3,h4⟩
             right;right;right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
           · by_cases h4 : (4 : Fin 5) ∈ I
             · right;right;right;right;right;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
             · exfalso;have hle : I ⊆ {1,2} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hle;simp at this;omega
         · by_cases h3 : (3 : Fin 5) ∈ I
           · by_cases h4 : (4 : Fin 5) ∈ I
             · right;right;right;right;left;ext x;fin_cases x <;> simp [h0,h1,h2,h3,h4]
             · exfalso;have hle : I ⊆ {1,3} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
               have := Finset.card_le_card hle;simp at this;omega
           · exfalso;have hle : I ⊆ {1,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
             have := Finset.card_le_card hle;simp at this;omega
       · exfalso
         have hsub : I ⊆ {2,3,4} := fun x hx => by fin_cases x <;> first | exact absurd hx ‹_› | decide
         have heq : I={2,3,4} := Finset.eq_of_subset_of_card_le hsub (by simp;omega)
         exact hnot_cde ⟨by rw [heq];simp,by rw [heq];simp,by rw [heq];simp⟩
   have hconv_Fk : ∀ k : Fin 6,Convex ℝ (F k) := fun k => by
     have hconv_zero : ∀ (L : E3 →L[ℝ] ℝ) (k0 : ℝ),Convex ℝ {z ∈ P | L z+k0=0} := fun L k0 x hx y hy r1_ r2_ hr1_ hr2_ hr12 => by
       refine ⟨(convex_convexHull ℝ _) hx.1 hy.1 hr1_ hr2_ hr12,?_⟩
       rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
       calc r1_*L x+r2_*L y+k0=r1_*(L x+k0)+r2_*(L y+k0)+(1 - (r1_+r2_))*k0 := by ring
         _=0 := by rw [hx.2,hy.2,hr12];ring
     fin_cases k
     · simpa [F,hg0_eq] using hconv_zero L0 (-L0 c)
     · simpa [F,hg1_eq] using hconv_zero L1 (1 - L1 c)
     · simpa [F,hg2_eq] using hconv_zero L2 (-L2 c)
     · simpa [F,hg3_eq] using hconv_zero L3 (-L3 c)
     · simpa [F,hg4_eq] using hconv_zero L4 (s - L4 c)
     · simpa [F,hg5_eq] using hconv_zero L5 (-L5 c)
   have hG_eq_Fk : ∀ (k : Fin 6) (J : Finset (Fin 5)),
       (∀ i ∈ J,v i ∈ F k) -> (∀ q ∈ F k,q ∈ convexHull ℝ (v '' (J : Set (Fin 5)))) →
       convexHull ℝ (v '' (J : Set (Fin 5)))=F k := fun k J h1 h2 =>
     Subset.antisymm (convexHull_min (by rintro _ ⟨i,hi,rfl⟩;exact h1 i hi) (hconv_Fk k)) h2
   rcases hI_cases with hI0 | hI1 | hI2 | hI3 | hI4 | hI5
   · refine ⟨0,?_⟩
     rw [hGeq,hI0]
     refine hG_eq_Fk 0 {0,2,3} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,g0,hYa,hZa,hYc,hZc,hYd,hZd]⟩) fun q hq => ?_
     obtain ⟨_,h1,h2,h3,_,_⟩ := (hmemP_iff q).mp hq.1
     have h0 : Y q=l2_*Z q := by have := hq.2;dsimp only [g0] at this;linarith
     have hZnn : 0 <= Z q := by
       dsimp only [g3] at h3;rw [h0] at h3
       have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
       nlinarith only [h3,hpos]
     have hcm := (convex_convexHull ℝ (v '' ({0,2,3} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![1 - X q - l0_*Z q - l2_*Z q,X q - l1_*Z q,Z q]) (z := ![v 2,v 3,v 0])
       (fun i _ => by fin_cases i;(change 0 <= 1 - X q - l0_*Z q - l2_*Z q;dsimp only [g1] at h1;linarith);exact h2;exact hZnn)
       (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];linear_combination -Z q*hl)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨2,by simp,rfl⟩;exact ⟨3,by simp,rfl⟩;exact ⟨0,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![1 - X q - l0_*Z q - l2_*Z q,X q - l1_*Z q,Z q] i)•(![v 2,v 3,v 0] i)=q := by
       rw [Fin.sum_univ_three];simpa [v] using (hF0_repr q hq).symm
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨1,?_⟩
     rw [hGeq,hI1]
     refine hG_eq_Fk 1 {0,3,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,g1,hXa,hYa,hZa,hXd,hYd,hZd,hXe,hYe,hZe];try linarith⟩) fun q hq => ?_
     obtain ⟨h0,_,h2,_,h4,_⟩ := (hmemP_iff q).mp hq.1
     have h1 : 1 - X q - Y q=l0_*Z q := by have := hq.2;dsimp only [g1] at this;linarith
     have hZnn : 0 <= Z q := by
       dsimp only [g4] at h4;rw [h1] at h4
       have hpos : 0 < (s+1)*l0_ := mul_pos (by linarith) hl0
       nlinarith only [h4,hpos]
     have hcm := (convex_convexHull ℝ (v '' ({0,3,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![X q - l1_*Z q,Y q - l2_*Z q,Z q]) (z := ![v 3,v 4,v 0])
       (fun i _ => by fin_cases i;exact h2;exact h0;exact hZnn)
       (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];linear_combination -h1 - Z q*hl)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨3,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩;exact ⟨0,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![X q - l1_*Z q,Y q - l2_*Z q,Z q] i)•(![v 3,v 4,v 0] i)=q := by
       rw [Fin.sum_univ_three];simpa [v] using (hF1_repr q hq).symm
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨2,?_⟩
     rw [hGeq,hI2]
     refine hG_eq_Fk 2 {0,2,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,g2,hXa,hZa,hXc,hZc,hXe,hZe]⟩) fun q hq => ?_
     obtain ⟨h0,h1,_,_,_,h5⟩ := (hmemP_iff q).mp hq.1
     have h2 : X q=l1_*Z q := by have := hq.2;dsimp only [g2] at this;linarith
     have hZnn : 0 <= Z q := by
       dsimp only [g5] at h5;rw [h2] at h5
       have hpos : 0 < (s+1)*l1_ := mul_pos (by linarith) hl1
       nlinarith only [h5,hpos]
     have hcm := (convex_convexHull ℝ (v '' ({0,2,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![1 - X q - Y q - l0_*Z q,Y q - l2_*Z q,Z q]) (z := ![v 2,v 4,v 0])
       (fun i _ => by fin_cases i;exact h1;exact h0;exact hZnn)
       (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val];linear_combination -h2 - Z q*hl)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨2,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩;exact ⟨0,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![1 - X q - Y q - l0_*Z q,Y q - l2_*Z q,Z q] i)•(![v 2,v 4,v 0] i)=q := by
       rw [Fin.sum_univ_three];simpa [v] using (hF2_repr q hq).symm
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨3,?_⟩
     rw [hGeq,hI3]
     refine hG_eq_Fk 3 {1,2,3} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,g3,hYb,hZb,hYc,hZc,hYd,hZd];try ring⟩) fun q hq => ?_
     obtain ⟨h0,_,_,_,h4,h5⟩ := (hmemP_iff q).mp hq.1
     have h3 : s*Y q+l2_*Z q=0 := hq.2
     have hZnp : Z q <= 0 := by
       have hcomb : (s+1)*l2_*(-Z q)=s*g0 q - (s*Y q+l2_*Z q) := by dsimp only [g0];ring
       have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
       nlinarith only [hcomb,h0,h3,hpos,hs]
     have hcm := (convex_convexHull ℝ (v '' ({1,2,3} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![g4 q / s,g5 q / s,(-Z q) / s]) (z := ![v 2,v 3,v 1])
       (fun i _ => by fin_cases i;exact div_nonneg h4 hs.le;exact div_nonneg h5 hs.le;exact div_nonneg (by linarith) hs.le)
       (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,g4,g5];field_simp [hs.ne'];linear_combination Z q*hl - h3)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨2,by simp,rfl⟩;exact ⟨3,by simp,rfl⟩;exact ⟨1,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![g4 q / s,g5 q / s,(-Z q) / s] i)•(![v 2,v 3,v 1] i)=q := by
       rw [Fin.sum_univ_three];simpa [v] using (hF3_repr q hq).symm
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨4,?_⟩
     rw [hGeq,hI4]
     have hsub4 : ∀ i ∈ ({1,3,4} : Finset (Fin 5)),v i ∈ F 4 := fun i hi => by
       fin_cases i
       · exact absurd hi (by decide)
       · exact ⟨hv_memP _ (by simp [v]),by change g4 b=0;dsimp only [g4];rw [hXb,hYb,hZb];linear_combination -s*hl⟩
       · exact absurd hi (by decide)
       · exact ⟨hv_memP _ (by simp [v]),by simp [v,g4,hXd,hYd,hZd]⟩
       · exact ⟨hv_memP _ (by simp [v]),by simp [v,g4,hXe,hYe,hZe]⟩
     refine hG_eq_Fk 4 {1,3,4} hsub4 fun q hq => ?_
     obtain ⟨_,h1,_,h3,_,h5⟩ := (hmemP_iff q).mp hq.1
     have h4 : s*(1 - X q - Y q)+l0_*Z q=0 := hq.2
     have hZnp : Z q <= 0 := by
       have hcomb : (s+1)*l0_*(-Z q)=s*g1 q - (s*(1 - X q - Y q)+l0_*Z q) := by dsimp only [g1];ring
       have hpos : 0 < (s+1)*l0_ := mul_pos (by linarith) hl0
       nlinarith only [hcomb,h1,h4,hpos,hs]
     have hcm := (convex_convexHull ℝ (v '' ({1,3,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![g5 q / s,g3 q / s,(-Z q) / s]) (z := ![v 3,v 4,v 1])
       (fun i _ => by fin_cases i;exact div_nonneg h5 hs.le;exact div_nonneg h3 hs.le;exact div_nonneg (by linarith) hs.le)
       (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,g3,g5];field_simp [hs.ne'];linear_combination Z q*hl - h4)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨3,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩;exact ⟨1,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![g5 q / s,g3 q / s,(-Z q) / s] i)•(![v 3,v 4,v 1] i)=q := by
       rw [Fin.sum_univ_three];simpa [v] using (hF4_repr q hq).symm
     rw [hrepr] at hcm;simpa using hcm
   · refine ⟨5,?_⟩
     rw [hGeq,hI5]
     refine hG_eq_Fk 5 {1,2,4} (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | exact ⟨hv_memP _ (by simp [v]),by simp [v,g5,hXb,hZb,hXc,hZc,hXe,hZe];try ring⟩) fun q hq => ?_
     obtain ⟨_,_,h2,h3,h4,_⟩ := (hmemP_iff q).mp hq.1
     have h5 : s*X q+l1_*Z q=0 := hq.2
     have hZnp : Z q <= 0 := by
       have hcomb : (s+1)*l1_*(-Z q)=s*g2 q - (s*X q+l1_*Z q) := by dsimp only [g2];ring
       have hpos : 0 < (s+1)*l1_ := mul_pos (by linarith) hl1
       nlinarith only [hcomb,h2,h5,hpos,hs]
     have hcm := (convex_convexHull ℝ (v '' ({1,2,4} : Set (Fin 5)))).sum_mem (t := Finset.univ)
       (w := ![g4 q / s,g3 q / s,(-Z q) / s]) (z := ![v 2,v 4,v 1])
       (fun i _ => by fin_cases i;exact div_nonneg h4 hs.le;exact div_nonneg h3 hs.le;exact div_nonneg (by linarith) hs.le)
       (by rw [Fin.sum_univ_three];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,g3,g4];field_simp [hs.ne'];linear_combination Z q*hl - h5)
       (fun i _ => subset_convexHull ℝ _ (by fin_cases i;exact ⟨2,by simp,rfl⟩;exact ⟨4,by simp,rfl⟩;exact ⟨1,by simp,rfl⟩))
     have hrepr : ∑ i : Fin 3,(![g4 q / s,g3 q / s,(-Z q) / s] i)•(![v 2,v 4,v 1] i)=q := by
       rw [Fin.sum_univ_three];simpa [v] using (hF5_repr q hq).symm
     rw [hrepr] at hcm;simpa using hcm
 exact hfaces2_eq
private lemma bipyramid_edges {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hcoord : ∀ q : E3,q=c+cx (q - c)•(d - c)+cy (q - c)•(e - c)+cz (q - c)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (hXd : cx (d - c)=1) (hYd : cy (d - c)=0) (hZd : cz (d - c)=0)
   (hXe : cx (e - c)=0) (hYe : cy (e - c)=1) (hZe : cz (e - c)=0)
   (hXa : cx (a - c)=l1_) (hYa : cy (a - c)=l2_) (hZa : cz (a - c)=1)
   (hXb : cx (b - c)=l1_) (hYb : cy (b - c)=l2_) (hZb : cz (b - c)=-s) :
   let P : Set E3 := convexHull ℝ ({a,b,c,d,e} : Set E3)
   let p : E3 := c+l1_•(d - c)+l2_•(e - c)
   let X : E3 -> ℝ := fun q => cx (q - c)
   let Y : E3 -> ℝ := fun q => cy (q - c)
   let Z : E3 -> ℝ := fun q => cz (q - c)
   let g0 : E3 -> ℝ := fun q => Y q - l2_*Z q
   let g1 : E3 -> ℝ := fun q => 1 - X q - Y q - l0_*Z q
   let g2 : E3 -> ℝ := fun q => X q - l1_*Z q
   let g3 : E3 -> ℝ := fun q => s*Y q+l2_*Z q
   let g4 : E3 -> ℝ := fun q => s*(1 - X q - Y q)+l0_*Z q
   let g5 : E3 -> ℝ := fun q => s*X q+l1_*Z q
   let F : Fin 6 -> Set E3 := ![{q ∈ P | g0 q=0},{q ∈ P | g1 q=0},{q ∈ P | g2 q=0},
     {q ∈ P | g3 q=0},{q ∈ P | g4 q=0},{q ∈ P | g5 q=0}]
   let E03 : Set E3 := F 0 ∩ F 3
   let E01 : Set E3 := F 0 ∩ F 1
   let E02 : Set E3 := F 0 ∩ F 2
   let E34 : Set E3 := F 3 ∩ F 4
   let E35 : Set E3 := F 3 ∩ F 5
   let U : Set (Set E3) := {E03,E01,E02,E34,E35}
   U ⊆ faces P 1 ∧
   (∀ i j : Fin 6,F i ∩ F j ∈ U ↔
     (i=0 /\ (j=1 \/ j=2 \/ j=3)) \/ (j=0 /\ (i=1 \/ i=2 \/ i=3)) ∨
     (i=3 /\ (j=4 \/ j=5)) \/ (j=3 /\ (i=4 \/ i=5))) ∧
   (∀ z ∈ E03,∃ t : ℝ,z=(1 - t)•c+t•d) ∧
   (∀ z ∈ E01,∃ t : ℝ,z=(1 - t)•a+t•d) ∧
   (∀ z ∈ E02,∃ t : ℝ,z=(1 - t)•a+t•c) ∧
   (∀ z ∈ E34,∃ t : ℝ,z=(1 - t)•b+t•d) ∧
   (∀ z ∈ E35,∃ t : ℝ,z=(1 - t)•b+t•c) := by
 classical
 intro P p X Y Z g0 g1 g2 g3 g4 g5 F E03 E01 E02 E34 E35 U
 have hhrep := bipyramid_hrep hl0 hl1 hl2 hl hs hli hb cx cy cz hcoord hXd hYd hZd hXe hYe hZe hXa hYa hZa hXb hYb hZb
 change (∀ q : E3,q ∈ P ↔ 0 <= g0 q /\ 0 <= g1 q /\ 0 <= g2 q /\ 0 <= g3 q /\ 0 <= g4 q /\ 0 <= g5 q) ∧
   LinearIndependent ℝ ![c - a,d - a,e - a] ∧
   LinearIndependent ℝ ![c - b,d - b,e - b] ∧
   LinearIndependent ℝ ![d - c,a - c] ∧
   LinearIndependent ℝ ![d - c,b - c] ∧
   (∀ k : Fin 6,F k ∈ faces P 2) ∧
   (∀ q ∈ F 0,q=(1 - X q - l0_*Z q - l2_*Z q)•c+(X q - l1_*Z q)•d+Z q•a) ∧
   (∀ q ∈ F 1,q=(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 2,q=(1 - X q - Y q - l0_*Z q)•c+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 3,q=(g4 q / s)•c+(g5 q / s)•d+((-Z q) / s)•b) ∧
   (∀ q ∈ F 4,q=(g5 q / s)•d+(g3 q / s)•e+((-Z q) / s)•b) ∧
   (∀ q ∈ F 5,q=(g4 q / s)•c+(g3 q / s)•e+((-Z q) / s)•b) at hhrep
 obtain ⟨hmemP_iff,hli_a_cde,hli_b_cde,_,_,hF_mem,
   hF0_repr,_,_,hF3_repr,_,_⟩ := hhrep
 change ∀ q : E3,q=c+X q•(d - c)+Y q•(e - c)+Z q•(a - p) at hcoord
 change X d=1 at hXd;change Y d=0 at hYd;change Z d=0 at hZd
 change X e=0 at hXe;change Y e=1 at hYe;change Z e=0 at hZe
 change X a=l1_ at hXa;change Y a=l2_ at hYa;change Z a=1 at hZa
 change X b=l1_ at hXb;change Y b=l2_ at hYb;change Z b=-s at hZb
 have hXc : X c=0 := by simp [X]
 have hYc : Y c=0 := by simp [Y]
 have hZc : Z c=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy+(-l2_)•cz
 let L1 : E3 →L[ℝ] ℝ := (-1 : ℝ)•cx+(-1 : ℝ)•cy+(-l0_)•cz
 let L2 : E3 →L[ℝ] ℝ := cx+(-l1_)•cz
 let L3 : E3 →L[ℝ] ℝ := s•cy+l2_•cz
 let L4 : E3 →L[ℝ] ℝ := (-s)•cx+(-s)•cy+l0_•cz
 let L5 : E3 →L[ℝ] ℝ := s•cx+l1_•cz
 have hg0_eq : ∀ q,g0 q=L0 q+(-L0 c) := fun q => by simp [g0,L0,Y,Z,map_sub];ring
 have hg1_eq : ∀ q,g1 q=L1 q+(1 - L1 c) := fun q => by simp [g1,L1,X,Y,Z,map_sub];ring
 have hg2_eq : ∀ q,g2 q=L2 q+(-L2 c) := fun q => by simp [g2,L2,X,Z,map_sub];ring
 have hg3_eq : ∀ q,g3 q=L3 q+(-L3 c) := fun q => by simp [g3,L3,Y,Z,map_sub];ring
 have hg4_eq : ∀ q,g4 q=L4 q+(s - L4 c) := fun q => by simp [g4,L4,X,Y,Z,map_sub];ring
 have hg5_eq : ∀ q,g5 q=L5 q+(-L5 c) := fun q => by simp [g5,L5,X,Z,map_sub];ring
 have hv_memP : ∀ z ∈ ({a,b,c,d,e} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hca_ne : c ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 0)
 have hda_ne : d ≠ a := sub_ne_zero.mp (hli_a_cde.ne_zero 1)
 have hcb_ne : c ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 0)
 have hdb_ne : d ≠ b := sub_ne_zero.mp (hli_b_cde.ne_zero 1)
 have hdc_ne : d ≠ c := sub_ne_zero.mp (hli.ne_zero 0)
 have hexp_zero : ∀ (L : E3 →L[ℝ] ℝ) (k : ℝ) (q0_ : E3),q0_ ∈ P -> L q0_+k=0 →
     (∀ q ∈ P,0 <= L q+k) -> IsExposed ℝ P {q ∈ P | L q+k=0} := fun L k q0_ hq0P_ hq00 hnn _ => by
   refine ⟨-L,?_⟩;ext q;simp only [Set.mem_ofPred_eq,ContinuousLinearMap.neg_apply]
   constructor
   · rintro ⟨hqP,hq0⟩;exact ⟨hqP,fun y hyP => by linarith [hnn y hyP]⟩
   · rintro ⟨hqP,hmax⟩;exact ⟨hqP,by linarith [hmax q0_ hq0P_,hnn q hqP]⟩
 have hfinrank1 : ∀ {Sset : Set E3} {u0 u1 : E3},u0 ∈ Sset -> u1 ∈ Sset -> u1 ≠ u0 →
     (∀ z ∈ Sset,∃ t : ℝ,z=(1 - t)•u0+t•u1) →
     Module.finrank ℝ (vectorSpan ℝ Sset)=1 := by
   intro Sset u0 u1 hu0 hu1 hu10 hparam
   have hli1 : LinearIndependent ℝ ![u1 - u0] := by
     rw [Fintype.linearIndependent_iff];intro g hg i;rw [Fin.sum_univ_one] at hg;fin_cases i
     exact (smul_eq_zero.mp hg).resolve_right (snz hu10)
   have heq : vectorSpan ℝ Sset=Submodule.span ℝ (Set.range ![u1 - u0]) := by
     apply le_antisymm
     · rw [vectorSpan_def,Submodule.span_le];rintro _ ⟨x,hx,y,hy,rfl⟩
       change x -ᵥ y ∈ _;rw [vsub_eq_sub]
       obtain ⟨tx,rfl⟩ := hparam x hx;obtain ⟨ty,rfl⟩ := hparam y hy
       have : ((1 - tx)•u0+tx•u1) - ((1 - ty)•u0+ty•u1)=(tx - ty)•(u1 - u0) := by module
       rw [this];exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
     · rw [Submodule.span_le];rintro _ ⟨i,rfl⟩;fin_cases i;exact vsub_mem_vectorSpan ℝ hu1 hu0
   rw [heq,finrank_span_eq_card hli1];simp
 have hE03_param : ∀ z ∈ E03,∃ t : ℝ,z=(1 - t)•c+t•d := fun z hz => by
   have h0 : Y z - l2_*Z z=0 := hz.1.2
   have h3 : s*Y z+l2_*Z z=0 := hz.2.2
   have hfac : (s+1)*l2_*Z z=0 := by linear_combination h3 - s*h0
   have hZz : Z z=0 := (mul_eq_zero.mp hfac).resolve_left (mul_pos (by linarith) hl2).ne'
   have hYz : Y z=0 := by rw [hZz,mul_zero,sub_zero] at h0;exact h0
   refine ⟨X z,?_⟩
   conv_lhs => rw [hcoord z]
   rw [hYz,hZz,zero_smul,zero_smul,add_zero,add_zero,sub_smul,one_smul,smul_sub];abel
 have hE01_param : ∀ z ∈ E01,∃ t : ℝ,z=(1 - t)•a+t•d := fun z hz => by
   have h0 : Y z - l2_*Z z=0 := hz.1.2
   have h1 : 1 - X z - Y z - l0_*Z z=0 := hz.2.2
   refine ⟨1 - Z z,?_⟩
   have hF0 := hF0_repr z hz.1
   rw [show 1 - X z - l0_*Z z - l2_*Z z=0 by linarith,zero_smul,zero_add,
     show X z - l1_*Z z=1 - Z z by linear_combination -h0 - h1 - Z z*hl] at hF0
   rw [show 1 - (1 - Z z)=Z z by ring]
   conv_lhs => rw [hF0]
   abel
 have hE02_param : ∀ z ∈ E02,∃ t : ℝ,z=(1 - t)•a+t•c := fun z hz => by
   have h0 : Y z - l2_*Z z=0 := hz.1.2
   have h2 : X z - l1_*Z z=0 := hz.2.2
   refine ⟨1 - Z z,?_⟩
   have hF0 := hF0_repr z hz.1
   rw [show X z - l1_*Z z=0 by linarith,zero_smul,add_zero,
     show 1 - X z - l0_*Z z - l2_*Z z=1 - Z z by linear_combination -h2 - Z z*hl] at hF0
   rw [show 1 - (1 - Z z)=Z z by ring]
   conv_lhs => rw [hF0]
   abel
 have hE34_param : ∀ z ∈ E34,∃ t : ℝ,z=(1 - t)•b+t•d := fun z hz => by
   have h3 : s*Y z+l2_*Z z=0 := hz.1.2
   have h4 : s*(1 - X z - Y z)+l0_*Z z=0 := hz.2.2
   refine ⟨1 - (-Z z) / s,?_⟩
   have hF3 := hF3_repr z hz.1
   have hg40 : g4 z=0 := h4
   have hg5eq : g5 z / s=1 - (-Z z) / s := by dsimp only [g5];field_simp [hs.ne'];linear_combination -h3 - h4+Z z*hl
   rw [hg40,zero_div,zero_smul,zero_add,hg5eq] at hF3
   rw [show 1 - (1 - (-Z z) / s)=(-Z z) / s by ring]
   conv_lhs => rw [hF3]
   abel
 have hE35_param : ∀ z ∈ E35,∃ t : ℝ,z=(1 - t)•b+t•c := fun z hz => by
   have h3 : s*Y z+l2_*Z z=0 := hz.1.2
   have h5 : s*X z+l1_*Z z=0 := hz.2.2
   refine ⟨1 - (-Z z) / s,?_⟩
   have hF3 := hF3_repr z hz.1
   have hg50 : g5 z=0 := h5
   have hg4eq : g4 z / s=1 - (-Z z) / s := by dsimp only [g4];field_simp [hs.ne'];linear_combination -h3 - h5+Z z*hl
   rw [hg50,zero_div,zero_smul,add_zero,hg4eq] at hF3
   rw [show 1 - (1 - (-Z z) / s)=(-Z z) / s by ring]
   conv_lhs => rw [hF3]
   abel
 have hedge_exposed : ∀ (La Lb : E3 →L[ℝ] ℝ) (ka kb : ℝ) (fa fb : E3 -> ℝ) (q0_ : E3),
     (∀ q,fa q=La q+ka) -> (∀ q,fb q=Lb q+kb) →
     (∀ q ∈ P,0 <= fa q) -> (∀ q ∈ P,0 <= fb q) →
     q0_ ∈ P -> fa q0_=0 -> fb q0_=0 →
     IsExposed ℝ P ({q ∈ P | fa q=0} ∩ {q ∈ P | fb q=0}) := by
   intro La Lb ka kb fa fb q0_ hfa hfb hnn_a hnn_b hq0P hq0a hq0b
   have heq : {q ∈ P | fa q=0} ∩ {q ∈ P | fb q=0}={q ∈ P | (La+Lb) q+(ka+kb)=0} := by
     ext q;simp only [Set.mem_inter_iff,Set.mem_setOf_eq,ContinuousLinearMap.add_apply]
     constructor
     · rintro ⟨⟨hqP,h1⟩,⟨_,h2⟩⟩;exact ⟨hqP,by linarith [hfa q,hfb q]⟩
     · rintro ⟨hqP,hsum⟩
       have ha' := hnn_a q hqP;have hb' := hnn_b q hqP
       exact ⟨⟨hqP,by linarith [hfa q,hfb q]⟩,⟨hqP,by linarith [hfa q,hfb q]⟩⟩
   rw [heq]
   exact hexp_zero (La+Lb) (ka+kb) q0_ hq0P (by simp;linarith [hfa q0_,hfb q0_])
     (fun q hq => by simp;linarith [hfa q,hfb q,hnn_a q hq,hnn_b q hq])
 have hE03_mem : E03 ∈ faces P 1 :=
   ⟨hedge_exposed L0 L3 (-L0 c) (-L3 c) g0 g3 c hg0_eq hg3_eq
     (fun q hq => ((hmemP_iff q).mp hq).1) (fun q hq => ((hmemP_iff q).mp hq).2.2.2.1)
     (hv_memP _ (by simp)) (by simp [g0,hYc,hZc]) (by simp [g3,hYc,hZc]),
    ⟨c,⟨hv_memP _ (by simp),by simp [g0,hYc,hZc]⟩,⟨hv_memP _ (by simp),by simp [g3,hYc,hZc]⟩⟩,
    hfinrank1 ⟨⟨hv_memP _ (by simp),by simp [g0,hYc,hZc]⟩,⟨hv_memP _ (by simp),by simp [g3,hYc,hZc]⟩⟩
      ⟨⟨hv_memP _ (by simp),by simp [g0,hYd,hZd]⟩,⟨hv_memP _ (by simp),by simp [g3,hYd,hZd]⟩⟩ hdc_ne hE03_param⟩
 have hE01_mem : E01 ∈ faces P 1 :=
   ⟨hedge_exposed L0 L1 (-L0 c) (1 - L1 c) g0 g1 d hg0_eq hg1_eq
     (fun q hq => ((hmemP_iff q).mp hq).1) (fun q hq => ((hmemP_iff q).mp hq).2.1)
     (hv_memP _ (by simp)) (by simp [g0,hYd,hZd]) (by simp [g1,hXd,hYd,hZd]),
    ⟨a,⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩,⟨hv_memP _ (by simp),by simp [g1,hXa,hYa,hZa];linarith⟩⟩,
    hfinrank1 ⟨⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩,⟨hv_memP _ (by simp),by simp [g1,hXa,hYa,hZa];linarith⟩⟩
      ⟨⟨hv_memP _ (by simp),by simp [g0,hYd,hZd]⟩,⟨hv_memP _ (by simp),by simp [g1,hXd,hYd,hZd]⟩⟩ hda_ne hE01_param⟩
 have hE02_mem : E02 ∈ faces P 1 :=
   ⟨hedge_exposed L0 L2 (-L0 c) (-L2 c) g0 g2 c hg0_eq hg2_eq
     (fun q hq => ((hmemP_iff q).mp hq).1) (fun q hq => ((hmemP_iff q).mp hq).2.2.1)
     (hv_memP _ (by simp)) (by simp [g0,hYc,hZc]) (by simp [g2,hXc,hZc]),
    ⟨a,⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩,⟨hv_memP _ (by simp),by simp [g2,hXa,hZa]⟩⟩,
    hfinrank1 ⟨⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩,⟨hv_memP _ (by simp),by simp [g2,hXa,hZa]⟩⟩
      ⟨⟨hv_memP _ (by simp),by simp [g0,hYc,hZc]⟩,⟨hv_memP _ (by simp),by simp [g2,hXc,hZc]⟩⟩ hca_ne hE02_param⟩
 have hE34_mem : E34 ∈ faces P 1 :=
   ⟨hedge_exposed L3 L4 (-L3 c) (s - L4 c) g3 g4 d hg3_eq hg4_eq
     (fun q hq => ((hmemP_iff q).mp hq).2.2.2.1) (fun q hq => ((hmemP_iff q).mp hq).2.2.2.2.1)
     (hv_memP _ (by simp)) (by simp [g3,hYd,hZd]) (by simp [g4,hXd,hYd,hZd]),
    ⟨b,⟨hv_memP _ (by simp),by simp [g3,hYb,hZb];ring⟩,⟨hv_memP _ (by simp),by dsimp only [g4];rw [hXb,hYb,hZb];linear_combination -s*hl⟩⟩,
    hfinrank1 ⟨⟨hv_memP _ (by simp),by simp [g3,hYb,hZb];ring⟩,⟨hv_memP _ (by simp),by dsimp only [g4];rw [hXb,hYb,hZb];linear_combination -s*hl⟩⟩
      ⟨⟨hv_memP _ (by simp),by simp [g3,hYd,hZd]⟩,⟨hv_memP _ (by simp),by simp [g4,hXd,hYd,hZd]⟩⟩ hdb_ne hE34_param⟩
 have hE35_mem : E35 ∈ faces P 1 :=
   ⟨hedge_exposed L3 L5 (-L3 c) (-L5 c) g3 g5 c hg3_eq hg5_eq
     (fun q hq => ((hmemP_iff q).mp hq).2.2.2.1) (fun q hq => ((hmemP_iff q).mp hq).2.2.2.2.2)
     (hv_memP _ (by simp)) (by simp [g3,hYc,hZc]) (by simp [g5,hXc,hZc]),
    ⟨b,⟨hv_memP _ (by simp),by simp [g3,hYb,hZb];ring⟩,⟨hv_memP _ (by simp),by simp [g5,hXb,hZb];ring⟩⟩,
    hfinrank1 ⟨⟨hv_memP _ (by simp),by simp [g3,hYb,hZb];ring⟩,⟨hv_memP _ (by simp),by simp [g5,hXb,hZb];ring⟩⟩
      ⟨⟨hv_memP _ (by simp),by simp [g3,hYc,hZc]⟩,⟨hv_memP _ (by simp),by simp [g5,hXc,hZc]⟩⟩ hcb_ne hE35_param⟩
 have hU_sub : U ⊆ faces P 1 := by
   rintro _ (rfl | rfl | rfl | rfl | rfl)
   exacts [hE03_mem,hE01_mem,hE02_mem,hE34_mem,hE35_mem]
 have he_not_U : ∀ S' ∈ U,e ∉ S' := by
   rintro S' (rfl | rfl | rfl | rfl | rfl) he
   · have := he.1.2;simp [g0,hYe,hZe] at this
   · have := he.1.2;simp [g0,hYe,hZe] at this
   · have := he.1.2;simp [g0,hYe,hZe] at this
   · have := he.1.2;simp [g3,hYe,hZe] at this;linarith
   · have := he.1.2;simp [g3,hYe,hZe] at this;linarith
 have hmemU_iff : ∀ i j : Fin 6,F i ∩ F j ∈ U ↔
     (i=0 /\ (j=1 \/ j=2 \/ j=3)) \/ (j=0 /\ (i=1 \/ i=2 \/ i=3)) ∨
     (i=3 /\ (j=4 \/ j=5)) \/ (j=3 /\ (i=4 \/ i=5)) := by
   intro i j
   have he_in : ∀ k : Fin 6,(k=1 \/ k=2 \/ k=4 \/ k=5) -> e ∈ F k := fun k hk => by
     rcases hk with rfl | rfl | rfl | rfl
     · exact ⟨hv_memP _ (by simp),by simp [g1,hXe,hYe,hZe]⟩
     · exact ⟨hv_memP _ (by simp),by simp [g2,hXe,hZe]⟩
     · exact ⟨hv_memP _ (by simp),by simp [g4,hXe,hYe,hZe]⟩
     · exact ⟨hv_memP _ (by simp),by simp [g5,hXe,hZe]⟩
   have hnot_diag : ∀ k : Fin 6,F k ∩ F k ∉ U := fun k hm => by
     rw [Set.inter_self] at hm;have h1 := (hU_sub hm).2.2;have h2 := (hF_mem k).2.2;omega
   have hnot_04 : F 0 ∩ F 4 ∉ U := fun hm => by
     have hsub_d : F 0 ∩ F 4 ⊆ {d} := fun q hq => by
       have h0 : Y q - l2_*Z q=0 := hq.1.2
       have h4 : s*(1 - X q - Y q)+l0_*Z q=0 := hq.2.2
       obtain ⟨_,h1,_,h3,_,_⟩ := (hmemP_iff q).mp hq.1.1
       have hZnn : 0 <= Z q := by
         have hcomb : (s+1)*l2_*Z q=g3 q - s*(Y q - l2_*Z q) := by dsimp only [g3];ring
         rw [h0,mul_zero,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
         exact nonneg_of_mul_nonneg_right (by linarith) hpos
       have hZnp : Z q <= 0 := by
         have hcomb : (s+1)*l0_*(-Z q)=s*g1 q - (s*(1 - X q - Y q)+l0_*Z q) := by dsimp only [g1];ring
         rw [h4,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l0_ := mul_pos (by linarith) hl0
         nlinarith only [hcomb,h1,hpos,hs]
       have hZz : Z q=0 := le_antisymm hZnp hZnn
       have hYz : Y q=0 := by rw [hZz,mul_zero,sub_zero] at h0;exact h0
       have hXz : X q=1 := by rw [hYz,hZz] at h4;nlinarith only [h4,hs]
       have hq' := hcoord q;rw [hXz,hYz,hZz,one_smul,zero_smul,zero_smul,add_zero,add_zero] at hq'
       simp only [Set.mem_singleton_iff];rw [hq'];abel
     have hdim0 : Module.finrank ℝ (vectorSpan ℝ (F 0 ∩ F 4))=0 := by
       have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub_d)
       rw [vectorSpan_singleton,finrank_bot] at hle;exact Nat.eq_zero_of_le_zero hle
     have hdim1 := (hU_sub hm).2.2;omega
   have hnot_05 : F 0 ∩ F 5 ∉ U := fun hm => by
     have hsub_c : F 0 ∩ F 5 ⊆ {c} := fun q hq => by
       have h0 : Y q - l2_*Z q=0 := hq.1.2
       have h5 : s*X q+l1_*Z q=0 := hq.2.2
       obtain ⟨_,_,h2,h3,_,_⟩ := (hmemP_iff q).mp hq.1.1
       have hZnn : 0 <= Z q := by
         have hcomb : (s+1)*l2_*Z q=g3 q - s*(Y q - l2_*Z q) := by dsimp only [g3];ring
         rw [h0,mul_zero,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
         exact nonneg_of_mul_nonneg_right (by linarith) hpos
       have hZnp : Z q <= 0 := by
         have hcomb : (s+1)*l1_*(-Z q)=s*g2 q - (s*X q+l1_*Z q) := by dsimp only [g2];ring
         rw [h5,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l1_ := mul_pos (by linarith) hl1
         nlinarith only [hcomb,h2,hpos,hs]
       have hZz : Z q=0 := le_antisymm hZnp hZnn
       have hYz : Y q=0 := by rw [hZz,mul_zero,sub_zero] at h0;exact h0
       have hXz : X q=0 := by rw [hZz] at h5;nlinarith only [h5,hs]
       have hq' := hcoord q;rw [hXz,hYz,hZz,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero] at hq'
       exact hq'
     have hdim0 : Module.finrank ℝ (vectorSpan ℝ (F 0 ∩ F 5))=0 := by
       have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub_c)
       rw [vectorSpan_singleton,finrank_bot] at hle;exact Nat.eq_zero_of_le_zero hle
     have hdim1 := (hU_sub hm).2.2;omega
   have hnot_31 : F 3 ∩ F 1 ∉ U := fun hm => by
     have hsub_d : F 3 ∩ F 1 ⊆ {d} := fun q hq => by
       have h3 : s*Y q+l2_*Z q=0 := hq.1.2
       have h1 : 1 - X q - Y q - l0_*Z q=0 := hq.2.2
       obtain ⟨h0,_,_,_,h4,_⟩ := (hmemP_iff q).mp hq.1.1
       have hZnn : 0 <= Z q := by
         have hcomb : (s+1)*l0_*Z q=g4 q - s*(1 - X q - Y q - l0_*Z q) := by dsimp only [g4];ring
         rw [h1,mul_zero,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l0_ := mul_pos (by linarith) hl0
         exact nonneg_of_mul_nonneg_right (by linarith) hpos
       have hZnp : Z q <= 0 := by
         have hcomb : (s+1)*l2_*(-Z q)=s*g0 q - (s*Y q+l2_*Z q) := by dsimp only [g0];ring
         rw [h3,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
         nlinarith only [hcomb,h0,hpos,hs]
       have hZz : Z q=0 := le_antisymm hZnp hZnn
       have hYz : Y q=0 := by rw [hZz] at h3;nlinarith only [h3,hs]
       have hXz : X q=1 := by rw [hYz,hZz] at h1;linarith
       have hq' := hcoord q;rw [hXz,hYz,hZz,one_smul,zero_smul,zero_smul,add_zero,add_zero] at hq'
       simp only [Set.mem_singleton_iff];rw [hq'];abel
     have hdim0 : Module.finrank ℝ (vectorSpan ℝ (F 3 ∩ F 1))=0 := by
       have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub_d)
       rw [vectorSpan_singleton,finrank_bot] at hle;exact Nat.eq_zero_of_le_zero hle
     have hdim1 := (hU_sub hm).2.2;omega
   have hnot_32 : F 3 ∩ F 2 ∉ U := fun hm => by
     have hsub_c : F 3 ∩ F 2 ⊆ {c} := fun q hq => by
       have h3 : s*Y q+l2_*Z q=0 := hq.1.2
       have h2 : X q - l1_*Z q=0 := hq.2.2
       obtain ⟨h0,_,_,_,_,h5⟩ := (hmemP_iff q).mp hq.1.1
       have hZnn : 0 <= Z q := by
         have hcomb : (s+1)*l1_*Z q=g5 q - s*(X q - l1_*Z q) := by dsimp only [g5];ring
         rw [h2,mul_zero,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l1_ := mul_pos (by linarith) hl1
         exact nonneg_of_mul_nonneg_right (by linarith) hpos
       have hZnp : Z q <= 0 := by
         have hcomb : (s+1)*l2_*(-Z q)=s*g0 q - (s*Y q+l2_*Z q) := by dsimp only [g0];ring
         rw [h3,sub_zero] at hcomb
         have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
         nlinarith only [hcomb,h0,hpos,hs]
       have hZz : Z q=0 := le_antisymm hZnp hZnn
       have hYz : Y q=0 := by rw [hZz] at h3;nlinarith only [h3,hs]
       have hXz : X q=0 := by rw [hZz] at h2;linarith
       have hq' := hcoord q;rw [hXz,hYz,hZz,zero_smul,zero_smul,zero_smul,add_zero,add_zero,add_zero] at hq'
       exact hq'
     have hdim0 : Module.finrank ℝ (vectorSpan ℝ (F 3 ∩ F 2))=0 := by
       have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hsub_c)
       rw [vectorSpan_singleton,finrank_bot] at hle;exact Nat.eq_zero_of_le_zero hle
     have hdim1 := (hU_sub hm).2.2;omega
   have hfin6 : ∀ k : Fin 6,k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5 := fun k => by fin_cases k <;> simp
   have hE03_in : F 0 ∩ F 3 ∈ U := Or.inl rfl
   have hE01_in : F 0 ∩ F 1 ∈ U := Or.inr (Or.inl rfl)
   have hE02_in : F 0 ∩ F 2 ∈ U := Or.inr (Or.inr (Or.inl rfl))
   have hE34_in : F 3 ∩ F 4 ∈ U := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
   have hE35_in : F 3 ∩ F 5 ∈ U := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
   rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl
   · exact ⟨fun h => absurd h (hnot_diag _),fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => hE01_in⟩
   · exact ⟨fun _ => by decide,fun _ => hE02_in⟩
   · exact ⟨fun _ => by decide,fun _ => hE03_in⟩
   · exact ⟨fun h => absurd h hnot_04,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd h hnot_05,fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => by rw [Set.inter_comm];exact hE01_in⟩
   · exact ⟨fun h => absurd h (hnot_diag _),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd (Set.inter_comm (F 1) (F 3) ▸ h) hnot_31,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => by rw [Set.inter_comm];exact hE02_in⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd h (hnot_diag _),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd (Set.inter_comm (F 2) (F 3) ▸ h) hnot_32,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => by rw [Set.inter_comm];exact hE03_in⟩
   · exact ⟨fun h => absurd h hnot_31,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd h hnot_32,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd h (hnot_diag _),fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => hE34_in⟩
   · exact ⟨fun _ => by decide,fun _ => hE35_in⟩
   · exact ⟨fun h => absurd (Set.inter_comm (F 4) (F 0) ▸ h) hnot_04,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => by rw [Set.inter_comm];exact hE34_in⟩
   · exact ⟨fun h => absurd h (hnot_diag _),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd (Set.inter_comm (F 5) (F 0) ▸ h) hnot_05,fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun _ => by decide,fun _ => by rw [Set.inter_comm];exact hE35_in⟩
   · exact ⟨fun h => absurd ⟨he_in _ (by decide),he_in _ (by decide)⟩ (he_not_U _ h),fun h => absurd h (by decide)⟩
   · exact ⟨fun h => absurd h (hnot_diag _),fun h => absurd h (by decide)⟩
 exact ⟨hU_sub,hmemU_iff,hE03_param,hE01_param,hE02_param,hE34_param,hE35_param⟩
private lemma bipyramid_int_coords {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (cx cy cz : E3 →L[ℝ] ℝ)
   (hXd : cx (d - c)=1) (hYd : cy (d - c)=0) (hZd : cz (d - c)=0)
   (hXe : cx (e - c)=0) (hYe : cy (e - c)=1) (hZe : cz (e - c)=0)
   (hXa : cx (a - c)=l1_) (hYa : cy (a - c)=l2_) (hZa : cz (a - c)=1)
   (hXb : cx (b - c)=l1_) (hYb : cy (b - c)=l2_) (hZb : cz (b - c)=-s)
   (hmemP_iff : ∀ q : E3,q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) ↔
     0 <= cy (q - c) - l2_*cz (q - c) ∧
     0 <= 1 - cx (q - c) - cy (q - c) - l0_*cz (q - c) ∧
     0 <= cx (q - c) - l1_*cz (q - c) ∧
     0 <= s*cy (q - c)+l2_*cz (q - c) ∧
     0 <= s*(1 - cx (q - c) - cy (q - c))+l0_*cz (q - c) ∧
     0 <= s*cx (q - c)+l1_*cz (q - c))
   (hF0_repr : ∀ q ∈ ({q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) | cy (q - c) - l2_*cz (q - c)=0} : Set E3),
     q=(1 - cx (q - c) - l0_*cz (q - c) - l2_*cz (q - c))•c+(cx (q - c) - l1_*cz (q - c))•d+cz (q - c)•a)
   (hF1_repr : ∀ q ∈ ({q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) | 1 - cx (q - c) - cy (q - c) - l0_*cz (q - c)=0} : Set E3),
     q=(cx (q - c) - l1_*cz (q - c))•d+(cy (q - c) - l2_*cz (q - c))•e+cz (q - c)•a)
   (hF2_repr : ∀ q ∈ ({q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) | cx (q - c) - l1_*cz (q - c)=0} : Set E3),
     q=(1 - cx (q - c) - cy (q - c) - l0_*cz (q - c))•c+(cy (q - c) - l2_*cz (q - c))•e+cz (q - c)•a)
   (hF3_repr : ∀ q ∈ ({q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) | s*cy (q - c)+l2_*cz (q - c)=0} : Set E3),
     q=((s*(1 - cx (q - c) - cy (q - c))+l0_*cz (q - c)) / s)•c+((s*cx (q - c)+l1_*cz (q - c)) / s)•d+((-cz (q - c)) / s)•b)
   (hF4_repr : ∀ q ∈ ({q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) | s*(1 - cx (q - c) - cy (q - c))+l0_*cz (q - c)=0} : Set E3),
     q=((s*cx (q - c)+l1_*cz (q - c)) / s)•d+((s*cy (q - c)+l2_*cz (q - c)) / s)•e+((-cz (q - c)) / s)•b)
   (hF5_repr : ∀ q ∈ ({q ∈ convexHull ℝ ({a,b,c,d,e} : Set E3) | s*cx (q - c)+l1_*cz (q - c)=0} : Set E3),
     q=((s*(1 - cx (q - c) - cy (q - c))+l0_*cz (q - c)) / s)•c+((s*cy (q - c)+l2_*cz (q - c)) / s)•e+((-cz (q - c)) / s)•b)
   (φ0 φ1 φ2 φ3 φ4 φ5 : E3 -> E2) (q0 q1 pa pb : E2)
   (hpa : φ0 a=pa) (hpb : φ3 b=pb)
   (hφ0_c : φ0 c=q0) (hφ0_d : φ0 d=q1)
   (hφ0_aff : ∀ r t u : ℝ,r+t+u=1 -> φ0 (r•c+t•d+u•a)=r•φ0 c+t•φ0 d+u•φ0 a)
   (hφ1_a : φ1 a=pa) (hφ1_d : φ1 d=q1)
   (hφ1_aff : ∀ r t u : ℝ,r+t+u=1 -> φ1 (r•a+t•d+u•e)=r•φ1 a+t•φ1 d+u•φ1 e)
   (hφ2_a : φ2 a=pa) (hφ2_c : φ2 c=q0)
   (hφ2_aff : ∀ r t u : ℝ,r+t+u=1 -> φ2 (r•a+t•c+u•e)=r•φ2 a+t•φ2 c+u•φ2 e)
   (hφ3_c : φ3 c=q0) (hφ3_d : φ3 d=q1)
   (hφ3_aff : ∀ r t u : ℝ,r+t+u=1 -> φ3 (r•c+t•d+u•b)=r•φ3 c+t•φ3 d+u•φ3 b)
   (hφ4_b : φ4 b=pb) (hφ4_d : φ4 d=q1)
   (hφ4_aff : ∀ r t u : ℝ,r+t+u=1 -> φ4 (r•b+t•d+u•e)=r•φ4 b+t•φ4 d+u•φ4 e)
   (hφ5_b : φ5 b=pb) (hφ5_c : φ5 c=q0)
   (hφ5_aff : ∀ r t u : ℝ,r+t+u=1 -> φ5 (r•b+t•c+u•e)=r•φ5 b+t•φ5 c+u•φ5 e) :
   let P : Set E3 := convexHull ℝ ({a,b,c,d,e} : Set E3)
   let X : E3 -> ℝ := fun q => cx (q - c)
   let Y : E3 -> ℝ := fun q => cy (q - c)
   let Z : E3 -> ℝ := fun q => cz (q - c)
   let g0 : E3 -> ℝ := fun q => Y q - l2_*Z q
   let g1 : E3 -> ℝ := fun q => 1 - X q - Y q - l0_*Z q
   let g2 : E3 -> ℝ := fun q => X q - l1_*Z q
   let g3 : E3 -> ℝ := fun q => s*Y q+l2_*Z q
   let g4 : E3 -> ℝ := fun q => s*(1 - X q - Y q)+l0_*Z q
   let g5 : E3 -> ℝ := fun q => s*X q+l1_*Z q
   let F : Fin 6 -> Set E3 := ![{q ∈ P | g0 q=0},{q ∈ P | g1 q=0},{q ∈ P | g2 q=0},
     {q ∈ P | g3 q=0},{q ∈ P | g4 q=0},{q ∈ P | g5 q=0}]
   (∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pa) ∧
   (∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q1+r2_•φ1 e) ∧
   (∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q0+r2_•φ2 e) ∧
   (∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pb) ∧
   (∀ y ∈ φ4 '' intrinsicInterior ℝ (F 4),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q1+r2_•φ4 e) ∧
   (∀ y ∈ φ5 '' intrinsicInterior ℝ (F 5),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q0+r2_•φ5 e) := by
 intro P X Y Z g0 g1 g2 g3 g4 g5 F
 change X d=1 at hXd;change Y d=0 at hYd;change Z d=0 at hZd
 change X e=0 at hXe;change Y e=1 at hYe;change Z e=0 at hZe
 change X a=l1_ at hXa;change Y a=l2_ at hYa;change Z a=1 at hZa
 change X b=l1_ at hXb;change Y b=l2_ at hYb;change Z b=-s at hZb
 change ∀ q : E3,q ∈ P ↔ 0 <= g0 q /\ 0 <= g1 q /\ 0 <= g2 q /\ 0 <= g3 q /\ 0 <= g4 q /\ 0 <= g5 q at hmemP_iff
 change ∀ q ∈ F 0,q=(1 - X q - l0_*Z q - l2_*Z q)•c+(X q - l1_*Z q)•d+Z q•a at hF0_repr
 change ∀ q ∈ F 1,q=(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e+Z q•a at hF1_repr
 change ∀ q ∈ F 2,q=(1 - X q - Y q - l0_*Z q)•c+(Y q - l2_*Z q)•e+Z q•a at hF2_repr
 change ∀ q ∈ F 3,q=(g4 q / s)•c+(g5 q / s)•d+((-Z q) / s)•b at hF3_repr
 change ∀ q ∈ F 4,q=(g5 q / s)•d+(g3 q / s)•e+((-Z q) / s)•b at hF4_repr
 change ∀ q ∈ F 5,q=(g4 q / s)•c+(g3 q / s)•e+((-Z q) / s)•b at hF5_repr
 have hXc : X c=0 := by simp [X]
 have hYc : Y c=0 := by simp [Y]
 have hZc : Z c=0 := by simp [Z]
 let L0 : E3 →L[ℝ] ℝ := cy+(-l2_)•cz
 let L1 : E3 →L[ℝ] ℝ := (-1 : ℝ)•cx+(-1 : ℝ)•cy+(-l0_)•cz
 let L2 : E3 →L[ℝ] ℝ := cx+(-l1_)•cz
 let L3 : E3 →L[ℝ] ℝ := s•cy+l2_•cz
 let L4 : E3 →L[ℝ] ℝ := (-s)•cx+(-s)•cy+l0_•cz
 let L5 : E3 →L[ℝ] ℝ := s•cx+l1_•cz
 have hg0_eq : ∀ q,g0 q=L0 q+(-L0 c) := fun q => by simp [g0,L0,Y,Z,map_sub];ring
 have hg1_eq : ∀ q,g1 q=L1 q+(1 - L1 c) := fun q => by simp [g1,L1,X,Y,Z,map_sub];ring
 have hg2_eq : ∀ q,g2 q=L2 q+(-L2 c) := fun q => by simp [g2,L2,X,Z,map_sub];ring
 have hg3_eq : ∀ q,g3 q=L3 q+(-L3 c) := fun q => by simp [g3,L3,Y,Z,map_sub];ring
 have hg4_eq : ∀ q,g4 q=L4 q+(s - L4 c) := fun q => by simp [g4,L4,X,Y,Z,map_sub];ring
 have hg5_eq : ∀ q,g5 q=L5 q+(-L5 c) := fun q => by simp [g5,L5,X,Z,map_sub];ring
 have hv_memP : ∀ z ∈ ({a,b,c,d,e} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 let e1 := φ1 e;let e2 := φ2 e;let e3 := φ4 e;let e4 := φ5 e
 have hint_F0 : ∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),
     ∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pa := by
   rintro y ⟨x,hx,rfl⟩
   have hcF : c ∈ F 0 := ⟨hv_memP _ (by simp),by simp [g0,hYc,hZc]⟩
   have hdF : d ∈ F 0 := ⟨hv_memP _ (by simp),by simp [g0,hYd,hZd]⟩
   have haF : a ∈ F 0 := ⟨hv_memP _ (by simp),by simp [g0,hYa,hZa]⟩
   have h0 : Y x=l2_*Z x := by have := (intrinsicInterior_subset hx).2;dsimp only [g0] at this;linarith
   have h1 : 0 < g1 x := by
     rw [hg1_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L1 (1 - L1 c)
       (fun z hz => by rw [← hg1_eq];exact ((hmemP_iff z).mp hz.1).2.1) hx hcF hdF
       (by rw [map_sub];have e1 := hg1_eq c;have e2 := hg1_eq d;simp [g1,hXc,hYc,hZc,hXd,hYd,hZd] at e1 e2;linarith)
   have h2 : 0 < g2 x := by
     rw [hg2_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L2 (-L2 c)
       (fun z hz => by rw [← hg2_eq];exact ((hmemP_iff z).mp hz.1).2.2.1) hx hdF hcF
       (by rw [map_sub];have e1 := hg2_eq c;have e2 := hg2_eq d;simp [g2,hXc,hZc,hXd,hZd] at e1 e2;linarith)
   have h3 : 0 < g3 x := by
     rw [hg3_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L3 (-L3 c)
       (fun z hz => by rw [← hg3_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.1) hx haF hcF
       (by rw [map_sub];have e1 := hg3_eq c;have e2 := hg3_eq a;simp [g3,hYc,hZc,hYa,hZa] at e1 e2;nlinarith only [e1,e2,hl2,hs])
   have hZpos : 0 < Z x := by
     dsimp only [g3] at h3;rw [h0] at h3
     have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
     nlinarith only [h3,hpos]
   refine ⟨1 - X x - l0_*Z x - l2_*Z x,X x - l1_*Z x,Z x,by dsimp only [g1] at h1;linarith,h2,hZpos,by linear_combination -Z x*hl,?_⟩
   conv_lhs => rw [hF0_repr x (intrinsicInterior_subset hx)]
   rw [hφ0_aff _ _ _ (by linear_combination -Z x*hl),hφ0_c,hφ0_d,hpa]
 have hint_F1 : ∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),
     ∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q1+r2_•e1 := by
   rintro y ⟨x,hx,rfl⟩
   have haF : a ∈ F 1 := ⟨hv_memP _ (by simp),by simp [g1,hXa,hYa,hZa];linarith⟩
   have hdF : d ∈ F 1 := ⟨hv_memP _ (by simp),by simp [g1,hXd,hYd,hZd]⟩
   have heF : e ∈ F 1 := ⟨hv_memP _ (by simp),by simp [g1,hXe,hYe,hZe]⟩
   have h1 : 1 - X x - Y x=l0_*Z x := by have := (intrinsicInterior_subset hx).2;dsimp only [g1] at this;linarith
   have h0 : 0 < g0 x := by
     rw [hg0_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L0 (-L0 c)
       (fun z hz => by rw [← hg0_eq];exact ((hmemP_iff z).mp hz.1).1) hx heF hdF
       (by rw [map_sub];have e1 := hg0_eq d;have e2 := hg0_eq e;simp [g0,hYd,hZd,hYe,hZe] at e1 e2;linarith)
   have h2 : 0 < g2 x := by
     rw [hg2_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L2 (-L2 c)
       (fun z hz => by rw [← hg2_eq];exact ((hmemP_iff z).mp hz.1).2.2.1) hx hdF heF
       (by rw [map_sub];have e1 := hg2_eq d;have e2 := hg2_eq e;simp [g2,hXd,hZd,hXe,hZe] at e1 e2;linarith)
   have h4 : 0 < g4 x := by
     rw [hg4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (s - L4 c)
       (fun z hz => by rw [← hg4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2.1) hx haF hdF
       (by rw [map_sub];have e1 := hg4_eq d;have e2 := hg4_eq a;simp [g4,hXd,hYd,hZd,hXa,hYa,hZa] at e1 e2;nlinarith only [e1,e2,hl0,hl1,hl2,hl,hs])
   have hZpos : 0 < Z x := by
     dsimp only [g4] at h4;rw [h1] at h4
     have hpos : 0 < (s+1)*l0_ := mul_pos (by linarith) hl0
     nlinarith only [h4,hpos]
   refine ⟨Z x,X x - l1_*Z x,Y x - l2_*Z x,hZpos,h2,h0,by linear_combination -h1 - Z x*hl,?_⟩
   have hx_eq : x=Z x•a+(X x - l1_*Z x)•d+(Y x - l2_*Z x)•e := by
     conv_lhs => rw [hF1_repr x (intrinsicInterior_subset hx)]
     abel
   conv_lhs => rw [hx_eq]
   rw [hφ1_aff _ _ _ (by linear_combination -h1 - Z x*hl),hφ1_a,hφ1_d]
 have hint_F2 : ∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),
     ∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q0+r2_•e2 := by
   rintro y ⟨x,hx,rfl⟩
   have haF : a ∈ F 2 := ⟨hv_memP _ (by simp),by simp [g2,hXa,hZa]⟩
   have hcF : c ∈ F 2 := ⟨hv_memP _ (by simp),by simp [g2,hXc,hZc]⟩
   have heF : e ∈ F 2 := ⟨hv_memP _ (by simp),by simp [g2,hXe,hZe]⟩
   have h2 : X x=l1_*Z x := by have := (intrinsicInterior_subset hx).2;dsimp only [g2] at this;linarith
   have h0 : 0 < g0 x := by
     rw [hg0_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L0 (-L0 c)
       (fun z hz => by rw [← hg0_eq];exact ((hmemP_iff z).mp hz.1).1) hx heF hcF
       (by rw [map_sub];have e1 := hg0_eq c;have e2 := hg0_eq e;simp [g0,hYc,hZc,hYe,hZe] at e1 e2;linarith)
   have h1 : 0 < g1 x := by
     rw [hg1_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L1 (1 - L1 c)
       (fun z hz => by rw [← hg1_eq];exact ((hmemP_iff z).mp hz.1).2.1) hx hcF heF
       (by rw [map_sub];have e1 := hg1_eq c;have e2 := hg1_eq e;simp [g1,hXc,hYc,hZc,hXe,hYe,hZe] at e1 e2;linarith)
   have h5 : 0 < g5 x := by
     rw [hg5_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L5 (-L5 c)
       (fun z hz => by rw [← hg5_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2.2) hx haF hcF
       (by rw [map_sub];have e1 := hg5_eq c;have e2 := hg5_eq a;simp [g5,hXc,hZc,hXa,hZa] at e1 e2;nlinarith only [e1,e2,hl1,hs])
   have hZpos : 0 < Z x := by
     dsimp only [g5] at h5;rw [h2] at h5
     have hpos : 0 < (s+1)*l1_ := mul_pos (by linarith) hl1
     nlinarith only [h5,hpos]
   refine ⟨Z x,1 - X x - Y x - l0_*Z x,Y x - l2_*Z x,hZpos,h1,h0,by linear_combination -h2 - Z x*hl,?_⟩
   have hx_eq : x=Z x•a+(1 - X x - Y x - l0_*Z x)•c+(Y x - l2_*Z x)•e := by
     conv_lhs => rw [hF2_repr x (intrinsicInterior_subset hx)]
     abel
   conv_lhs => rw [hx_eq]
   rw [hφ2_aff _ _ _ (by linear_combination -h2 - Z x*hl),hφ2_a,hφ2_c]
 have hint_F3 : ∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),
     ∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pb := by
   rintro y ⟨x,hx,rfl⟩
   have hcF : c ∈ F 3 := ⟨hv_memP _ (by simp),by simp [g3,hYc,hZc]⟩
   have hdF : d ∈ F 3 := ⟨hv_memP _ (by simp),by simp [g3,hYd,hZd]⟩
   have hbF : b ∈ F 3 := ⟨hv_memP _ (by simp),by simp [g3,hYb,hZb];ring⟩
   have h3 : s*Y x+l2_*Z x=0 := (intrinsicInterior_subset hx).2
   have h0 : 0 < g0 x := by
     rw [hg0_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L0 (-L0 c)
       (fun z hz => by rw [← hg0_eq];exact ((hmemP_iff z).mp hz.1).1) hx hbF hcF
       (by rw [map_sub];have e1 := hg0_eq c;have e2 := hg0_eq b;simp [g0,hYc,hZc,hYb,hZb] at e1 e2;nlinarith only [e1,e2,hl2,hs])
   have h4 : 0 < g4 x := by
     rw [hg4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (s - L4 c)
       (fun z hz => by rw [← hg4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2.1) hx hcF hdF
       (by rw [map_sub];have e1 := hg4_eq c;have e2 := hg4_eq d;simp [g4,hXc,hYc,hZc,hXd,hYd,hZd] at e1 e2;linarith)
   have h5 : 0 < g5 x := by
     rw [hg5_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L5 (-L5 c)
       (fun z hz => by rw [← hg5_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2.2) hx hdF hcF
       (by rw [map_sub];have e1 := hg5_eq c;have e2 := hg5_eq d;simp [g5,hXc,hZc,hXd,hZd] at e1 e2;linarith)
   have hZneg : 0 < -Z x := by
     have hcomb : (s+1)*l2_*(-Z x)=s*g0 x - (s*Y x+l2_*Z x) := by dsimp only [g0];ring
     have hpos : 0 < (s+1)*l2_ := mul_pos (by linarith) hl2
     nlinarith only [hcomb,h0,h3,hpos,hs]
   have hsum1 : g4 x / s+g5 x / s+(-Z x) / s=1 := by dsimp only [g4,g5];field_simp [hs.ne'];linear_combination Z x*hl - h3
   refine ⟨g4 x / s,g5 x / s,(-Z x) / s,div_pos h4 hs,div_pos h5 hs,div_pos hZneg hs,hsum1,?_⟩
   conv_lhs => rw [hF3_repr x (intrinsicInterior_subset hx)]
   rw [hφ3_aff _ _ _ hsum1,hφ3_c,hφ3_d,hpb]
 have hint_F4 : ∀ y ∈ φ4 '' intrinsicInterior ℝ (F 4),
     ∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q1+r2_•e3 := by
   rintro y ⟨x,hx,rfl⟩
   have hbF : b ∈ F 4 := ⟨hv_memP _ (by simp),by dsimp only [g4];rw [hXb,hYb,hZb];linear_combination -s*hl⟩
   have hdF : d ∈ F 4 := ⟨hv_memP _ (by simp),by simp [g4,hXd,hYd,hZd]⟩
   have heF : e ∈ F 4 := ⟨hv_memP _ (by simp),by simp [g4,hXe,hYe,hZe]⟩
   have h4 : s*(1 - X x - Y x)+l0_*Z x=0 := (intrinsicInterior_subset hx).2
   have h1 : 0 < g1 x := by
     rw [hg1_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L1 (1 - L1 c)
       (fun z hz => by rw [← hg1_eq];exact ((hmemP_iff z).mp hz.1).2.1) hx hbF hdF
       (by rw [map_sub];have e1 := hg1_eq d;have e2 := hg1_eq b;simp [g1,hXd,hYd,hZd,hXb,hYb,hZb] at e1 e2;nlinarith only [e1,e2,hl0,hl1,hl2,hl,hs])
   have h3 : 0 < g3 x := by
     rw [hg3_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L3 (-L3 c)
       (fun z hz => by rw [← hg3_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.1) hx heF hdF
       (by rw [map_sub];have e1 := hg3_eq d;have e2 := hg3_eq e;simp [g3,hYd,hZd,hYe,hZe] at e1 e2;linarith)
   have h5 : 0 < g5 x := by
     rw [hg5_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L5 (-L5 c)
       (fun z hz => by rw [← hg5_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2.2) hx hdF heF
       (by rw [map_sub];have e1 := hg5_eq d;have e2 := hg5_eq e;simp [g5,hXd,hZd,hXe,hZe] at e1 e2;linarith)
   have hZneg : 0 < -Z x := by
     have hcomb : (s+1)*l0_*(-Z x)=s*g1 x - (s*(1 - X x - Y x)+l0_*Z x) := by dsimp only [g1];ring
     have hpos : 0 < (s+1)*l0_ := mul_pos (by linarith) hl0
     nlinarith only [hcomb,h1,h4,hpos,hs]
   have hsum1 : (-Z x) / s+g5 x / s+g3 x / s=1 := by dsimp only [g3,g5];field_simp [hs.ne'];linear_combination Z x*hl - h4
   refine ⟨(-Z x) / s,g5 x / s,g3 x / s,div_pos hZneg hs,div_pos h5 hs,div_pos h3 hs,hsum1,?_⟩
   have hx_eq : x=((-Z x) / s)•b+(g5 x / s)•d+(g3 x / s)•e := by
     conv_lhs => rw [hF4_repr x (intrinsicInterior_subset hx)]
     abel
   conv_lhs => rw [hx_eq]
   rw [hφ4_aff _ _ _ hsum1,hφ4_b,hφ4_d]
 have hint_F5 : ∀ y ∈ φ5 '' intrinsicInterior ℝ (F 5),
     ∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q0+r2_•e4 := by
   rintro y ⟨x,hx,rfl⟩
   have hbF : b ∈ F 5 := ⟨hv_memP _ (by simp),by simp [g5,hXb,hZb];ring⟩
   have hcF : c ∈ F 5 := ⟨hv_memP _ (by simp),by simp [g5,hXc,hZc]⟩
   have heF : e ∈ F 5 := ⟨hv_memP _ (by simp),by simp [g5,hXe,hZe]⟩
   have h5 : s*X x+l1_*Z x=0 := (intrinsicInterior_subset hx).2
   have h2 : 0 < g2 x := by
     rw [hg2_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L2 (-L2 c)
       (fun z hz => by rw [← hg2_eq];exact ((hmemP_iff z).mp hz.1).2.2.1) hx hbF hcF
       (by rw [map_sub];have e1 := hg2_eq c;have e2 := hg2_eq b;simp [g2,hXc,hZc,hXb,hZb] at e1 e2;nlinarith only [e1,e2,hl1,hs])
   have h3 : 0 < g3 x := by
     rw [hg3_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L3 (-L3 c)
       (fun z hz => by rw [← hg3_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.1) hx heF hcF
       (by rw [map_sub];have e1 := hg3_eq c;have e2 := hg3_eq e;simp [g3,hYc,hZc,hYe,hZe] at e1 e2;linarith)
   have h4 : 0 < g4 x := by
     rw [hg4_eq];exact mem_intrinsicInterior_pos_linear (fun _ h => h.1) L4 (s - L4 c)
       (fun z hz => by rw [← hg4_eq];exact ((hmemP_iff z).mp hz.1).2.2.2.2.1) hx hcF heF
       (by rw [map_sub];have e1 := hg4_eq c;have e2 := hg4_eq e;simp [g4,hXc,hYc,hZc,hXe,hYe,hZe] at e1 e2;linarith)
   have hZneg : 0 < -Z x := by
     have hcomb : (s+1)*l1_*(-Z x)=s*g2 x - (s*X x+l1_*Z x) := by dsimp only [g2];ring
     have hpos : 0 < (s+1)*l1_ := mul_pos (by linarith) hl1
     nlinarith only [hcomb,h2,h5,hpos,hs]
   have hsum1 : (-Z x) / s+g4 x / s+g3 x / s=1 := by dsimp only [g3,g4];field_simp [hs.ne'];linear_combination Z x*hl - h5
   refine ⟨(-Z x) / s,g4 x / s,g3 x / s,div_pos hZneg hs,div_pos h4 hs,div_pos h3 hs,hsum1,?_⟩
   have hx_eq : x=((-Z x) / s)•b+(g4 x / s)•c+(g3 x / s)•e := by
     conv_lhs => rw [hF5_repr x (intrinsicInterior_subset hx)]
     abel
   conv_lhs => rw [hx_eq]
   rw [hφ5_aff _ _ _ hsum1,hφ5_b,hφ5_c]
 exact ⟨hint_F0,hint_F1,hint_F2,hint_F3,hint_F4,hint_F5⟩
private lemma bipyramid_voronoi_3cones {a b c d e : E3}
   (hli_a_cde : LinearIndependent ℝ ![c - a,d - a,e - a])
   (hli_b_cde : LinearIndependent ℝ ![c - b,d - b,e - b])
   {q0 q1 pa pb e1 e2 e3 e4 : E2}
   (hdet_cd_a : 0 < det2 (q1 - q0) (pa - q0)) (hdet_cd_b : det2 (q1 - q0) (pb - q0) < 0)
   (hdet_ad_c : det2 (q1 - pa) (q0 - pa)=-det2 (q1 - q0) (pa - q0))
   (hdet_ac_d : det2 (q0 - pa) (q1 - pa)=det2 (q1 - q0) (pa - q0))
   (hdet_bd_c : det2 (q1 - pb) (q0 - pb)=-det2 (q1 - q0) (pb - q0))
   (hdet_bc_d : det2 (q0 - pb) (q1 - pb)=det2 (q1 - q0) (pb - q0))
   (hca_ne : c ≠ a) (hda_ne : d ≠ a) (hea_ne : e ≠ a)
   (hcb_ne : c ≠ b) (hdb_ne : d ≠ b) (heb_ne : e ≠ b)
   (hq1a_ne : q1 ≠ pa) (hq0a_ne : q0 ≠ pa) (hq1b_ne : q1 ≠ pb) (hq0b_ne : q0 ≠ pb)
   (he1_a_ne : e1 ≠ pa) (he2_a_ne : e2 ≠ pa) (he3_b_ne : e3 ≠ pb) (he4_b_ne : e4 ≠ pb)
   (hdist_cd : dist q1 q0=dist d c) (hdist_ad : dist q1 pa=dist d a) (hdist_ac : dist q0 pa=dist c a)
   (hdist_bd : dist q1 pb=dist d b) (hdist_bc : dist q0 pb=dist c b)
   (he1_a : dist e1 pa=dist e a) (he1_d : dist e1 q1=dist e d)
   (he2_a : dist e2 pa=dist e a) (he2_c : dist e2 q0=dist e c)
   (he3_b : dist e3 pb=dist e b) (he3_d : dist e3 q1=dist e d)
   (he4_b : dist e4 pb=dist e b) (he4_c : dist e4 q0=dist e c)
   (hd_ad_e1 : 0 < det2 (q1 - pa) (e1 - pa)) (hd_ac_e2 : det2 (q0 - pa) (e2 - pa) < 0)
   (hd_bd_e3 : det2 (q1 - pb) (e3 - pb) < 0) (hd_bc_e4 : 0 < det2 (q0 - pb) (e4 - pb)) :
   ‖q0 - e4‖^2 < ‖q0 - e1‖^2 /\ ‖q1 - e3‖^2 < ‖q1 - e2‖^2 ∧
   ‖q0 - e2‖^2 < ‖q0 - e3‖^2 /\ ‖q1 - e1‖^2 < ‖q1 - e4‖^2 := by
 have hunit_inner_eq : ∀ {P1 Q1 R1 : E3} {p1 q1' r1 : E2},
     dist p1 q1'=dist P1 Q1 -> dist r1 q1'=dist R1 Q1 -> dist p1 r1=dist P1 R1 →
     inner ℝ (‖p1 - q1'‖⁻¹•(p1 - q1')) (‖r1 - q1'‖⁻¹•(r1 - q1')) =
     inner ℝ (‖P1 - Q1‖⁻¹•(P1 - Q1)) (‖R1 - Q1‖⁻¹•(R1 - Q1)) := fun {P1 Q1 R1 p1 q1' r1} h1 h2 h3 => by
   rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
   simp only [conj_trivial,inner_of_dist h1 h2 h3,
     show ‖p1 - q1'‖=‖P1 - Q1‖ by simpa [dist_eq_norm] using h1,
     show ‖r1 - q1'‖=‖R1 - Q1‖ by simpa [dist_eq_norm] using h2]
 have hgram_a := gram_det_pos_of_linearIndependent (norm_unit_vec (snz hca_ne))
   (norm_unit_vec (snz hda_ne)) (norm_unit_vec (snz hea_ne))
   (linearIndependent_unit_3 (snz hca_ne) (snz hda_ne) (snz hea_ne) hli_a_cde)
 have hang_a := angle_bounds_of_gram hgram_a.1 hgram_a.2.1 hgram_a.2.2.1 hgram_a.2.2.2
 have hcos_a_cd : Real.cos (Real.arccos (inner ℝ (‖c - a‖⁻¹•(c - a)) (‖d - a‖⁻¹•(d - a)))) =
     inner ℝ (‖c - a‖⁻¹•(c - a)) (‖d - a‖⁻¹•(d - a)) :=
   Real.cos_arccos (abs_lt.mp hgram_a.1).1.le (abs_lt.mp hgram_a.1).2.le
 have hcos_a_ce : Real.cos (Real.arccos (inner ℝ (‖c - a‖⁻¹•(c - a)) (‖e - a‖⁻¹•(e - a)))) =
     inner ℝ (‖c - a‖⁻¹•(c - a)) (‖e - a‖⁻¹•(e - a)) :=
   Real.cos_arccos (abs_lt.mp hgram_a.2.1).1.le (abs_lt.mp hgram_a.2.1).2.le
 have hcos_a_de : Real.cos (Real.arccos (inner ℝ (‖d - a‖⁻¹•(d - a)) (‖e - a‖⁻¹•(e - a)))) =
     inner ℝ (‖d - a‖⁻¹•(d - a)) (‖e - a‖⁻¹•(e - a)) :=
   Real.cos_arccos (abs_lt.mp hgram_a.2.2.1).1.le (abs_lt.mp hgram_a.2.2.1).2.le
 have hdist_q0_e1 : ‖q0 - e4‖^2 < ‖q0 - e1‖^2 := by
   have h1 : ‖q0 - e4‖=‖c - e‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm q0 e4,dist_comm c e];exact he4_c
   rw [h1]
   have hin := chain2_inner_cos (norm_unit_vec (snz hq0a_ne))
     (norm_unit_vec (snz hq1a_ne)) (norm_unit_vec (snz he1_a_ne))
     hang_a.1 hang_a.2.1 hang_a.2.2.2.2.1 hang_a.2.2.2.2.2.1
     (by rw [hcos_a_cd];exact hunit_inner_eq hdist_ac hdist_ad (by rw [dist_comm q0 q1,dist_comm c d];exact hdist_cd))
     (by rw [hcos_a_de];exact hunit_inner_eq hdist_ad he1_a (by rw [dist_comm q1 e1,dist_comm d e];exact he1_d))
     (Or.inl ⟨by rw [det2_smul_left,det2_smul_right,hdet_ac_d]
                 exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq0a_ne)))
                   (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq1a_ne))) hdet_cd_a),
              by rw [det2_smul_left,det2_smul_right]
                 exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq1a_ne)))
                   (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz he1_a_ne))) hd_ad_e1)⟩)
   have htri := spherical_angle_tri_lt (norm_unit_vec (snz hca_ne))
     (norm_unit_vec (snz hda_ne)) (norm_unit_vec (snz hea_ne))
     (linearIndependent_unit_3 (snz hca_ne) (snz hda_ne) (snz hea_ne) hli_a_cde)
   exact dist_sq_lt_of_cos_lt hq0a_ne he1_a_ne (by simpa [dist_eq_norm] using hdist_ac) (by simpa [dist_eq_norm] using he1_a)
     hin hcos_a_ce.symm
     (cos_lt_cos_of_unfolded hang_a.2.2.1 hang_a.2.2.2.1 (by linarith [hang_a.1,hang_a.2.2.2.2.1])
       (by linarith [hang_a.2.2.1,hang_a.2.2.2.2.2.2.1]) htri (by linarith [hang_a.2.2.2.2.2.2.1]))
 have hdist_q1_e2 : ‖q1 - e3‖^2 < ‖q1 - e2‖^2 := by
   have h1 : ‖q1 - e3‖=‖d - e‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm q1 e3,dist_comm d e];exact he3_d
   rw [h1]
   have hin := chain2_inner_cos (norm_unit_vec (snz hq1a_ne))
     (norm_unit_vec (snz hq0a_ne)) (norm_unit_vec (snz he2_a_ne))
     hang_a.1 hang_a.2.1 hang_a.2.2.1 hang_a.2.2.2.1
     (by rw [hcos_a_cd,real_inner_comm (‖d - a‖⁻¹•(d - a)) (‖c - a‖⁻¹•(c - a))]
         exact hunit_inner_eq hdist_ad hdist_ac hdist_cd)
     (by rw [hcos_a_ce];exact hunit_inner_eq hdist_ac he2_a (by rw [dist_comm q0 e2,dist_comm c e];exact he2_c))
     (Or.inr ⟨by rw [det2_smul_left,det2_smul_right,hdet_ad_c]
                 exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz hq1a_ne)))
                   (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz hq0a_ne))) (by linarith)),
              by rw [det2_smul_left,det2_smul_right]
                 exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz hq0a_ne)))
                   (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz he2_a_ne))) hd_ac_e2)⟩)
   have htri : Real.arccos (inner ℝ (‖d - a‖⁻¹•(d - a)) (‖e - a‖⁻¹•(e - a))) <
       Real.arccos (inner ℝ (‖c - a‖⁻¹•(c - a)) (‖d - a‖⁻¹•(d - a))) +
       Real.arccos (inner ℝ (‖c - a‖⁻¹•(c - a)) (‖e - a‖⁻¹•(e - a))) := by
     have hli' : LinearIndependent ℝ ![d - a,c - a,e - a] := by
       let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
       have hcomp := hli_a_cde.comp σ σ.injective
       rwa [show ![c - a,d - a,e - a] ∘ σ=![d - a,c - a,e - a] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp
     have h := spherical_angle_tri_lt (norm_unit_vec (snz hda_ne))
       (norm_unit_vec (snz hca_ne)) (norm_unit_vec (snz hea_ne))
       (linearIndependent_unit_3 (snz hda_ne) (snz hca_ne) (snz hea_ne) hli')
     rwa [← real_inner_comm (‖d - a‖⁻¹•(d - a)) (‖c - a‖⁻¹•(c - a))] at h
   exact dist_sq_lt_of_cos_lt hq1a_ne he2_a_ne (by simpa [dist_eq_norm] using hdist_ad) (by simpa [dist_eq_norm] using he2_a)
     hin hcos_a_de.symm
     (cos_lt_cos_of_unfolded hang_a.2.2.2.2.1 hang_a.2.2.2.2.2.1 (by linarith [hang_a.1,hang_a.2.2.1])
       (by linarith [hang_a.2.2.2.2.1,hang_a.2.2.2.2.2.2.1]) htri (by linarith [hang_a.2.2.2.2.2.2.1]))
 have hgram_b := gram_det_pos_of_linearIndependent (norm_unit_vec (snz hcb_ne))
   (norm_unit_vec (snz hdb_ne)) (norm_unit_vec (snz heb_ne))
   (linearIndependent_unit_3 (snz hcb_ne) (snz hdb_ne) (snz heb_ne) hli_b_cde)
 have hang_b := angle_bounds_of_gram hgram_b.1 hgram_b.2.1 hgram_b.2.2.1 hgram_b.2.2.2
 have hcos_b_cd : Real.cos (Real.arccos (inner ℝ (‖c - b‖⁻¹•(c - b)) (‖d - b‖⁻¹•(d - b)))) =
     inner ℝ (‖c - b‖⁻¹•(c - b)) (‖d - b‖⁻¹•(d - b)) :=
   Real.cos_arccos (abs_lt.mp hgram_b.1).1.le (abs_lt.mp hgram_b.1).2.le
 have hcos_b_ce : Real.cos (Real.arccos (inner ℝ (‖c - b‖⁻¹•(c - b)) (‖e - b‖⁻¹•(e - b)))) =
     inner ℝ (‖c - b‖⁻¹•(c - b)) (‖e - b‖⁻¹•(e - b)) :=
   Real.cos_arccos (abs_lt.mp hgram_b.2.1).1.le (abs_lt.mp hgram_b.2.1).2.le
 have hcos_b_de : Real.cos (Real.arccos (inner ℝ (‖d - b‖⁻¹•(d - b)) (‖e - b‖⁻¹•(e - b)))) =
     inner ℝ (‖d - b‖⁻¹•(d - b)) (‖e - b‖⁻¹•(e - b)) :=
   Real.cos_arccos (abs_lt.mp hgram_b.2.2.1).1.le (abs_lt.mp hgram_b.2.2.1).2.le
 have hdist_q0_e3 : ‖q0 - e2‖^2 < ‖q0 - e3‖^2 := by
   have h1 : ‖q0 - e2‖=‖c - e‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm q0 e2,dist_comm c e];exact he2_c
   rw [h1]
   have hin := chain2_inner_cos (norm_unit_vec (snz hq0b_ne))
     (norm_unit_vec (snz hq1b_ne)) (norm_unit_vec (snz he3_b_ne))
     hang_b.1 hang_b.2.1 hang_b.2.2.2.2.1 hang_b.2.2.2.2.2.1
     (by rw [hcos_b_cd];exact hunit_inner_eq hdist_bc hdist_bd (by rw [dist_comm q0 q1,dist_comm c d];exact hdist_cd))
     (by rw [hcos_b_de];exact hunit_inner_eq hdist_bd he3_b (by rw [dist_comm q1 e3,dist_comm d e];exact he3_d))
     (Or.inr ⟨by rw [det2_smul_left,det2_smul_right,hdet_bc_d]
                 exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz hq0b_ne)))
                   (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz hq1b_ne))) hdet_cd_b),
              by rw [det2_smul_left,det2_smul_right]
                 exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz hq1b_ne)))
                   (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (snz he3_b_ne))) hd_bd_e3)⟩)
   have htri := spherical_angle_tri_lt (norm_unit_vec (snz hcb_ne))
     (norm_unit_vec (snz hdb_ne)) (norm_unit_vec (snz heb_ne))
     (linearIndependent_unit_3 (snz hcb_ne) (snz hdb_ne) (snz heb_ne) hli_b_cde)
   exact dist_sq_lt_of_cos_lt hq0b_ne he3_b_ne (by simpa [dist_eq_norm] using hdist_bc) (by simpa [dist_eq_norm] using he3_b)
     hin hcos_b_ce.symm
     (cos_lt_cos_of_unfolded hang_b.2.2.1 hang_b.2.2.2.1 (by linarith [hang_b.1,hang_b.2.2.2.2.1])
       (by linarith [hang_b.2.2.1,hang_b.2.2.2.2.2.2.1]) htri (by linarith [hang_b.2.2.2.2.2.2.1]))
 have hdist_q1_e4 : ‖q1 - e1‖^2 < ‖q1 - e4‖^2 := by
   have h1 : ‖q1 - e1‖=‖d - e‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm q1 e1,dist_comm d e];exact he1_d
   rw [h1]
   have hin := chain2_inner_cos (norm_unit_vec (snz hq1b_ne))
     (norm_unit_vec (snz hq0b_ne)) (norm_unit_vec (snz he4_b_ne))
     hang_b.1 hang_b.2.1 hang_b.2.2.1 hang_b.2.2.2.1
     (by rw [hcos_b_cd,real_inner_comm (‖d - b‖⁻¹•(d - b)) (‖c - b‖⁻¹•(c - b))]
         exact hunit_inner_eq hdist_bd hdist_bc hdist_cd)
     (by rw [hcos_b_ce];exact hunit_inner_eq hdist_bc he4_b (by rw [dist_comm q0 e4,dist_comm c e];exact he4_c))
     (Or.inl ⟨by rw [det2_smul_left,det2_smul_right,hdet_bd_c]
                 exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq1b_ne)))
                   (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq0b_ne))) (by linarith)),
              by rw [det2_smul_left,det2_smul_right]
                 exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq0b_ne)))
                   (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz he4_b_ne))) hd_bc_e4)⟩)
   have htri : Real.arccos (inner ℝ (‖d - b‖⁻¹•(d - b)) (‖e - b‖⁻¹•(e - b))) <
       Real.arccos (inner ℝ (‖c - b‖⁻¹•(c - b)) (‖d - b‖⁻¹•(d - b))) +
       Real.arccos (inner ℝ (‖c - b‖⁻¹•(c - b)) (‖e - b‖⁻¹•(e - b))) := by
     have hli' : LinearIndependent ℝ ![d - b,c - b,e - b] := by
       let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
       have hcomp := hli_b_cde.comp σ σ.injective
       rwa [show ![c - b,d - b,e - b] ∘ σ=![d - b,c - b,e - b] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp
     have h := spherical_angle_tri_lt (norm_unit_vec (snz hdb_ne))
       (norm_unit_vec (snz hcb_ne)) (norm_unit_vec (snz heb_ne))
       (linearIndependent_unit_3 (snz hdb_ne) (snz hcb_ne) (snz heb_ne) hli')
     rwa [← real_inner_comm (‖d - b‖⁻¹•(d - b)) (‖c - b‖⁻¹•(c - b))] at h
   exact dist_sq_lt_of_cos_lt hq1b_ne he4_b_ne (by simpa [dist_eq_norm] using hdist_bd) (by simpa [dist_eq_norm] using he4_b)
     hin hcos_b_de.symm
     (cos_lt_cos_of_unfolded hang_b.2.2.2.2.1 hang_b.2.2.2.2.2.1 (by linarith [hang_b.1,hang_b.2.2.1])
       (by linarith [hang_b.2.2.2.2.1,hang_b.2.2.2.2.2.2.1]) htri (by linarith [hang_b.2.2.2.2.2.2.1]))
 exact ⟨hdist_q0_e1,hdist_q1_e2,hdist_q0_e3,hdist_q1_e4⟩
private lemma unit_ang_props {U V : E3} (hU0 : U ≠ 0) (hV0 : V ≠ 0) (hli2 : LinearIndependent ℝ ![U,V]) :
   let u := ‖U‖⁻¹•U;let v := ‖V‖⁻¹•V
   |inner ℝ u v| < 1 /\ 0 < Real.arccos (inner ℝ u v) /\ Real.arccos (inner ℝ u v) < Real.pi ∧
   Real.cos (Real.arccos (inner ℝ u v))=inner ℝ u v := by
 intro u v
 have hu : ‖u‖=1 := norm_unit_vec hU0
 have hv : ‖v‖=1 := norm_unit_vec hV0
 have hle : |inner ℝ u v| <= 1 := by have h := abs_real_inner_le_norm u v;rwa [hu,hv,mul_one] at h
 have hlt : |inner ℝ u v| < 1 := by
   rcases lt_or_eq_of_le hle with h | heq
   · exact h
   · exfalso
     set t := inner ℝ u v
     have ht2 : t^2=1 := by
       have h1 : |t|^2=1 := by rw [heq,one_pow]
       rwa [sq_abs] at h1
     have hsq : ‖v - t•u‖^2=0 := by
       rw [norm_sub_sq_real,hv,one_pow,norm_smul,hu,Real.norm_eq_abs,mul_one,real_inner_smul_right,
         real_inner_comm u v,sq_abs]
       change 1 - 2*(t*t)+t^2=0;linear_combination -ht2
     have h0 : v - t•u=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
     have hsum : ∑ k : Fin 2,(![-t*‖U‖⁻¹,‖V‖⁻¹] k)•(![U,V] k)=0 := by
       rw [Fin.sum_univ_two];simp only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_smul,neg_smul]
       have : -(t•u)+v=v - t•u := by abel
       change -(t•u)+v=0;rw [this,h0]
     have h1 := Fintype.linearIndependent_iff.mp hli2 ![-t*‖U‖⁻¹,‖V‖⁻¹] hsum 1
     simp at h1;exact hV0 h1
 have hlt' := abs_lt.mp hlt
 exact ⟨hlt,Real.arccos_pos.mpr hlt'.2,Real.arccos_lt_pi.mpr hlt'.1,Real.cos_arccos hlt'.1.le hlt'.2.le⟩
private lemma comb_mem_affineSpan3 {u0 u1 u2 z : E3} {r0 r1 r2 : ℝ} (h1 : r0+r1+r2=1)
   (hz : z=r0•u0+r1•u1+r2•u2) : z ∈ affineSpan ℝ ({u0,u1,u2} : Set E3) := by
 have hu0 : u0 ∈ affineSpan ℝ ({u0,u1,u2} : Set E3) := subset_affineSpan ℝ _ (by simp)
 have hd1 : u1 - u0 ∈ (affineSpan ℝ ({u0,u1,u2} : Set E3)).direction := by
   rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hu0
 have hd2 : u2 - u0 ∈ (affineSpan ℝ ({u0,u1,u2} : Set E3)).direction := by
   rw [← vsub_eq_sub];exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hu0
 have : (r1•(u1 - u0)+r2•(u2 - u0)) +ᵥ u0=z := by
   rw [vadd_eq_add,hz]
   calc r1•(u1 - u0)+r2•(u2 - u0)+u0
      =r1•(u1 - u0)+r2•(u2 - u0)+(r0+r1+r2)•u0 := by rw [h1,one_smul]
     _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
 rw [← this];exact AffineSubspace.vadd_mem_of_mem_direction
   (Submodule.add_mem _ (Submodule.smul_mem _ _ hd1) (Submodule.smul_mem _ _ hd2)) hu0
private lemma fin6_disjoint_all {α : Type*} (S : Fin 6 -> Set α)
   (h01 : Disjoint (S 0) (S 1)) (h02 : Disjoint (S 0) (S 2)) (h03 : Disjoint (S 0) (S 3))
   (h04 : Disjoint (S 0) (S 4)) (h05 : Disjoint (S 0) (S 5)) (h12 : Disjoint (S 1) (S 2))
   (h13 : Disjoint (S 1) (S 3)) (h14 : Disjoint (S 1) (S 4)) (h15 : Disjoint (S 1) (S 5))
   (h23 : Disjoint (S 2) (S 3)) (h24 : Disjoint (S 2) (S 4)) (h25 : Disjoint (S 2) (S 5))
   (h34 : Disjoint (S 3) (S 4)) (h35 : Disjoint (S 3) (S 5)) (h45 : Disjoint (S 4) (S 5)) :
   ∀ i j : Fin 6,i ≠ j -> Disjoint (S i) (S j) := by
 have hfin6 : ∀ k : Fin 6,k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5 := fun k => by fin_cases k <;> simp
 intro i j hij
 rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl
 · exact absurd rfl hij
 · exact h01
 · exact h02
 · exact h03
 · exact h04
 · exact h05
 · exact h01.symm
 · exact absurd rfl hij
 · exact h12
 · exact h13
 · exact h14
 · exact h15
 · exact h02.symm
 · exact h12.symm
 · exact absurd rfl hij
 · exact h23
 · exact h24
 · exact h25
 · exact h03.symm
 · exact h13.symm
 · exact h23.symm
 · exact absurd rfl hij
 · exact h34
 · exact h35
 · exact h04.symm
 · exact h14.symm
 · exact h24.symm
 · exact h34.symm
 · exact absurd rfl hij
 · exact h45
 · exact h05.symm
 · exact h15.symm
 · exact h25.symm
 · exact h35.symm
 · exact h45.symm
 · exact absurd rfl hij
private lemma bipyramid_disjoint_base {a b c d e : E3}
   (hli_a_cde : LinearIndependent ℝ ![c - a,d - a,e - a])
   (hli_b_cde : LinearIndependent ℝ ![c - b,d - b,e - b])
   {q0 q1 pa pb e1 e2 e3 e4 : E2}
   (hq0_eq : q0=0) (hq1_eq : q1=!₂[‖d - c‖,0])
   (hpa_y : 0 < pa 1) (hpb_y : pb 1 < 0)
   (hdet_cd_a : 0 < det2 (q1 - q0) (pa - q0)) (hdet_cd_b : det2 (q1 - q0) (pb - q0) < 0)
   (hdet_ad_c : det2 (q1 - pa) (q0 - pa)=-det2 (q1 - q0) (pa - q0))
   (hdet_ac_d : det2 (q0 - pa) (q1 - pa)=det2 (q1 - q0) (pa - q0))
   (hdet_bd_c : det2 (q1 - pb) (q0 - pb)=-det2 (q1 - q0) (pb - q0))
   (hdet_bc_d : det2 (q0 - pb) (q1 - pb)=det2 (q1 - q0) (pb - q0))
   (hca_ne : c ≠ a) (hda_ne : d ≠ a) (hea_ne : e ≠ a)
   (hcb_ne : c ≠ b) (hdb_ne : d ≠ b) (heb_ne : e ≠ b)
   (hq1a_ne : q1 ≠ pa) (hq0a_ne : q0 ≠ pa) (hq1b_ne : q1 ≠ pb) (hq0b_ne : q0 ≠ pb)
   (he1_a_ne : e1 ≠ pa) (he2_a_ne : e2 ≠ pa) (he3_b_ne : e3 ≠ pb) (he4_b_ne : e4 ≠ pb)
   (hdist_cd : dist q1 q0=dist d c) (hdist_ad : dist q1 pa=dist d a) (hdist_ac : dist q0 pa=dist c a)
   (hdist_bd : dist q1 pb=dist d b) (hdist_bc : dist q0 pb=dist c b)
   (he1_a : dist e1 pa=dist e a) (he1_d : dist e1 q1=dist e d)
   (he2_a : dist e2 pa=dist e a) (he2_c : dist e2 q0=dist e c)
   (he3_b : dist e3 pb=dist e b) (he3_d : dist e3 q1=dist e d)
   (he4_b : dist e4 pb=dist e b) (he4_c : dist e4 q0=dist e c)
   (hφ1_en : 0 < inner ℝ (e1 - pa) (outwardNormal pa q1 q0))
   (hφ2_en : 0 < inner ℝ (e2 - pa) (outwardNormal pa q0 q1))
   (hφ4_en : 0 < inner ℝ (e3 - pb) (outwardNormal pb q1 q0))
   (hφ5_en : 0 < inner ℝ (e4 - pb) (outwardNormal pb q0 q1))
   (hsign_n1 : det2 (q1 - pa) (q0 - pa)*det2 (q1 - pa) (e1 - pa) < 0)
   (hsign_n2 : det2 (q0 - pa) (q1 - pa)*det2 (q0 - pa) (e2 - pa) < 0)
   (hsign_n4 : det2 (q1 - pb) (q0 - pb)*det2 (q1 - pb) (e3 - pb) < 0)
   (hsign_n5 : det2 (q0 - pb) (q1 - pb)*det2 (q0 - pb) (e4 - pb) < 0)
   {S0 S1 S2 S3 S4 S5 : Set E2}
   (hint_F0 : ∀ y ∈ S0,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pa)
   (hint_F1 : ∀ y ∈ S1,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q1+r2_•e1)
   (hint_F2 : ∀ y ∈ S2,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q0+r2_•e2)
   (hint_F3 : ∀ y ∈ S3,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pb)
   (hint_F4 : ∀ y ∈ S4,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q1+r2_•e3)
   (hint_F5 : ∀ y ∈ S5,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q0+r2_•e4) :
   Disjoint S0 S3 /\ Disjoint S0 S1 /\ Disjoint S0 S2 /\ Disjoint S1 S2 ∧
   Disjoint S3 S4 /\ Disjoint S3 S5 /\ Disjoint S4 S5 := by
 have hdisj_03 : Disjoint (S0) (S3) := by
   rw [Set.disjoint_left];intro y hy0 hy3
   rcases hint_F0 y hy0 with ⟨r0,r1,r2,_,_,hr2,_,hy0eq⟩
   rcases hint_F3 y hy3 with ⟨s0,s1,s2,_,_,hs2,_,hy3eq⟩
   have heq : r0•q0+r1•q1+r2•pa=s0•q0+s1•q1+s2•pb := hy0eq.symm.trans hy3eq
   have h1 : (r0•q0+r1•q1+r2•pa) 1=r2*pa 1 := by simp [hq0_eq,hq1_eq]
   have h2 : (s0•q0+s1•q1+s2•pb) 1=s2*pb 1 := by simp [hq0_eq,hq1_eq]
   have hy_eq : (r0•q0+r1•q1+r2•pa) 1=(s0•q0+s1•q1+s2•pb) 1 := congrArg (fun z : E2 => z 1) heq
   rw [h1,h2] at hy_eq
   nlinarith only [hy_eq,mul_pos hr2 hpa_y,mul_neg_of_pos_of_neg hs2 hpb_y]
 have hdisj_01 : Disjoint (S0) (S1) := by
   rw [Set.disjoint_left];intro y hy0 hy1
   have h0 : ∃ r0 r1 r2 : ℝ,0 < r0 /\ 0 < r1 /\ 0 < r2 /\ r0+r1+r2=1 /\ y=r0•pa+r1•q1+r2•q0 := by
     rcases hint_F0 y hy0 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a2,a1,a0,ha2,ha1,ha0,by linarith,by abel⟩
   exact open_triangle_disjoint_base_flap hq1a_ne (by rw [hdet_ad_c];linarith) hφ1_en y y h0 (hint_F1 y hy1) rfl
 have hdisj_02 : Disjoint (S0) (S2) := by
   rw [Set.disjoint_left];intro y hy0 hy2
   have h0 : ∃ r0 r1 r2 : ℝ,0 < r0 /\ 0 < r1 /\ 0 < r2 /\ r0+r1+r2=1 /\ y=r0•pa+r1•q0+r2•q1 := by
     rcases hint_F0 y hy0 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a2,a0,a1,ha2,ha0,ha1,by linarith,by abel⟩
   exact open_triangle_disjoint_base_flap hq0a_ne (by rw [hdet_ac_d];linarith) hφ2_en y y h0 (hint_F2 y hy2) rfl
 have hdisj_12 : Disjoint (S1) (S2) := by
   rw [Set.disjoint_left];intro y hy1 hy2
   have h2' : ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•q0+t•pa+r•e2 := by
     rcases hint_F2 y hy2 with ⟨t,s,r,ht,hs,hr,hsum,rfl⟩;exact ⟨s,t,r,hs,ht,hr,by linarith,by abel⟩
   have h1' : ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•q1+t•pa+r•e1 := by
     rcases hint_F1 y hy1 with ⟨t,s,r,ht,hs,hr,hsum,rfl⟩;exact ⟨s,t,r,hs,ht,hr,by linarith,by abel⟩
   exact open_triangle_disjoint_flaps
     (linearIndependent_unit_3 (snz hca_ne) (snz hda_ne) (snz hea_ne) hli_a_cde)
     hca_ne hda_ne hea_ne hq0a_ne hq1a_ne he2_a_ne he1_a_ne
     hdist_ac hdist_ad (by rw [dist_comm q0 q1,dist_comm c d];exact hdist_cd)
     he2_a (by rw [dist_comm q0 e2,dist_comm c e];exact he2_c)
     he1_a (by rw [dist_comm q1 e1,dist_comm d e];exact he1_d)
     (by rw [hdet_ac_d];linarith) hsign_n2 hsign_n1 y y h2' h1' rfl
 have hdisj_34 : Disjoint (S3) (S4) := by
   rw [Set.disjoint_left];intro y hy3 hy4
   have h3 : ∃ r0 r1 r2 : ℝ,0 < r0 /\ 0 < r1 /\ 0 < r2 /\ r0+r1+r2=1 /\ y=r0•pb+r1•q1+r2•q0 := by
     rcases hint_F3 y hy3 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a2,a1,a0,ha2,ha1,ha0,by linarith,by abel⟩
   exact open_triangle_disjoint_base_flap hq1b_ne (by rw [hdet_bd_c];linarith) hφ4_en y y h3 (hint_F4 y hy4) rfl
 have hdisj_35 : Disjoint (S3) (S5) := by
   rw [Set.disjoint_left];intro y hy3 hy5
   have h3 : ∃ r0 r1 r2 : ℝ,0 < r0 /\ 0 < r1 /\ 0 < r2 /\ r0+r1+r2=1 /\ y=r0•pb+r1•q0+r2•q1 := by
     rcases hint_F3 y hy3 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a2,a0,a1,ha2,ha0,ha1,by linarith,by abel⟩
   exact open_triangle_disjoint_base_flap hq0b_ne (by rw [hdet_bc_d];linarith) hφ5_en y y h3 (hint_F5 y hy5) rfl
 have hdisj_45 : Disjoint (S4) (S5) := by
   rw [Set.disjoint_left];intro y hy4 hy5
   have h5' : ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•q0+t•pb+r•e4 := by
     rcases hint_F5 y hy5 with ⟨t,s,r,ht,hs,hr,hsum,rfl⟩;exact ⟨s,t,r,hs,ht,hr,by linarith,by abel⟩
   have h4' : ∃ s t r : ℝ,0 < s /\ 0 < t /\ 0 < r /\ s+t+r=1 /\ y=s•q1+t•pb+r•e3 := by
     rcases hint_F4 y hy4 with ⟨t,s,r,ht,hs,hr,hsum,rfl⟩;exact ⟨s,t,r,hs,ht,hr,by linarith,by abel⟩
   exact open_triangle_disjoint_flaps
     (linearIndependent_unit_3 (snz hcb_ne) (snz hdb_ne) (snz heb_ne) hli_b_cde)
     hcb_ne hdb_ne heb_ne hq0b_ne hq1b_ne he4_b_ne he3_b_ne
     hdist_bc hdist_bd (by rw [dist_comm q0 q1,dist_comm c d];exact hdist_cd)
     he4_b (by rw [dist_comm q0 e4,dist_comm c e];exact he4_c)
     he3_b (by rw [dist_comm q1 e3,dist_comm d e];exact he3_d)
     (by rw [hdet_bc_d];linarith) hsign_n5 hsign_n4 y y h5' h4' rfl
 exact ⟨hdisj_03,hdisj_01,hdisj_02,hdisj_12,hdisj_34,hdisj_35,hdisj_45⟩
private lemma bipyramid_4cone_d {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   {q0 q1 pa pb e1 e2 e3 e4 : E2}
   (hdet_cd_a : 0 < det2 (q1 - q0) (pa - q0)) (hdet_cd_b : det2 (q1 - q0) (pb - q0) < 0)
   (hda_ne : d ≠ a) (hdb_ne : d ≠ b) (hdc_ne : d ≠ c) (hed_ne : e ≠ d)
   (hq1a_ne : q1 ≠ pa) (hq1b_ne : q1 ≠ pb) (hq10_ne : q1 ≠ q0)
   (he1_d_ne : e1 ≠ q1) (he3_d_ne : e3 ≠ q1)
   (hdist_cd : dist q1 q0=dist d c) (hdist_ad : dist q1 pa=dist d a) (hdist_ac : dist q0 pa=dist c a)
   (hdist_bd : dist q1 pb=dist d b) (hdist_bc : dist q0 pb=dist c b)
   (he1_a : dist e1 pa=dist e a) (he1_d : dist e1 q1=dist e d)
   (he2_a : dist e2 pa=dist e a) (he3_b : dist e3 pb=dist e b) (he3_d : dist e3 q1=dist e d)
   (he4_b : dist e4 pb=dist e b)
   (hd_ad_e1 : 0 < det2 (q1 - pa) (e1 - pa)) (hd_bd_e3 : det2 (q1 - pb) (e3 - pb) < 0)
   {S0 S1 S3 S4 : Set E2}
   (hint_F0 : ∀ y ∈ S0,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pa)
   (hint_F1 : ∀ y ∈ S1,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q1+r2_•e1)
   (hint_F3 : ∀ y ∈ S3,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pb)
   (hint_F4 : ∀ y ∈ S4,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q1+r2_•e3) :
   Disjoint S1 S3 /\ Disjoint S0 S4 /\ Disjoint S1 S4 ∧
   ‖pa - e2‖^2 < ‖pa - e3‖^2 /\ ‖pb - e4‖^2 < ‖pb - e1‖^2 := by
 let p : E3 := c+l1_•(d - c)+l2_•(e - c)
 have hac_eq : a - c=l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
 have hbc_eq : b - c=l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by
   have : b - c=(p - c)+(b - p) := by abel
   rw [this,hb];dsimp only [p];abel
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(d - c)+r2_•(e - c)+r3•(a - p)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![d - c,e - c,a - p] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hli_pair_of_3 : ∀ {u v w : E3},LinearIndependent ℝ ![u,v,w] →
     LinearIndependent ℝ ![u,v] /\ LinearIndependent ℝ ![u,w] /\ LinearIndependent ℝ ![v,w] ∧
     u ≠ 0 /\ v ≠ 0 /\ w ≠ 0 := by
   intro u v w hl3
   refine ⟨?_,?_,?_,hl3.ne_zero 0,hl3.ne_zero 1,hl3.ne_zero 2⟩
   · have h := hl3.comp (![0,1] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![0,1]=![u,v] by ext i;fin_cases i <;> simp] at h
   · have h := hl3.comp (![0,2] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![0,2]=![u,w] by ext i;fin_cases i <;> simp] at h
   · have h := hl3.comp (![1,2] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![1,2]=![v,w] by ext i;fin_cases i <;> simp] at h
 have hunit_inner_eq : ∀ {P1 Q1 R1 : E3} {p1 q1' r1 : E2},
     dist p1 q1'=dist P1 Q1 -> dist r1 q1'=dist R1 Q1 -> dist p1 r1=dist P1 R1 →
     inner ℝ (‖p1 - q1'‖⁻¹•(p1 - q1')) (‖r1 - q1'‖⁻¹•(r1 - q1')) =
     inner ℝ (‖P1 - Q1‖⁻¹•(P1 - Q1)) (‖R1 - Q1‖⁻¹•(R1 - Q1)) := fun {P1 Q1 R1 p1 q1' r1} h1 h2 h3 => by
   rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
   simp only [conj_trivial,inner_of_dist h1 h2 h3,
     show ‖p1 - q1'‖=‖P1 - Q1‖ by simpa [dist_eq_norm] using h1,
     show ‖r1 - q1'‖=‖R1 - Q1‖ by simpa [dist_eq_norm] using h2]
 have htri_to_cone : ∀ {o u v y : E2},u ≠ o -> v ≠ o →
     (∃ r0 r1 r2 : ℝ,0 < r0 /\ 0 < r1 /\ 0 < r2 /\ r0+r1+r2=1 /\ y=r0•o+r1•u+r2•v) →
     ∃ s r : ℝ,0 < s /\ 0 < r /\ y - o=s•(‖u - o‖⁻¹•(u - o))+r•(‖v - o‖⁻¹•(v - o)) := by
   rintro o u v y huo hvo ⟨r0,r1,r2,_,hr1,hr2,hsum,rfl⟩
   refine ⟨r1*‖u - o‖,r2*‖v - o‖,mul_pos hr1 (norm_pos_iff.mpr (snz huo)),
     mul_pos hr2 (norm_pos_iff.mpr (snz hvo)),?_⟩
   have h1 : (r0•o+r1•u+r2•v) - o=r1•(u - o)+r2•(v - o) := by
     calc (r0•o+r1•u+r2•v) - o=(r0•o+r1•u+r2•v) - (r0+r1+r2)•o := by rw [hsum,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [h1,mul_smul,mul_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr (snz huo)),
     smul_inv_smul₀ (norm_ne_zero_iff.mpr (snz hvo))]
 have hli_d_swap : LinearIndependent ℝ ![c - d,e - d,a - (d+l0_•(c - d)+l2_•(e - d))] := by
   have hp_swap : d+l0_•(c - d)+l2_•(e - d)=p := by
     dsimp only [p]
     have h1 : d+l0_•(c - d)+l2_•(e - d)=c+(1 - l0_ - l2_)•(d - c)+l2_•(e - c) := by module
     rw [h1,show 1 - l0_ - l2_=l1_ by linarith]
   rw [hp_swap,Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hcomb : (-g 0 - g 1)•(d - c)+g 1•(e - c)+g 2•(a - p)=0 := by
     rw [← hg];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   intro i;fin_cases i
   · show g 0=0;linarith
   · exact c2
   · exact c3
 have hb_swap : b - (d+l0_•(c - d)+l2_•(e - d))=(-s)•(a - (d+l0_•(c - d)+l2_•(e - d))) := by
   have hp_swap : d+l0_•(c - d)+l2_•(e - d)=p := by
     dsimp only [p]
     have h1 : d+l0_•(c - d)+l2_•(e - d)=c+(1 - l0_ - l2_)•(d - c)+l2_•(e - c) := by module
     rw [h1,show 1 - l0_ - l2_=l1_ by linarith]
   rw [hp_swap];exact hb
 have hli_d_ace : LinearIndependent ℝ ![a - d,c - d,e - d] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have had' : a - d=(l1_ - 1)•(d - c)+l2_•(e - c)+(a - p) := by
     have : a - d=(a - c) - (d - c) := by abel
     rw [this,hac_eq,sub_smul,one_smul];abel
   have hcomb : ((l1_ - 1)*g 0 - g 1 - g 2)•(d - c)+(l2_*g 0+g 2)•(e - c)+g 0•(a - p)=0 := by
     rw [← hg,had'];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   have hg2 : g 2=0 := by rw [c3] at c2;simpa using c2
   intro i;fin_cases i
   · exact c3
   · show g 1=0;rw [c3,hg2] at c1;linarith
   · exact hg2
 have hli_d_bce : LinearIndependent ℝ ![b - d,c - d,e - d] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hbd' : b - d=(l1_ - 1)•(d - c)+l2_•(e - c)+(-s)•(a - p) := by
     have : b - d=(b - c) - (d - c) := by abel
     rw [this,hbc_eq,sub_smul,one_smul];abel
   have hcomb : ((l1_ - 1)*g 0 - g 1 - g 2)•(d - c)+(l2_*g 0+g 2)•(e - c)+((-s)*g 0)•(a - p)=0 := by
     rw [← hg,hbd'];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   have hg0 : g 0=0 := by nlinarith only [c3,hs]
   have hg2 : g 2=0 := by rw [hg0] at c2;simpa using c2
   intro i;fin_cases i
   · exact hg0
   · show g 1=0;rw [hg0,hg2] at c1;linarith
   · exact hg2
 set udE3 := ‖e - d‖⁻¹•(e - d)
 set udA3 := ‖a - d‖⁻¹•(a - d)
 set udC3 := ‖c - d‖⁻¹•(c - d)
 set udB3 := ‖b - d‖⁻¹•(b - d)
 set ud0 := ‖e1 - q1‖⁻¹•(e1 - q1)
 set ud1 := ‖pa - q1‖⁻¹•(pa - q1)
 set ud2 := ‖q0 - q1‖⁻¹•(q0 - q1)
 set ud3 := ‖pb - q1‖⁻¹•(pb - q1)
 set ud4 := ‖e3 - q1‖⁻¹•(e3 - q1)
 have hsum_d : Real.arccos (inner ℝ udE3 udA3)+Real.arccos (inner ℝ udA3 udC3) +
     Real.arccos (inner ℝ udC3 udB3)+Real.arccos (inner ℝ udB3 udE3) < 2*Real.pi := by
   have h := bipyramid_eq_cone_sum_lt_two_pi hl1 hl0 hl2 (by linarith) hs hli_d_swap hb_swap
   dsimp only [udE3,udA3,udC3,udB3];linarith [h]
 have hd_ang1 := unit_ang_props (snz hed_ne) (snz hda_ne.symm)
   (by have h := (hli_pair_of_3 hli_d_ace).2.1
       let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
       have hcomp := h.comp σ σ.injective
       rwa [show ![a - d,e - d] ∘ σ=![e - d,a - d] by ext i;fin_cases i <;> simp [σ]] at hcomp)
 have hd_ang2 := unit_ang_props (snz hda_ne.symm) (snz hdc_ne.symm) (hli_pair_of_3 hli_d_ace).1
 have hd_ang3 := unit_ang_props (snz hdc_ne.symm) (snz hdb_ne.symm)
   (by have h := (hli_pair_of_3 hli_d_bce).1
       let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
       have hcomp := h.comp σ σ.injective
       rwa [show ![b - d,c - d] ∘ σ=![c - d,b - d] by ext i;fin_cases i <;> simp [σ]] at hcomp)
 have hd_ang4 := unit_ang_props (snz hdb_ne.symm) (snz hed_ne) (hli_pair_of_3 hli_d_bce).2.1
 have hud_det01 : 0 < det2 ud0 ud1 := by
   dsimp only [ud0,ud1];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖e1 - q1‖⁻¹*‖pa - q1‖⁻¹ :=
     mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz he1_d_ne)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz hq1a_ne.symm)))
   have hd : det2 (e1 - q1) (pa - q1)=det2 (q1 - pa) (e1 - pa) := by unfold det2;simp;ring
   rw [hd];nlinarith only [hpos,hd_ad_e1]
 have hud_det12 : 0 < det2 ud1 ud2 := by
   dsimp only [ud1,ud2];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖pa - q1‖⁻¹*‖q0 - q1‖⁻¹ :=
     mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq1a_ne.symm)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz hq10_ne.symm)))
   have hd : det2 (pa - q1) (q0 - q1)=det2 (q1 - q0) (pa - q0) := by unfold det2;simp;ring
   rw [hd];nlinarith only [hpos,hdet_cd_a]
 have hud_det23 : 0 < det2 ud2 ud3 := by
   dsimp only [ud2,ud3];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖q0 - q1‖⁻¹*‖pb - q1‖⁻¹ :=
     mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq10_ne.symm)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz hq1b_ne.symm)))
   have hd : det2 (q0 - q1) (pb - q1)=-det2 (q1 - q0) (pb - q0) := by unfold det2;simp;ring
   rw [hd];nlinarith only [hpos,hdet_cd_b]
 have hud_det34 : 0 < det2 ud3 ud4 := by
   dsimp only [ud3,ud4];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖pb - q1‖⁻¹*‖e3 - q1‖⁻¹ :=
     mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq1b_ne.symm)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz he3_d_ne)))
   have hd : det2 (pb - q1) (e3 - q1)=-det2 (q1 - pb) (e3 - pb) := by unfold det2;simp;ring
   rw [hd];nlinarith only [hpos,hd_bd_e3]
 have hchain_d := chain4_props (norm_unit_vec (snz he1_d_ne))
   (norm_unit_vec (snz hq1a_ne.symm)) (norm_unit_vec (snz hq10_ne.symm))
   (norm_unit_vec (snz hq1b_ne.symm)) (norm_unit_vec (snz he3_d_ne))
   hd_ang1.2.1 hd_ang1.2.2.1 hd_ang2.2.1 hd_ang2.2.2.1 hd_ang3.2.1 hd_ang3.2.2.1 hd_ang4.2.1 hd_ang4.2.2.1
   hsum_d
   (by rw [hd_ang1.2.2.2];exact hunit_inner_eq he1_d (by rw [dist_comm pa q1,dist_comm a d];exact hdist_ad) he1_a)
   (by rw [hd_ang2.2.2.2];exact hunit_inner_eq (by rw [dist_comm pa q1,dist_comm a d];exact hdist_ad)
         (by rw [dist_comm q0 q1,dist_comm c d];exact hdist_cd) (by rw [dist_comm pa q0,dist_comm a c];exact hdist_ac))
   (by rw [hd_ang3.2.2.2];exact hunit_inner_eq (by rw [dist_comm q0 q1,dist_comm c d];exact hdist_cd)
         (by rw [dist_comm pb q1,dist_comm b d];exact hdist_bd) hdist_bc)
   (by rw [hd_ang4.2.2.2];exact hunit_inner_eq (by rw [dist_comm pb q1,dist_comm b d];exact hdist_bd) he3_d
         (by rw [dist_comm pb e3,dist_comm b e];exact he3_b))
   (Or.inl ⟨hud_det01,hud_det12,hud_det23,hud_det34⟩)
 have hdisj_13 : Disjoint (S1) (S3) := by
   rw [Set.disjoint_left];intro y hy1 hy3
   have ⟨s,r,hs,hr,h1⟩ := htri_to_cone (y := y) he1_d_ne hq1a_ne.symm (by
     rcases hint_F1 y hy1 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a2,a0,ha1,ha2,ha0,by linarith,by abel⟩)
   have ⟨s',r',hs',hr',h3⟩ := htri_to_cone (y := y) hq10_ne.symm hq1b_ne.symm (by
     rcases hint_F3 y hy3 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a0,a2,ha1,ha0,ha2,by linarith,by abel⟩)
   exact hchain_d.1 0 2 (by decide) s r s' r' hs hr hs' hr' (h1.symm.trans h3)
 have hdisj_04 : Disjoint (S0) (S4) := by
   rw [Set.disjoint_left];intro y hy0 hy4
   have ⟨s,r,hs,hr,h0⟩ := htri_to_cone (y := y) hq1a_ne.symm hq10_ne.symm (by
     rcases hint_F0 y hy0 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a2,a0,ha1,ha2,ha0,by linarith,by abel⟩)
   have ⟨s',r',hs',hr',h4⟩ := htri_to_cone (y := y) hq1b_ne.symm he3_d_ne (by
     rcases hint_F4 y hy4 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a0,a2,ha1,ha0,ha2,by linarith,by abel⟩)
   exact hchain_d.1 1 3 (by decide) s r s' r' hs hr hs' hr' (h0.symm.trans h4)
 have hdisj_14 : Disjoint (S1) (S4) := by
   rw [Set.disjoint_left];intro y hy1 hy4
   have ⟨s,r,hs,hr,h1⟩ := htri_to_cone (y := y) he1_d_ne hq1a_ne.symm (by
     rcases hint_F1 y hy1 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a2,a0,ha1,ha2,ha0,by linarith,by abel⟩)
   have ⟨s',r',hs',hr',h4⟩ := htri_to_cone (y := y) hq1b_ne.symm he3_d_ne (by
     rcases hint_F4 y hy4 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a0,a2,ha1,ha0,ha2,by linarith,by abel⟩)
   exact hchain_d.1 0 3 (by decide) s r s' r' hs hr hs' hr' (h1.symm.trans h4)
 have htri_d_a : Real.arccos (inner ℝ udA3 udE3) <
     Real.arccos (inner ℝ udA3 udC3)+Real.arccos (inner ℝ udC3 udB3)+Real.arccos (inner ℝ udB3 udE3) := by
   have h1 := spherical_angle_tri_lt (norm_unit_vec (snz hda_ne.symm))
     (norm_unit_vec (snz hdc_ne.symm)) (norm_unit_vec (snz hed_ne))
     (linearIndependent_unit_3 (snz hda_ne.symm) (snz hdc_ne.symm) (snz hed_ne) hli_d_ace)
   have h2 := spherical_angle_tri_lt (norm_unit_vec (snz hdc_ne.symm))
     (norm_unit_vec (snz hdb_ne.symm)) (norm_unit_vec (snz hed_ne))
     (by
       have hli' : LinearIndependent ℝ ![c - d,b - d,e - d] := by
         let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
         have hcomp := hli_d_bce.comp σ σ.injective
         rwa [show ![b - d,c - d,e - d] ∘ σ=![c - d,b - d,e - d] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp
       exact linearIndependent_unit_3 (snz hdc_ne.symm) (snz hdb_ne.symm) (snz hed_ne) hli')
   dsimp only [udA3,udC3,udB3,udE3];linarith
 have htri_d_b : Real.arccos (inner ℝ udE3 udB3) <
     Real.arccos (inner ℝ udE3 udA3)+Real.arccos (inner ℝ udA3 udC3)+Real.arccos (inner ℝ udC3 udB3) := by
   have h1 := spherical_angle_tri_lt (norm_unit_vec (snz hed_ne))
     (norm_unit_vec (snz hdc_ne.symm)) (norm_unit_vec (snz hdb_ne.symm))
     (by
       have hli' : LinearIndependent ℝ ![e - d,c - d,b - d] := by
         let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
         have hcomp := hli_d_bce.comp σ σ.injective
         rwa [show ![b - d,c - d,e - d] ∘ σ=![e - d,c - d,b - d] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp
       exact linearIndependent_unit_3 (snz hed_ne) (snz hdc_ne.symm) (snz hdb_ne.symm) hli')
   have h2 := spherical_angle_tri_lt (norm_unit_vec (snz hed_ne))
     (norm_unit_vec (snz hda_ne.symm)) (norm_unit_vec (snz hdc_ne.symm))
     (by
       have hli' : LinearIndependent ℝ ![e - d,a - d,c - d] := by
         let σ : Fin 3 -> Fin 3 := ![2,0,1]
         have hcomp := hli_d_ace.comp σ (by intro i j h;fin_cases i <;> fin_cases j <;> simp [σ] at h ⊢)
         rwa [show ![a - d,c - d,e - d] ∘ σ=![e - d,a - d,c - d] by ext i;fin_cases i <;> simp [σ]] at hcomp
       exact linearIndependent_unit_3 (snz hed_ne) (snz hda_ne.symm) (snz hdc_ne.symm) hli')
   dsimp only [udA3,udC3,udB3,udE3];linarith
 have hdist_pa_e3 : ‖pa - e2‖^2 < ‖pa - e3‖^2 := by
   have h1 : ‖pa - e2‖=‖a - e‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pa e2,dist_comm a e];exact he2_a
   rw [h1]
   refine dist_sq_lt_of_cos_lt hq1a_ne.symm he3_d_ne
     (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pa q1,dist_comm a d];exact hdist_ad)
     (by simpa [dist_eq_norm] using he3_d)
     hchain_d.2.1 (by change inner ℝ udA3 udE3=_;rw [real_inner_comm udE3 udA3,← hd_ang1.2.2.2]) ?_
   have hcomm : inner ℝ udE3 udA3=inner ℝ udA3 udE3 := real_inner_comm _ _
   exact cos_lt_cos_of_unfolded hd_ang1.2.1 hd_ang1.2.2.1 (by linarith [hd_ang2.2.1,hd_ang3.2.1,hd_ang4.2.1])
     (by linarith [hd_ang1.2.1]) (by rw [hcomm];exact htri_d_a) (by linarith)
 have hdist_pb_e1 : ‖pb - e4‖^2 < ‖pb - e1‖^2 := by
   have h1 : ‖pb - e4‖=‖e - b‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pb e4];exact he4_b
   rw [h1,norm_sub_rev pb e1]
   refine dist_sq_lt_of_cos_lt he1_d_ne hq1b_ne.symm
     (by simpa [dist_eq_norm] using he1_d)
     (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pb q1,dist_comm b d];exact hdist_bd)
     hchain_d.2.2 (by change inner ℝ udE3 udB3=_;rw [real_inner_comm udB3 udE3,← hd_ang4.2.2.2]) ?_
   have hcomm : inner ℝ udB3 udE3=inner ℝ udE3 udB3 := real_inner_comm _ _
   exact cos_lt_cos_of_unfolded hd_ang4.2.1 hd_ang4.2.2.1 (by linarith [hd_ang1.2.1,hd_ang2.2.1,hd_ang3.2.1])
     (by linarith [hd_ang4.2.1]) (by rw [hcomm];exact htri_d_b) (by linarith)
 exact ⟨hdisj_13,hdisj_04,hdisj_14,hdist_pa_e3,hdist_pb_e1⟩
private lemma bipyramid_disjoint {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c))))
   (hli_a_cde : LinearIndependent ℝ ![c - a,d - a,e - a])
   (hli_b_cde : LinearIndependent ℝ ![c - b,d - b,e - b])
   {q0 q1 pa pb e1 e2 e3 e4 : E2}
   (hq0_eq : q0=0) (hq1_eq : q1=!₂[‖d - c‖,0])
   (hpa_y : 0 < pa 1) (hpb_y : pb 1 < 0)
   (hdet_cd_a : 0 < det2 (q1 - q0) (pa - q0)) (hdet_cd_b : det2 (q1 - q0) (pb - q0) < 0)
   (hdet_ad_c : det2 (q1 - pa) (q0 - pa)=-det2 (q1 - q0) (pa - q0))
   (hdet_ac_d : det2 (q0 - pa) (q1 - pa)=det2 (q1 - q0) (pa - q0))
   (hdet_bd_c : det2 (q1 - pb) (q0 - pb)=-det2 (q1 - q0) (pb - q0))
   (hdet_bc_d : det2 (q0 - pb) (q1 - pb)=det2 (q1 - q0) (pb - q0))
   (hca_ne : c ≠ a) (hda_ne : d ≠ a) (hea_ne : e ≠ a)
   (hcb_ne : c ≠ b) (hdb_ne : d ≠ b) (heb_ne : e ≠ b)
   (hdc_ne : d ≠ c) (hec_ne : e ≠ c) (hed_ne : e ≠ d)
   (hq1a_ne : q1 ≠ pa) (hq0a_ne : q0 ≠ pa) (hq1b_ne : q1 ≠ pb) (hq0b_ne : q0 ≠ pb) (hq10_ne : q1 ≠ q0)
   (hdist_cd : dist q1 q0=dist d c) (hdist_ad : dist q1 pa=dist d a) (hdist_ac : dist q0 pa=dist c a)
   (hdist_bd : dist q1 pb=dist d b) (hdist_bc : dist q0 pb=dist c b)
   (he1_a : dist e1 pa=dist e a) (he1_d : dist e1 q1=dist e d)
   (he2_a : dist e2 pa=dist e a) (he2_c : dist e2 q0=dist e c)
   (he3_b : dist e3 pb=dist e b) (he3_d : dist e3 q1=dist e d)
   (he4_b : dist e4 pb=dist e b) (he4_c : dist e4 q0=dist e c)
   (hφ1_en : 0 < inner ℝ (e1 - pa) (outwardNormal pa q1 q0))
   (hφ2_en : 0 < inner ℝ (e2 - pa) (outwardNormal pa q0 q1))
   (hφ4_en : 0 < inner ℝ (e3 - pb) (outwardNormal pb q1 q0))
   (hφ5_en : 0 < inner ℝ (e4 - pb) (outwardNormal pb q0 q1))
   {S0 S1 S2 S3 S4 S5 : Set E2}
   (hint_F0 : ∀ y ∈ S0,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pa)
   (hint_F1 : ∀ y ∈ S1,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q1+r2_•e1)
   (hint_F2 : ∀ y ∈ S2,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q0+r2_•e2)
   (hint_F3 : ∀ y ∈ S3,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pb)
   (hint_F4 : ∀ y ∈ S4,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q1+r2_•e3)
   (hint_F5 : ∀ y ∈ S5,∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q0+r2_•e4) :
   Disjoint S0 S1 /\ Disjoint S0 S2 /\ Disjoint S0 S3 /\ Disjoint S0 S4 /\ Disjoint S0 S5 ∧
   Disjoint S1 S2 /\ Disjoint S1 S3 /\ Disjoint S1 S4 /\ Disjoint S1 S5 ∧
   Disjoint S2 S3 /\ Disjoint S2 S4 /\ Disjoint S2 S5 ∧
   Disjoint S3 S4 /\ Disjoint S3 S5 /\ Disjoint S4 S5 := by
 let p : E3 := c+l1_•(d - c)+l2_•(e - c)
 have hac_eq : a - c=l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
 have hbc_eq : b - c=l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by
   have : b - c=(p - c)+(b - p) := by abel
   rw [this,hb];dsimp only [p];abel
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(d - c)+r2_•(e - c)+r3•(a - p)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![d - c,e - c,a - p] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hli_pair_of_3 : ∀ {u v w : E3},LinearIndependent ℝ ![u,v,w] →
     LinearIndependent ℝ ![u,v] /\ LinearIndependent ℝ ![u,w] /\ LinearIndependent ℝ ![v,w] ∧
     u ≠ 0 /\ v ≠ 0 /\ w ≠ 0 := by
   intro u v w hl3
   refine ⟨?_,?_,?_,hl3.ne_zero 0,hl3.ne_zero 1,hl3.ne_zero 2⟩
   · have h := hl3.comp (![0,1] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![0,1]=![u,v] by ext i;fin_cases i <;> simp] at h
   · have h := hl3.comp (![0,2] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![0,2]=![u,w] by ext i;fin_cases i <;> simp] at h
   · have h := hl3.comp (![1,2] : Fin 2 -> Fin 3) (by intro i j h;fin_cases i <;> fin_cases j <;> simp at h ⊢)
     rwa [show ![u,v,w] ∘ ![1,2]=![v,w] by ext i;fin_cases i <;> simp] at h
 have he1_a_ne : e1 ≠ pa := fun h => hea_ne (dist_eq_zero.mp (by rw [← he1_a,h,dist_self]))
 have he1_d_ne : e1 ≠ q1 := fun h => hed_ne (dist_eq_zero.mp (by rw [← he1_d,h,dist_self]))
 have he2_a_ne : e2 ≠ pa := fun h => hea_ne (dist_eq_zero.mp (by rw [← he2_a,h,dist_self]))
 have he2_c_ne : e2 ≠ q0 := fun h => hec_ne (dist_eq_zero.mp (by rw [← he2_c,h,dist_self]))
 have he3_b_ne : e3 ≠ pb := fun h => heb_ne (dist_eq_zero.mp (by rw [← he3_b,h,dist_self]))
 have he3_d_ne : e3 ≠ q1 := fun h => hed_ne (dist_eq_zero.mp (by rw [← he3_d,h,dist_self]))
 have he4_b_ne : e4 ≠ pb := fun h => heb_ne (dist_eq_zero.mp (by rw [← he4_b,h,dist_self]))
 have he4_c_ne : e4 ≠ q0 := fun h => hec_ne (dist_eq_zero.mp (by rw [← he4_c,h,dist_self]))
 have hsign_n1 : det2 (q1 - pa) (q0 - pa)*det2 (q1 - pa) (e1 - pa) < 0 :=
   det2_mul_sign_of_outwardNormal hq1a_ne (by rw [hdet_ad_c];linarith) hφ1_en
 have hsign_n2 : det2 (q0 - pa) (q1 - pa)*det2 (q0 - pa) (e2 - pa) < 0 :=
   det2_mul_sign_of_outwardNormal hq0a_ne (by rw [hdet_ac_d];linarith) hφ2_en
 have hsign_n4 : det2 (q1 - pb) (q0 - pb)*det2 (q1 - pb) (e3 - pb) < 0 :=
   det2_mul_sign_of_outwardNormal hq1b_ne (by rw [hdet_bd_c];linarith) hφ4_en
 have hsign_n5 : det2 (q0 - pb) (q1 - pb)*det2 (q0 - pb) (e4 - pb) < 0 :=
   det2_mul_sign_of_outwardNormal hq0b_ne (by rw [hdet_bc_d];linarith) hφ5_en
 have hd_ad_e1 : 0 < det2 (q1 - pa) (e1 - pa) := by rw [hdet_ad_c] at hsign_n1;nlinarith only [hsign_n1,hdet_cd_a]
 have hd_ac_e2 : det2 (q0 - pa) (e2 - pa) < 0 := by rw [hdet_ac_d] at hsign_n2;nlinarith only [hsign_n2,hdet_cd_a]
 have hd_bd_e3 : det2 (q1 - pb) (e3 - pb) < 0 := by rw [hdet_bd_c] at hsign_n4;nlinarith only [hsign_n4,hdet_cd_b]
 have hd_bc_e4 : 0 < det2 (q0 - pb) (e4 - pb) := by rw [hdet_bc_d] at hsign_n5;nlinarith only [hsign_n5,hdet_cd_b]
 obtain ⟨hdisj_03,hdisj_01,hdisj_02,hdisj_12,hdisj_34,hdisj_35,hdisj_45⟩ :=
   bipyramid_disjoint_base hli_a_cde hli_b_cde hq0_eq hq1_eq hpa_y hpb_y hdet_cd_a hdet_cd_b
     hdet_ad_c hdet_ac_d hdet_bd_c hdet_bc_d hca_ne hda_ne hea_ne hcb_ne hdb_ne heb_ne
     hq1a_ne hq0a_ne hq1b_ne hq0b_ne he1_a_ne he2_a_ne he3_b_ne he4_b_ne
     hdist_cd hdist_ad hdist_ac hdist_bd hdist_bc he1_a he1_d he2_a he2_c he3_b he3_d he4_b he4_c
     hφ1_en hφ2_en hφ4_en hφ5_en hsign_n1 hsign_n2 hsign_n4 hsign_n5
     hint_F0 hint_F1 hint_F2 hint_F3 hint_F4 hint_F5
 have hunit_ang := @unit_ang_props
 have hli_c_ade : LinearIndependent ℝ ![a - c,d - c,e - c] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hcomb : (g 0*l1_+g 1)•(d - c)+(g 0*l2_+g 2)•(e - c)+g 0•(a - p)=0 := by
     rw [← hg,hac_eq];simp only [smul_add,smul_smul,add_smul];abel
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   intro i;fin_cases i;exact c3;rw [c3] at c1;simpa using c1;rw [c3] at c2;simpa using c2
 have hli_c_bde : LinearIndependent ℝ ![b - c,d - c,e - c] := by
   rw [Fintype.linearIndependent_iff];intro g hg;rw [Fin.sum_univ_three] at hg
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at hg
   have hcomb : (g 0*l1_+g 1)•(d - c)+(g 0*l2_+g 2)•(e - c)+((-s)*g 0)•(a - p)=0 := by
     rw [← hg,hbc_eq];module
   obtain ⟨c1,c2,c3⟩ := hli_coeff _ _ _ hcomb
   have hg0 : g 0=0 := by nlinarith only [c3,hs]
   intro i;fin_cases i;exact hg0;rw [hg0] at c1;simpa using c1;rw [hg0] at c2;simpa using c2
 set ucE3 := ‖e - c‖⁻¹•(e - c)
 set ucA3 := ‖a - c‖⁻¹•(a - c)
 set ucD3 := ‖d - c‖⁻¹•(d - c)
 set ucB3 := ‖b - c‖⁻¹•(b - c)
 set uc0 := ‖e2 - q0‖⁻¹•(e2 - q0)
 set uc1 := ‖pa - q0‖⁻¹•(pa - q0)
 set uc2 := ‖q1 - q0‖⁻¹•(q1 - q0)
 set uc3 := ‖pb - q0‖⁻¹•(pb - q0)
 set uc4 := ‖e4 - q0‖⁻¹•(e4 - q0)
 have hsum_c : Real.arccos (inner ℝ ucE3 ucA3)+Real.arccos (inner ℝ ucA3 ucD3) +
     Real.arccos (inner ℝ ucD3 ucB3)+Real.arccos (inner ℝ ucB3 ucE3) < 2*Real.pi := by
   have h := bipyramid_eq_cone_sum_lt_two_pi hl0 hl1 hl2 hl hs hli hb
   dsimp only [ucE3,ucA3,ucD3,ucB3];linarith [h]
 have hc_ang1 := hunit_ang (snz hec_ne) (snz hca_ne.symm)
   (by have h := (hli_pair_of_3 hli_c_ade).2.1
       let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
       have hcomp := h.comp σ σ.injective
       rwa [show ![a - c,e - c] ∘ σ=![e - c,a - c] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp)
 have hc_ang2 := hunit_ang (snz hca_ne.symm) (snz hdc_ne) (hli_pair_of_3 hli_c_ade).1
 have hc_ang3 := hunit_ang (snz hdc_ne) (snz hcb_ne.symm)
   (by have h := (hli_pair_of_3 hli_c_bde).1
       let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
       have hcomp := h.comp σ σ.injective
       rwa [show ![b - c,d - c] ∘ σ=![d - c,b - c] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp)
 have hc_ang4 := hunit_ang (snz hcb_ne.symm) (snz hec_ne) (hli_pair_of_3 hli_c_bde).2.1
 have hunit_inner_eq : ∀ {P1 Q1 R1 : E3} {p1 q1' r1 : E2},
     dist p1 q1'=dist P1 Q1 -> dist r1 q1'=dist R1 Q1 -> dist p1 r1=dist P1 R1 →
     inner ℝ (‖p1 - q1'‖⁻¹•(p1 - q1')) (‖r1 - q1'‖⁻¹•(r1 - q1')) =
     inner ℝ (‖P1 - Q1‖⁻¹•(P1 - Q1)) (‖R1 - Q1‖⁻¹•(R1 - Q1)) := fun {P1 Q1 R1 p1 q1' r1} h1 h2 h3 => by
   rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right]
   simp only [conj_trivial,inner_of_dist h1 h2 h3,
     show ‖p1 - q1'‖=‖P1 - Q1‖ by simpa [dist_eq_norm] using h1,
     show ‖r1 - q1'‖=‖R1 - Q1‖ by simpa [dist_eq_norm] using h2]
 have huc_det01 : det2 uc0 uc1 < 0 := by
   dsimp only [uc0,uc1];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖e2 - q0‖⁻¹*‖pa - q0‖⁻¹ := by
     exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz he2_c_ne)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz hq0a_ne.symm)))
   have hd : det2 (e2 - q0) (pa - q0)=det2 (q0 - pa) (e2 - pa) := by unfold det2;simp;ring
   rw [hd];nlinarith only [hpos,hd_ac_e2]
 have huc_det12 : det2 uc1 uc2 < 0 := by
   dsimp only [uc1,uc2];rw [det2_smul_left,det2_smul_right,det2_symm]
   have hpos : 0 < ‖pa - q0‖⁻¹*‖q1 - q0‖⁻¹ := by
     exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq0a_ne.symm)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz hq10_ne)))
   nlinarith only [hpos,hdet_cd_a]
 have huc_det23 : det2 uc2 uc3 < 0 := by
   dsimp only [uc2,uc3];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖q1 - q0‖⁻¹*‖pb - q0‖⁻¹ := by
     exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq10_ne)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz hq0b_ne.symm)))
   nlinarith only [hpos,hdet_cd_b]
 have huc_det34 : det2 uc3 uc4 < 0 := by
   dsimp only [uc3,uc4];rw [det2_smul_left,det2_smul_right]
   have hpos : 0 < ‖pb - q0‖⁻¹*‖e4 - q0‖⁻¹ := by
     exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (snz hq0b_ne.symm)))
       (inv_pos.mpr (norm_pos_iff.mpr (snz he4_c_ne)))
   have hd : det2 (pb - q0) (e4 - q0)=-det2 (q0 - pb) (e4 - pb) := by unfold det2;simp;ring
   rw [hd];nlinarith only [hpos,hd_bc_e4]
 have hchain_c := chain4_props (norm_unit_vec (snz he2_c_ne))
   (norm_unit_vec (snz hq0a_ne.symm)) (norm_unit_vec (snz hq10_ne))
   (norm_unit_vec (snz hq0b_ne.symm)) (norm_unit_vec (snz he4_c_ne))
   hc_ang1.2.1 hc_ang1.2.2.1 hc_ang2.2.1 hc_ang2.2.2.1 hc_ang3.2.1 hc_ang3.2.2.1 hc_ang4.2.1 hc_ang4.2.2.1
   hsum_c
   (by rw [hc_ang1.2.2.2];exact hunit_inner_eq he2_c (by rw [dist_comm pa q0,dist_comm a c];exact hdist_ac) he2_a)
   (by rw [hc_ang2.2.2.2];exact hunit_inner_eq (by rw [dist_comm pa q0,dist_comm a c];exact hdist_ac) hdist_cd (by rw [dist_comm pa q1,dist_comm a d];exact hdist_ad))
   (by rw [hc_ang3.2.2.2];exact hunit_inner_eq hdist_cd (by rw [dist_comm pb q0,dist_comm b c];exact hdist_bc) hdist_bd)
   (by rw [hc_ang4.2.2.2];exact hunit_inner_eq (by rw [dist_comm pb q0,dist_comm b c];exact hdist_bc) he4_c (by rw [dist_comm pb e4,dist_comm b e];exact he4_b))
   (Or.inr ⟨huc_det01,huc_det12,huc_det23,huc_det34⟩)
 have htri_to_cone : ∀ {o u v y : E2},u ≠ o -> v ≠ o →
     (∃ r0 r1 r2 : ℝ,0 < r0 /\ 0 < r1 /\ 0 < r2 /\ r0+r1+r2=1 /\ y=r0•o+r1•u+r2•v) →
     ∃ s r : ℝ,0 < s /\ 0 < r /\ y - o=s•(‖u - o‖⁻¹•(u - o))+r•(‖v - o‖⁻¹•(v - o)) := by
   rintro o u v y huo hvo ⟨r0,r1,r2,_,hr1,hr2,hsum,rfl⟩
   refine ⟨r1*‖u - o‖,r2*‖v - o‖,mul_pos hr1 (norm_pos_iff.mpr (snz huo)),
     mul_pos hr2 (norm_pos_iff.mpr (snz hvo)),?_⟩
   have h1 : (r0•o+r1•u+r2•v) - o=r1•(u - o)+r2•(v - o) := by
     calc (r0•o+r1•u+r2•v) - o=(r0•o+r1•u+r2•v) - (r0+r1+r2)•o := by rw [hsum,one_smul]
       _=_ := by rw [add_smul,add_smul,smul_sub,smul_sub];abel
   rw [h1,mul_smul,mul_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr (snz huo)),
     smul_inv_smul₀ (norm_ne_zero_iff.mpr (snz hvo))]
 have hdisj_23 : Disjoint (S2) (S3) := by
   rw [Set.disjoint_left];intro y hy2 hy3
   have ⟨s,r,hs,hr,h2⟩ := htri_to_cone (y := y) he2_c_ne hq0a_ne.symm (by
     rcases hint_F2 y hy2 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a2,a0,ha1,ha2,ha0,by linarith,by abel⟩)
   have ⟨s',r',hs',hr',h3⟩ := htri_to_cone (y := y) hq10_ne hq0b_ne.symm (hint_F3 y hy3)
   exact hchain_c.1 0 2 (by decide) s r s' r' hs hr hs' hr' (h2.symm.trans h3)
 have hdisj_05 : Disjoint (S0) (S5) := by
   rw [Set.disjoint_left];intro y hy0 hy5
   have ⟨s,r,hs,hr,h0⟩ := htri_to_cone (y := y) hq0a_ne.symm hq10_ne (by
     rcases hint_F0 y hy0 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a0,a2,a1,ha0,ha2,ha1,by linarith,by abel⟩)
   have ⟨s',r',hs',hr',h5⟩ := htri_to_cone (y := y) hq0b_ne.symm he4_c_ne (by
     rcases hint_F5 y hy5 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a0,a2,ha1,ha0,ha2,by linarith,by abel⟩)
   exact hchain_c.1 1 3 (by decide) s r s' r' hs hr hs' hr' (h0.symm.trans h5)
 have hdisj_25 : Disjoint (S2) (S5) := by
   rw [Set.disjoint_left];intro y hy2 hy5
   have ⟨s,r,hs,hr,h2⟩ := htri_to_cone (y := y) he2_c_ne hq0a_ne.symm (by
     rcases hint_F2 y hy2 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a2,a0,ha1,ha2,ha0,by linarith,by abel⟩)
   have ⟨s',r',hs',hr',h5⟩ := htri_to_cone (y := y) hq0b_ne.symm he4_c_ne (by
     rcases hint_F5 y hy5 with ⟨a0,a1,a2,ha0,ha1,ha2,hsum,rfl⟩
     exact ⟨a1,a0,a2,ha1,ha0,ha2,by linarith,by abel⟩)
   exact hchain_c.1 0 3 (by decide) s r s' r' hs hr hs' hr' (h2.symm.trans h5)
 obtain ⟨hdisj_13,hdisj_04,hdisj_14,hdist_pa_e3,hdist_pb_e1⟩ :=
   bipyramid_4cone_d hl0 hl1 hl2 hl hs hli hb hdet_cd_a hdet_cd_b hda_ne hdb_ne hdc_ne hed_ne
     hq1a_ne hq1b_ne hq10_ne he1_d_ne he3_d_ne hdist_cd hdist_ad hdist_ac hdist_bd hdist_bc
     he1_a he1_d he2_a he3_b he3_d he4_b hd_ad_e1 hd_bd_e3 hint_F0 hint_F1 hint_F3 hint_F4
 have htri_c_a : Real.arccos (inner ℝ ucA3 ucE3) <
     Real.arccos (inner ℝ ucA3 ucD3)+Real.arccos (inner ℝ ucD3 ucB3)+Real.arccos (inner ℝ ucB3 ucE3) := by
   have h1 := spherical_angle_tri_lt (norm_unit_vec (snz hca_ne.symm))
     (norm_unit_vec (snz hdc_ne)) (norm_unit_vec (snz hec_ne))
     (linearIndependent_unit_3 (snz hca_ne.symm) (snz hdc_ne) (snz hec_ne) hli_c_ade)
   have h2 := spherical_angle_tri_lt (norm_unit_vec (snz hdc_ne))
     (norm_unit_vec (snz hcb_ne.symm)) (norm_unit_vec (snz hec_ne))
     (by
       have hli' : LinearIndependent ℝ ![d - c,b - c,e - c] := by
         let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
         have hcomp := hli_c_bde.comp σ σ.injective
         rwa [show ![b - c,d - c,e - c] ∘ σ=![d - c,b - c,e - c] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp
       exact linearIndependent_unit_3 (snz hdc_ne) (snz hcb_ne.symm) (snz hec_ne) hli')
   dsimp only [ucA3,ucD3,ucB3,ucE3];linarith
 have htri_c_b : Real.arccos (inner ℝ ucE3 ucB3) <
     Real.arccos (inner ℝ ucE3 ucA3)+Real.arccos (inner ℝ ucA3 ucD3)+Real.arccos (inner ℝ ucD3 ucB3) := by
   have h1 := spherical_angle_tri_lt (norm_unit_vec (snz hec_ne))
     (norm_unit_vec (snz hdc_ne)) (norm_unit_vec (snz hcb_ne.symm))
     (by
       have hli' : LinearIndependent ℝ ![e - c,d - c,b - c] := by
         let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
         have hcomp := hli_c_bde.comp σ σ.injective
         rwa [show ![b - c,d - c,e - c] ∘ σ=![e - c,d - c,b - c] by ext i;fin_cases i <;> simp [σ,Equiv.swap_apply_def]] at hcomp
       exact linearIndependent_unit_3 (snz hec_ne) (snz hdc_ne) (snz hcb_ne.symm) hli')
   have h2 := spherical_angle_tri_lt (norm_unit_vec (snz hec_ne))
     (norm_unit_vec (snz hca_ne.symm)) (norm_unit_vec (snz hdc_ne))
     (by
       have hli' : LinearIndependent ℝ ![e - c,a - c,d - c] := by
         let σ : Fin 3 -> Fin 3 := ![2,0,1]
         have hcomp := hli_c_ade.comp σ (by intro i j h;fin_cases i <;> fin_cases j <;> simp [σ] at h ⊢)
         rwa [show ![a - c,d - c,e - c] ∘ σ=![e - c,a - c,d - c] by ext i;fin_cases i <;> simp [σ]] at hcomp
       exact linearIndependent_unit_3 (snz hec_ne) (snz hca_ne.symm) (snz hdc_ne) hli')
   dsimp only [ucA3,ucD3,ucB3,ucE3];linarith
 have hdist_pa_e4 : ‖pa - e1‖^2 < ‖pa - e4‖^2 := by
   have h1 : ‖pa - e1‖=‖a - e‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pa e1,dist_comm a e];exact he1_a
   rw [h1]
   refine dist_sq_lt_of_cos_lt hq0a_ne.symm he4_c_ne
     (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pa q0,dist_comm a c];exact hdist_ac)
     (by simpa [dist_eq_norm] using he4_c)
     hchain_c.2.1 (by change inner ℝ ucA3 ucE3=_;rw [real_inner_comm ucE3 ucA3,← hc_ang1.2.2.2]) ?_
   have hcomm : inner ℝ ucE3 ucA3=inner ℝ ucA3 ucE3 := real_inner_comm _ _
   exact cos_lt_cos_of_unfolded hc_ang1.2.1 hc_ang1.2.2.1 (by linarith [hc_ang2.2.1,hc_ang3.2.1,hc_ang4.2.1])
     (by linarith [hc_ang1.2.1]) (by rw [hcomm];exact htri_c_a) (by linarith)
 have hdist_pb_e2 : ‖pb - e3‖^2 < ‖pb - e2‖^2 := by
   have h1 : ‖pb - e3‖=‖e - b‖ := by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pb e3];exact he3_b
   rw [h1,norm_sub_rev pb e2]
   refine dist_sq_lt_of_cos_lt he2_c_ne hq0b_ne.symm
     (by simpa [dist_eq_norm] using he2_c)
     (by rw [← dist_eq_norm,← dist_eq_norm,dist_comm pb q0,dist_comm b c];exact hdist_bc)
     hchain_c.2.2 (by change inner ℝ ucE3 ucB3=_;rw [real_inner_comm ucB3 ucE3,← hc_ang4.2.2.2]) ?_
   have hcomm : inner ℝ ucB3 ucE3=inner ℝ ucE3 ucB3 := real_inner_comm _ _
   exact cos_lt_cos_of_unfolded hc_ang4.2.1 hc_ang4.2.2.1 (by linarith [hc_ang1.2.1,hc_ang2.2.1,hc_ang3.2.1])
     (by linarith [hc_ang4.2.1]) (by rw [hcomm];exact htri_c_b) (by linarith)
 obtain ⟨hdist_q0_e1,hdist_q1_e2,hdist_q0_e3,hdist_q1_e4⟩ :=
   bipyramid_voronoi_3cones hli_a_cde hli_b_cde hdet_cd_a hdet_cd_b hdet_ad_c hdet_ac_d hdet_bd_c hdet_bc_d
     hca_ne hda_ne hea_ne hcb_ne hdb_ne heb_ne hq1a_ne hq0a_ne hq1b_ne hq0b_ne he1_a_ne he2_a_ne he3_b_ne he4_b_ne
     hdist_cd hdist_ad hdist_ac hdist_bd hdist_bc he1_a he1_d he2_a he2_c he3_b he3_d he4_b he4_c
     hd_ad_e1 hd_ac_e2 hd_bd_e3 hd_bc_e4
 have hdisj_15 : Disjoint (S1) (S5) := by
   rw [Set.disjoint_left];intro y hy1 hy5
   exact voronoi_bisector_disjoint hdist_pa_e4 hdist_q1_e4 hdist_pb_e1 hdist_q0_e1 y y
     (hint_F1 y hy1) (hint_F5 y hy5) rfl
 have hdisj_24 : Disjoint (S2) (S4) := by
   rw [Set.disjoint_left];intro y hy2 hy4
   exact voronoi_bisector_disjoint hdist_pa_e3 hdist_q0_e3 hdist_pb_e2 hdist_q1_e2 y y
     (hint_F2 y hy2) (hint_F4 y hy4) rfl
 exact ⟨hdisj_01,hdisj_02,hdisj_03,hdisj_04,hdisj_05,
   hdisj_12,hdisj_13,hdisj_14,hdisj_15,
   hdisj_23,hdisj_24,hdisj_25,
   hdisj_34,hdisj_35,hdisj_45⟩
private lemma unfold_bipyramid {a b c d e : E3} {l0_ l1_ l2_ s : ℝ}
   (hl0 : 0 < l0_) (hl1 : 0 < l1_) (hl2 : 0 < l2_) (hl : l0_+l1_+l2_=1) (hs : 0 < s)
   (hli : LinearIndependent ℝ ![d - c,e - c,a - (c+l1_•(d - c)+l2_•(e - c))])
   (hb : b - (c+l1_•(d - c)+l2_•(e - c))=(-s)•(a - (c+l1_•(d - c)+l2_•(e - c)))) :
   HasNonOverlappingEdgeUnfolding (convexHull ℝ ({a,b,c,d,e} : Set E3)) := by
 classical
 let P : Set E3 := convexHull ℝ ({a,b,c,d,e} : Set E3)
 let p : E3 := c+l1_•(d - c)+l2_•(e - c)
 obtain ⟨cx,cy,cz,hcoord,hXd,hYd,hZd,hXe,hYe,hZe,hXa,hYa,hZa,hXb,hYb,hZb⟩ :=
   bipyramid_coords_exist hli hb
 let X : E3 -> ℝ := fun q => cx (q - c)
 let Y : E3 -> ℝ := fun q => cy (q - c)
 let Z : E3 -> ℝ := fun q => cz (q - c)
 change ∀ q : E3,q=c+X q•(d - c)+Y q•(e - c)+Z q•(a - p) at hcoord
 change X d=1 at hXd;change Y d=0 at hYd;change Z d=0 at hZd
 change X e=0 at hXe;change Y e=1 at hYe;change Z e=0 at hZe
 change X a=l1_ at hXa;change Y a=l2_ at hYa;change Z a=1 at hZa
 change X b=l1_ at hXb;change Y b=l2_ at hYb;change Z b=-s at hZb
 have hXc : X c=0 := by simp [X]
 have hYc : Y c=0 := by simp [Y]
 have hZc : Z c=0 := by simp [Z]
 have hac_eq : a - c=l1_•(d - c)+l2_•(e - c)+(a - p) := by dsimp only [p];abel
 have hbc_eq : b - c=l1_•(d - c)+l2_•(e - c)+(-s)•(a - p) := by
   have : b - c=(p - c)+(b - p) := by abel
   rw [this,hb];dsimp only [p];abel
 let g0 : E3 -> ℝ := fun q => Y q - l2_*Z q
 let g1 : E3 -> ℝ := fun q => 1 - X q - Y q - l0_*Z q
 let g2 : E3 -> ℝ := fun q => X q - l1_*Z q
 let g3 : E3 -> ℝ := fun q => s*Y q+l2_*Z q
 let g4 : E3 -> ℝ := fun q => s*(1 - X q - Y q)+l0_*Z q
 let g5 : E3 -> ℝ := fun q => s*X q+l1_*Z q
 let F : Fin 6 -> Set E3 := ![{q ∈ P | g0 q=0},{q ∈ P | g1 q=0},{q ∈ P | g2 q=0},
   {q ∈ P | g3 q=0},{q ∈ P | g4 q=0},{q ∈ P | g5 q=0}]
 let E03 : Set E3 := F 0 ∩ F 3
 let E01 : Set E3 := F 0 ∩ F 1
 let E02 : Set E3 := F 0 ∩ F 2
 let E34 : Set E3 := F 3 ∩ F 4
 let E35 : Set E3 := F 3 ∩ F 5
 let U : Set (Set E3) := {E03,E01,E02,E34,E35}
 have hhrep := bipyramid_hrep hl0 hl1 hl2 hl hs hli hb cx cy cz hcoord hXd hYd hZd hXe hYe hZe hXa hYa hZa hXb hYb hZb
 change (∀ q : E3,q ∈ P ↔ 0 <= g0 q /\ 0 <= g1 q /\ 0 <= g2 q /\ 0 <= g3 q /\ 0 <= g4 q /\ 0 <= g5 q) ∧
   LinearIndependent ℝ ![c - a,d - a,e - a] ∧
   LinearIndependent ℝ ![c - b,d - b,e - b] ∧
   LinearIndependent ℝ ![d - c,a - c] ∧
   LinearIndependent ℝ ![d - c,b - c] ∧
   (∀ k : Fin 6,F k ∈ faces P 2) ∧
   (∀ q ∈ F 0,q=(1 - X q - l0_*Z q - l2_*Z q)•c+(X q - l1_*Z q)•d+Z q•a) ∧
   (∀ q ∈ F 1,q=(X q - l1_*Z q)•d+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 2,q=(1 - X q - Y q - l0_*Z q)•c+(Y q - l2_*Z q)•e+Z q•a) ∧
   (∀ q ∈ F 3,q=(g4 q / s)•c+(g5 q / s)•d+((-Z q) / s)•b) ∧
   (∀ q ∈ F 4,q=(g5 q / s)•d+(g3 q / s)•e+((-Z q) / s)•b) ∧
   (∀ q ∈ F 5,q=(g4 q / s)•c+(g3 q / s)•e+((-Z q) / s)•b) at hhrep
 obtain ⟨hmemP_iff,hli_a_cde,hli_b_cde,hli_cd_ca,hli_cd_cb,hF_mem,
     hF0_repr,hF1_repr,hF2_repr,hF3_repr,hF4_repr,hF5_repr⟩ := hhrep
 have hF_inj : Function.Injective F := bipyramid_F_inj hl0 hl1 hl2 hl hs cx cy cz hXd hYd hZd hXa hYa hZa
 have hfaces2_eq : ∀ G ∈ faces P 2,∃ k : Fin 6,G=F k :=
   bipyramid_faces hl0 hl1 hl2 hl hs hli hb cx cy cz hcoord hXd hYd hZd hXe hYe hZe hXa hYa hZa hXb hYb hZb
 have hedges := bipyramid_edges hl0 hl1 hl2 hl hs hli hb cx cy cz hcoord hXd hYd hZd hXe hYe hZe hXa hYa hZa hXb hYb hZb
 change U ⊆ faces P 1 ∧
   (∀ i j : Fin 6,F i ∩ F j ∈ U ↔
     (i=0 /\ (j=1 \/ j=2 \/ j=3)) \/ (j=0 /\ (i=1 \/ i=2 \/ i=3)) ∨
     (i=3 /\ (j=4 \/ j=5)) \/ (j=3 /\ (i=4 \/ i=5))) ∧
   (∀ z ∈ E03,∃ t : ℝ,z=(1 - t)•c+t•d) ∧
   (∀ z ∈ E01,∃ t : ℝ,z=(1 - t)•a+t•d) ∧
   (∀ z ∈ E02,∃ t : ℝ,z=(1 - t)•a+t•c) ∧
   (∀ z ∈ E34,∃ t : ℝ,z=(1 - t)•b+t•d) ∧
   (∀ z ∈ E35,∃ t : ℝ,z=(1 - t)•b+t•c) at hedges
 obtain ⟨hU_sub,hmemU_iff,hE03_param,hE01_param,hE02_param,hE34_param,hE35_param⟩ := hedges
 have hv_memP : ∀ z ∈ ({a,b,c,d,e} : Set E3),z ∈ P := fun z hz => subset_convexHull ℝ _ hz
 have hli_coeff : ∀ r1_ r2_ r3 : ℝ,r1_•(d - c)+r2_•(e - c)+r3•(a - p)=0 →
     r1_=0 /\ r2_=0 /\ r3=0 := fun r1_ r2_ r3 h => by
   have hsum : ∑ k : Fin 3,(![r1_,r2_,r3] k)•(![d - c,e - c,a - p] k)=0 := by
     rw [Fin.sum_univ_three];simpa [add_assoc] using h
   exact ⟨by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 0,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 1,
     by simpa using Fintype.linearIndependent_iff.mp hli ![r1_,r2_,r3] hsum 2⟩
 have hli_pair_of_3 : ∀ {u v w : E3},LinearIndependent ℝ ![u,v,w] →
     LinearIndependent ℝ ![u,v] /\ LinearIndependent ℝ ![u,w] /\ LinearIndependent ℝ ![v,w] ∧
     u ≠ 0 /\ v ≠ 0 /\ w ≠ 0 := by
   intro u v w hl3
   refine ⟨?_,?_,?_,hl3.ne_zero 0,hl3.ne_zero 1,hl3.ne_zero 2⟩
   · let f : Fin 2 -> Fin 3 := ![0,1]
     have hc := hl3.comp f (by intro i j h;fin_cases i <;> fin_cases j <;> simp [f] at h ⊢)
     have heq : ![u,v,w] ∘ f=![u,v] := by ext i;fin_cases i <;> simp [f]
     rwa [heq] at hc
   · let f : Fin 2 -> Fin 3 := ![0,2]
     have hc := hl3.comp f (by intro i j h;fin_cases i <;> fin_cases j <;> simp [f] at h ⊢)
     have heq : ![u,v,w] ∘ f=![u,w] := by ext i;fin_cases i <;> simp [f]
     rwa [heq] at hc
   · let f : Fin 2 -> Fin 3 := ![1,2]
     have hc := hl3.comp f (by intro i j h;fin_cases i <;> fin_cases j <;> simp [f] at h ⊢)
     have heq : ![u,v,w] ∘ f=![v,w] := by ext i;fin_cases i <;> simp [f]
     rwa [heq] at hc
 have hca_ne : c ≠ a := sub_ne_zero.mp (hli_pair_of_3 hli_a_cde).2.2.2.1
 have hda_ne : d ≠ a := sub_ne_zero.mp (hli_pair_of_3 hli_a_cde).2.2.2.2.1
 have hea_ne : e ≠ a := sub_ne_zero.mp (hli_pair_of_3 hli_a_cde).2.2.2.2.2
 have hcb_ne : c ≠ b := sub_ne_zero.mp (hli_pair_of_3 hli_b_cde).2.2.2.1
 have hdb_ne : d ≠ b := sub_ne_zero.mp (hli_pair_of_3 hli_b_cde).2.2.2.2.1
 have heb_ne : e ≠ b := sub_ne_zero.mp (hli_pair_of_3 hli_b_cde).2.2.2.2.2
 have hdc_ne : d ≠ c := sub_ne_zero.mp (hli.ne_zero 0)
 have hec_ne : e ≠ c := sub_ne_zero.mp (hli.ne_zero 1)
 have hed_ne : e ≠ d := fun h => by have ⟨h1,_,_⟩ := hli_coeff (-1) 1 0 (by simp [h]);linarith
 have hli_ad_ae : LinearIndependent ℝ ![d - a,e - a] := (hli_pair_of_3 hli_a_cde).2.2.1
 have hli_ac_ae : LinearIndependent ℝ ![c - a,e - a] := (hli_pair_of_3 hli_a_cde).2.1
 have hli_bd_be : LinearIndependent ℝ ![d - b,e - b] := (hli_pair_of_3 hli_b_cde).2.2.1
 have hli_bc_be : LinearIndependent ℝ ![c - b,e - b] := (hli_pair_of_3 hli_b_cde).2.1
 let q0 : E2 := 0
 let q1 : E2 := WithLp.toLp 2 ![‖d - c‖,0]
 let nUp : E2 := WithLp.toLp 2 ![0,1]
 let nDn : E2 := WithLp.toLp 2 ![0,-1]
 have hq1_norm : ‖q1 - q0‖=‖d - c‖ := by
   rw [sub_zero];have hsq : ‖q1‖^2=‖d - c‖^2 := by rw [norm_sq_e2];simp [q1]
   nlinarith [norm_nonneg q1,norm_nonneg (d - c)]
 have hnUp_norm : ‖nUp‖=1 := by
   have hsq : ‖nUp‖^2=1 := by rw [norm_sq_e2];simp [nUp]
   nlinarith [norm_nonneg nUp]
 have hnDn_norm : ‖nDn‖=1 := by
   have hsq : ‖nDn‖^2=1 := by rw [norm_sq_e2];simp [nDn]
   nlinarith [norm_nonneg nDn]
 have hnUp_orth : inner ℝ (‖q1 - q0‖⁻¹•(q1 - q0)) nUp=0 := by rw [inner_smul_left,inner_e2];simp [q0,q1,nUp]
 have hnDn_orth : inner ℝ (‖q1 - q0‖⁻¹•(q1 - q0)) nDn=0 := by rw [inner_smul_left,inner_e2];simp [q0,q1,nDn]
 let φ0 : E3 -> E2 := frameMap c d a q0 q1 nUp
 let φ3 : E3 -> E2 := frameMap c d b q0 q1 nDn
 obtain ⟨hφ0_c,hφ0_d,hφ0_an,hφ0_isom,hφ0_aff⟩ :=
   frameMap_props hdc_ne (noncollinear_of_li2 hli_cd_ca) hq1_norm hnUp_norm hnUp_orth
 change φ0 c=q0 at hφ0_c;change φ0 d=q1 at hφ0_d
 change ∀ r t u : ℝ,r+t+u=1 -> φ0 (r•c+t•d+u•a)=r•φ0 c+t•φ0 d+u•φ0 a at hφ0_aff
 obtain ⟨hφ3_c,hφ3_d,hφ3_bn,hφ3_isom,hφ3_aff⟩ :=
   frameMap_props hdc_ne (noncollinear_of_li2 hli_cd_cb) hq1_norm hnDn_norm hnDn_orth
 change φ3 c=q0 at hφ3_c;change φ3 d=q1 at hφ3_d
 change ∀ r t u : ℝ,r+t+u=1 -> φ3 (r•c+t•d+u•b)=r•φ3 c+t•φ3 d+u•φ3 b at hφ3_aff
 let pa : E2 := φ0 a
 let pb : E2 := φ3 b
 have hpa_y : 0 < pa 1 := by
   have : inner ℝ (pa - q0) nUp=pa 1 := by rw [inner_e2];simp [q0,nUp]
   linarith [hφ0_an]
 have hpb_y : pb 1 < 0 := by
   have : inner ℝ (pb - q0) nDn=-(pb 1) := by rw [inner_e2];simp [q0,nDn]
   linarith [hφ3_bn]
 have hdc_pos : 0 < ‖d - c‖ := norm_pos_iff.mpr (snz hdc_ne)
 have hdet_cd_a : 0 < det2 (q1 - q0) (pa - q0) := by
   have : det2 (q1 - q0) (pa - q0)=‖d - c‖*pa 1 := by unfold det2;simp [q0,q1]
   rw [this];exact mul_pos hdc_pos hpa_y
 have hdet_cd_b : det2 (q1 - q0) (pb - q0) < 0 := by
   have : det2 (q1 - q0) (pb - q0)=‖d - c‖*pb 1 := by unfold det2;simp [q0,q1]
   rw [this];exact mul_neg_of_pos_of_neg hdc_pos hpb_y
 have hdist_cd : dist q1 q0=dist d c := by simp only [dist_eq_norm,hq1_norm]
 have hdist_ad : dist q1 pa=dist d a := by
   rw [← hφ0_d];exact hφ0_isom d a (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hdist_ac : dist q0 pa=dist c a := by
   rw [← hφ0_c];exact hφ0_isom c a (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hdist_bd : dist q1 pb=dist d b := by
   rw [← hφ3_d];exact hφ3_isom d b (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hdist_bc : dist q0 pb=dist c b := by
   rw [← hφ3_c];exact hφ3_isom c b (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
 have hq1a_ne : q1 ≠ pa := fun h => hda_ne (dist_eq_zero.mp (by rw [← hdist_ad,h,dist_self]))
 have hq0a_ne : q0 ≠ pa := fun h => hca_ne (dist_eq_zero.mp (by rw [← hdist_ac,h,dist_self]))
 have hq1b_ne : q1 ≠ pb := fun h => hdb_ne (dist_eq_zero.mp (by rw [← hdist_bd,h,dist_self]))
 have hq0b_ne : q0 ≠ pb := fun h => hcb_ne (dist_eq_zero.mp (by rw [← hdist_bc,h,dist_self]))
 have hq10_ne : q1 ≠ q0 := fun h => hdc_ne (dist_eq_zero.mp (by rw [← hdist_cd,h,dist_self]))
 have hdet_ad_c : det2 (q1 - pa) (q0 - pa)=-det2 (q1 - q0) (pa - q0) := by unfold det2;simp;ring
 have hdet_ac_d : det2 (q0 - pa) (q1 - pa)=det2 (q1 - q0) (pa - q0) := by unfold det2;simp;ring
 have hdet_bd_c : det2 (q1 - pb) (q0 - pb)=-det2 (q1 - q0) (pb - q0) := by unfold det2;simp;ring
 have hdet_bc_d : det2 (q0 - pb) (q1 - pb)=det2 (q1 - q0) (pb - q0) := by unfold det2;simp;ring
 let n1 := outwardNormal pa q1 q0
 let n2 := outwardNormal pa q0 q1
 let n4 := outwardNormal pb q1 q0
 let n5 := outwardNormal pb q0 q1
 obtain ⟨hn1_norm,hn1_orth,_⟩ := outwardNormal_props hq1a_ne (by rw [hdet_ad_c];linarith)
 obtain ⟨hn2_norm,hn2_orth,_⟩ := outwardNormal_props hq0a_ne (by rw [hdet_ac_d];linarith)
 obtain ⟨hn4_norm,hn4_orth,_⟩ := outwardNormal_props hq1b_ne (by rw [hdet_bd_c];linarith)
 obtain ⟨hn5_norm,hn5_orth,_⟩ := outwardNormal_props hq0b_ne (by rw [hdet_bc_d];linarith)
 let φ1 : E3 -> E2 := frameMap a d e pa q1 n1
 let φ2 : E3 -> E2 := frameMap a c e pa q0 n2
 let φ4 : E3 -> E2 := frameMap b d e pb q1 n4
 let φ5 : E3 -> E2 := frameMap b c e pb q0 n5
 obtain ⟨hφ1_a,hφ1_d,hφ1_en,hφ1_isom,hφ1_aff⟩ :=
   frameMap_props hda_ne (noncollinear_of_li2 hli_ad_ae) (by simpa [dist_eq_norm] using hdist_ad) hn1_norm hn1_orth
 change φ1 a=pa at hφ1_a;change φ1 d=q1 at hφ1_d
 change ∀ r t u : ℝ,r+t+u=1 -> φ1 (r•a+t•d+u•e)=r•φ1 a+t•φ1 d+u•φ1 e at hφ1_aff
 obtain ⟨hφ2_a,hφ2_c,hφ2_en,hφ2_isom,hφ2_aff⟩ :=
   frameMap_props hca_ne (noncollinear_of_li2 hli_ac_ae) (by simpa [dist_eq_norm] using hdist_ac) hn2_norm hn2_orth
 change φ2 a=pa at hφ2_a;change φ2 c=q0 at hφ2_c
 change ∀ r t u : ℝ,r+t+u=1 -> φ2 (r•a+t•c+u•e)=r•φ2 a+t•φ2 c+u•φ2 e at hφ2_aff
 obtain ⟨hφ4_b,hφ4_d,hφ4_en,hφ4_isom,hφ4_aff⟩ :=
   frameMap_props hdb_ne (noncollinear_of_li2 hli_bd_be) (by simpa [dist_eq_norm] using hdist_bd) hn4_norm hn4_orth
 change φ4 b=pb at hφ4_b;change φ4 d=q1 at hφ4_d
 change ∀ r t u : ℝ,r+t+u=1 -> φ4 (r•b+t•d+u•e)=r•φ4 b+t•φ4 d+u•φ4 e at hφ4_aff
 obtain ⟨hφ5_b,hφ5_c,hφ5_en,hφ5_isom,hφ5_aff⟩ :=
   frameMap_props hcb_ne (noncollinear_of_li2 hli_bc_be) (by simpa [dist_eq_norm] using hdist_bc) hn5_norm hn5_orth
 change φ5 b=pb at hφ5_b;change φ5 c=q0 at hφ5_c
 change ∀ r t u : ℝ,r+t+u=1 -> φ5 (r•b+t•c+u•e)=r•φ5 b+t•φ5 c+u•φ5 e at hφ5_aff
 let e1 := φ1 e;let e2 := φ2 e;let e3 := φ4 e;let e4 := φ5 e
 let φ : Set E3 -> E3 -> E2 := fun G =>
   if G=F 0 then φ0 else if G=F 1 then φ1 else if G=F 2 then φ2 else
   if G=F 3 then φ3 else if G=F 4 then φ4 else φ5
 have hφ_eq0 : φ (F 0)=φ0 := if_pos rfl
 have hφ_eq1 : φ (F 1)=φ1 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq2 : φ (F 2)=φ2 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq3 : φ (F 3)=φ3 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),
     if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq4 : φ (F 4)=φ4 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),
     if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),if_pos rfl]
 have hφ_eq5 : φ (F 5)=φ5 := by
   dsimp only [φ];rw [if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),
     if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide)),if_neg (hF_inj.ne (by decide))]
 have hcomb_mem_span := @comb_mem_affineSpan3
 refine ⟨U,φ,hU_sub,?_,?_,?_,?_⟩
 · -- 1. Dual graph is double-star tree on Fin 6
   let eF : Fin 6 ≃ faces P 2 :=
     Equiv.ofBijective (fun k => ⟨F k,hF_mem k⟩)
       ⟨fun i j h => hF_inj (congrArg Subtype.val h),fun ⟨G,hG⟩ => by obtain ⟨k,rfl⟩ := hfaces2_eq G hG;exact ⟨k,rfl⟩⟩
   let iso : SimpleGraph.Iso
       (SimpleGraph.fromRel (fun i j : Fin 6 =>
         (i=0 /\ (j=1 \/ j=2 \/ j=3)) \/ (j=0 /\ (i=1 \/ i=2 \/ i=3)) ∨
         (i=3 /\ (j=4 \/ j=5)) \/ (j=3 /\ (i=4 \/ i=5))))
       (SimpleGraph.fromRel (fun G H : faces P 2 => (G : Set E3) ∩ H ∈ U)) := {
     toEquiv := eF
     map_rel_iff' := fun {i j} => by
       rw [SimpleGraph.fromRel_adj,SimpleGraph.fromRel_adj,eF.injective.ne_iff]
       change (i ≠ j /\ (F i ∩ F j ∈ U \/ F j ∩ F i ∈ U)) ↔ _
       rw [hmemU_iff i j,hmemU_iff j i] }
   exact iso.isTree_iff.mp double_star_isTree_fin6
 · -- 2. Isometry on each facet
   intro G hG x hx y hy;obtain ⟨k,rfl⟩ := hfaces2_eq G hG
   have hfin6 : ∀ k : Fin 6,k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5 := fun k => by fin_cases k <;> simp
   rcases hfin6 k with rfl | rfl | rfl | rfl | rfl | rfl
   · rw [hφ_eq0]
     exact hφ0_isom x y (hcomb_mem_span (by linear_combination -Z x*hl) (hF0_repr x hx)) (hcomb_mem_span (by linear_combination -Z y*hl) (hF0_repr y hy))
   · rw [hφ_eq1]
     have hsub : ∀ z ∈ F 1,z ∈ affineSpan ℝ ({a,d,e} : Set E3) := fun z hz => by
       have h1 : 1 - X z - Y z=l0_*Z z := by have := hz.2;dsimp only [g1] at this;linarith
       have hceq : z=Z z•a+(X z - l1_*Z z)•d+(Y z - l2_*Z z)•e := by
         conv_lhs => rw [hF1_repr z hz]
         abel
       exact hcomb_mem_span (by linear_combination -h1 - Z z*hl) hceq
     exact hφ1_isom x y (hsub x hx) (hsub y hy)
   · rw [hφ_eq2]
     have hsub : ∀ z ∈ F 2,z ∈ affineSpan ℝ ({a,c,e} : Set E3) := fun z hz => by
       have h2 : X z=l1_*Z z := by have := hz.2;dsimp only [g2] at this;linarith
       have hceq : z=Z z•a+(1 - X z - Y z - l0_*Z z)•c+(Y z - l2_*Z z)•e := by
         conv_lhs => rw [hF2_repr z hz]
         abel
       exact hcomb_mem_span (by linear_combination -h2 - Z z*hl) hceq
     exact hφ2_isom x y (hsub x hx) (hsub y hy)
   · rw [hφ_eq3]
     have hsub : ∀ z ∈ F 3,z ∈ affineSpan ℝ ({c,d,b} : Set E3) := fun z hz => by
       have h3 : s*Y z+l2_*Z z=0 := hz.2
       exact hcomb_mem_span (by dsimp only [g4,g5];field_simp [hs.ne'];linear_combination Z z*hl - h3) (hF3_repr z hz)
     exact hφ3_isom x y (hsub x hx) (hsub y hy)
   · rw [hφ_eq4]
     have hsub : ∀ z ∈ F 4,z ∈ affineSpan ℝ ({b,d,e} : Set E3) := fun z hz => by
       have h4 : s*(1 - X z - Y z)+l0_*Z z=0 := hz.2
       have hceq : z=((-Z z) / s)•b+(g5 z / s)•d+(g3 z / s)•e := by
         conv_lhs => rw [hF4_repr z hz]
         abel
       exact hcomb_mem_span (by dsimp only [g3,g5];field_simp [hs.ne'];linear_combination Z z*hl - h4) hceq
     exact hφ4_isom x y (hsub x hx) (hsub y hy)
   · rw [hφ_eq5]
     have hsub : ∀ z ∈ F 5,z ∈ affineSpan ℝ ({b,c,e} : Set E3) := fun z hz => by
       have h5 : s*X z+l1_*Z z=0 := hz.2
       have hceq : z=((-Z z) / s)•b+(g4 z / s)•c+(g3 z / s)•e := by
         conv_lhs => rw [hF5_repr z hz]
         abel
       exact hcomb_mem_span (by dsimp only [g3,g4];field_simp [hs.ne'];linear_combination Z z*hl - h5) hceq
     exact hφ5_isom x y (hsub x hx) (hsub y hy)
 · -- 3. Gluing along the 5 uncut edges
   intro G hG H hH hGH x hx
   obtain ⟨i,rfl⟩ := hfaces2_eq G hG;obtain ⟨j,rfl⟩ := hfaces2_eq H hH
   have hg03 : ∀ z ∈ E03,φ0 z=φ3 z := fun z hz => by
     obtain ⟨t,rfl⟩ := hE03_param z hz
     rw [show φ0 _=(1 - t)•φ0 c+t•φ0 d from frameMap_aff_linear _ _ _,
       show φ3 _=(1 - t)•φ3 c+t•φ3 d from frameMap_aff_linear _ _ _,hφ0_c,hφ0_d,hφ3_c,hφ3_d]
   have hg01 : ∀ z ∈ E01,φ0 z=φ1 z := fun z hz => by
     obtain ⟨t,rfl⟩ := hE01_param z hz
     rw [show φ0 _=(1 - t)•φ0 a+t•φ0 d from frameMap_aff_linear _ _ _,
       show φ1 _=(1 - t)•φ1 a+t•φ1 d from frameMap_aff_linear _ _ _,hφ0_d,hφ1_a,hφ1_d]
   have hg02 : ∀ z ∈ E02,φ0 z=φ2 z := fun z hz => by
     obtain ⟨t,rfl⟩ := hE02_param z hz
     rw [show φ0 _=(1 - t)•φ0 a+t•φ0 c from frameMap_aff_linear _ _ _,
       show φ2 _=(1 - t)•φ2 a+t•φ2 c from frameMap_aff_linear _ _ _,hφ0_c,hφ2_a,hφ2_c]
   have hg34 : ∀ z ∈ E34,φ3 z=φ4 z := fun z hz => by
     obtain ⟨t,rfl⟩ := hE34_param z hz
     rw [show φ3 _=(1 - t)•φ3 b+t•φ3 d from frameMap_aff_linear _ _ _,
       show φ4 _=(1 - t)•φ4 b+t•φ4 d from frameMap_aff_linear _ _ _,hφ3_d,hφ4_b,hφ4_d]
   have hg35 : ∀ z ∈ E35,φ3 z=φ5 z := fun z hz => by
     obtain ⟨t,rfl⟩ := hE35_param z hz
     rw [show φ3 _=(1 - t)•φ3 b+t•φ3 c from frameMap_aff_linear _ _ _,
       show φ5 _=(1 - t)•φ5 b+t•φ5 c from frameMap_aff_linear _ _ _,hφ3_c,hφ5_b,hφ5_c]
   have hadj := (hmemU_iff i j).mp hGH
   rcases hadj with ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
   · rw [hφ_eq0,hφ_eq1];exact hg01 x hx
   · rw [hφ_eq0,hφ_eq2];exact hg02 x hx
   · rw [hφ_eq0,hφ_eq3];exact hg03 x hx
   · rw [hφ_eq1,hφ_eq0];exact (hg01 x ⟨hx.2,hx.1⟩).symm
   · rw [hφ_eq2,hφ_eq0];exact (hg02 x ⟨hx.2,hx.1⟩).symm
   · rw [hφ_eq3,hφ_eq0];exact (hg03 x ⟨hx.2,hx.1⟩).symm
   · rw [hφ_eq3,hφ_eq4];exact hg34 x hx
   · rw [hφ_eq3,hφ_eq5];exact hg35 x hx
   · rw [hφ_eq4,hφ_eq3];exact (hg34 x ⟨hx.2,hx.1⟩).symm
   · rw [hφ_eq5,hφ_eq3];exact (hg35 x ⟨hx.2,hx.1⟩).symm
 · -- 4. Pairwise disjointness of all 15 open triangle pairs
   have hints := bipyramid_int_coords hl0 hl1 hl2 hl hs cx cy cz hXd hYd hZd hXe hYe hZe hXa hYa hZa hXb hYb hZb hmemP_iff hF0_repr hF1_repr hF2_repr hF3_repr hF4_repr hF5_repr φ0 φ1 φ2 φ3 φ4 φ5 q0 q1 pa pb rfl rfl hφ0_c hφ0_d hφ0_aff hφ1_a hφ1_d hφ1_aff hφ2_a hφ2_c hφ2_aff hφ3_c hφ3_d hφ3_aff hφ4_b hφ4_d hφ4_aff hφ5_b hφ5_c hφ5_aff
   change (∀ y ∈ φ0 '' intrinsicInterior ℝ (F 0),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pa) ∧
     (∀ y ∈ φ1 '' intrinsicInterior ℝ (F 1),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q1+r2_•e1) ∧
     (∀ y ∈ φ2 '' intrinsicInterior ℝ (F 2),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pa+r1_•q0+r2_•e2) ∧
     (∀ y ∈ φ3 '' intrinsicInterior ℝ (F 3),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•q0+r1_•q1+r2_•pb) ∧
     (∀ y ∈ φ4 '' intrinsicInterior ℝ (F 4),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q1+r2_•e3) ∧
     (∀ y ∈ φ5 '' intrinsicInterior ℝ (F 5),∃ r0_ r1_ r2_ : ℝ,0 < r0_ /\ 0 < r1_ /\ 0 < r2_ /\ r0_+r1_+r2_=1 /\ y=r0_•pb+r1_•q0+r2_•e4) at hints
   obtain ⟨hint_F0,hint_F1,hint_F2,hint_F3,hint_F4,hint_F5⟩ := hints
   have he1_a : dist e1 pa=dist e a := by rw [← hφ1_a];exact hφ1_isom e a (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he1_d : dist e1 q1=dist e d := by rw [← hφ1_d];exact hφ1_isom e d (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he2_a : dist e2 pa=dist e a := by rw [← hφ2_a];exact hφ2_isom e a (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he2_c : dist e2 q0=dist e c := by rw [← hφ2_c];exact hφ2_isom e c (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he3_b : dist e3 pb=dist e b := by rw [← hφ4_b];exact hφ4_isom e b (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he3_d : dist e3 q1=dist e d := by rw [← hφ4_d];exact hφ4_isom e d (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he4_b : dist e4 pb=dist e b := by rw [← hφ5_b];exact hφ5_isom e b (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   have he4_c : dist e4 q0=dist e c := by rw [← hφ5_c];exact hφ5_isom e c (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
   obtain ⟨hdisj_01,hdisj_02,hdisj_03,hdisj_04,hdisj_05,
       hdisj_12,hdisj_13,hdisj_14,hdisj_15,
       hdisj_23,hdisj_24,hdisj_25,
       hdisj_34,hdisj_35,hdisj_45⟩ :=
     bipyramid_disjoint hl0 hl1 hl2 hl hs hli hb hli_a_cde hli_b_cde rfl rfl
       hpa_y hpb_y hdet_cd_a hdet_cd_b hdet_ad_c hdet_ac_d hdet_bd_c hdet_bc_d
       hca_ne hda_ne hea_ne hcb_ne hdb_ne heb_ne hdc_ne hec_ne hed_ne
       hq1a_ne hq0a_ne hq1b_ne hq0b_ne hq10_ne
       hdist_cd hdist_ad hdist_ac hdist_bd hdist_bc
       he1_a he1_d he2_a he2_c he3_b he3_d he4_b he4_c
       hφ1_en hφ2_en hφ4_en hφ5_en
       hint_F0 hint_F1 hint_F2 hint_F3 hint_F4 hint_F5
   intro G hG H hH hGH
   obtain ⟨i,rfl⟩ := hfaces2_eq G hG;obtain ⟨j,rfl⟩ := hfaces2_eq H hH
   have hij : i ≠ j := fun h => hGH (congrArg F h)
   let S_im : Fin 6 -> Set E2 := ![φ0 '' intrinsicInterior ℝ (F 0),φ1 '' intrinsicInterior ℝ (F 1),
     φ2 '' intrinsicInterior ℝ (F 2),φ3 '' intrinsicInterior ℝ (F 3),
     φ4 '' intrinsicInterior ℝ (F 4),φ5 '' intrinsicInterior ℝ (F 5)]
   have hφ_im : ∀ k : Fin 6,φ (F k) '' intrinsicInterior ℝ (F k)=S_im k := fun k => by
     have hfin6 : ∀ m : Fin 6,m=0 \/ m=1 \/ m=2 \/ m=3 \/ m=4 \/ m=5 := fun m => by fin_cases m <;> simp
     rcases hfin6 k with rfl | rfl | rfl | rfl | rfl | rfl
     · rw [hφ_eq0];rfl
     · rw [hφ_eq1];rfl
     · rw [hφ_eq2];rfl
     · rw [hφ_eq3];rfl
     · rw [hφ_eq4];rfl
     · rw [hφ_eq5];rfl
   rw [hφ_im i,hφ_im j]
   exact fin6_disjoint_all S_im hdisj_01 hdisj_02 hdisj_03 hdisj_04 hdisj_05
     hdisj_12 hdisj_13 hdisj_14 hdisj_15 hdisj_23 hdisj_24 hdisj_25 hdisj_34 hdisj_35 hdisj_45 i j hij
end OMA.P_opg_d_urers_conjecture_R1_H1
open OMA.P_opg_d_urers_conjecture_R1_H1 in
theorem OMA.solution : OMA.R_opg_d_urers_conjecture_R1.H1 := by
 intro S h4 h5 hint hirr
 have hcases : S.card=4 \/ S.card=5 := by omega
 rcases hcases with hcard4 | hcard5
 · exact unfold_card_four hcard4 hint
 · rcases classify_card_five hcard5 hint hirr with
     ⟨v0_,v1_,v2_,v3_,v4_,a,b,hSeq,hli,ha,hb,hab,hv2_⟩ |
     ⟨a,b,c,d,e,l0_,l1_,l2_,s,hSeq,hli,hl0,hl1,hl2,hl,hs,hb⟩
   · rw [hSeq]
     exact unfold_quad_pyramid hli ha hb hab hv2_
   · rw [hSeq]
     exact unfold_bipyramid hl0 hl1 hl2 hl hs hli hb
