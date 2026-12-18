import NodeOne261

/-!
# Boundary saddle for leading class zero

In a frame aligned with one angular root we compare the signs at
the other two using the binary resultant and the angular discriminant.
-/
open Set
noncomputable section
namespace Chambers.Node
open Chambers.Affine

def Rising (f : Coeff) (p : Plane) :=
  p ≠ 0 ∧ ang f p = 0 ∧ 0 < turn f p * radial f (p,0)

theorem Rising.push {f g : Coeff} {p : Plane} {M : Matrix2} {u : Plane}
    (h : Rising f p) (hp : Pushes M u f g) : Rising g (act M p) :=
  ⟨hp.act_ne h.1,by rw [hp.angular,h.2.1,mul_zero],hp.positive_ratio h.1 h.2.1 h.2.2⟩

theorem Rising.scale {f : Coeff} {p : Plane} (h : Rising f p) {s : ℝ} (hs : s ≠ 0) :
    Rising f (s • p) := by
  refine ⟨smul_ne_zero hs h.1,?_,?_⟩
  · rw [show ang f (s • p) = s^3 * ang f p by simp [ang,hom]; ring,h.2.1,mul_zero]
  · rw [turn_scale,radial_scale,mul_mul_mul_comm,←pow_two]
    exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ hs)) h.2.2

private theorem res_nonneg {f : Coeff} (h : leadingTag f = 0) :
    0 ≤ leadResultant f := by
  by_contra! he
  unfold leadResultant at he
  unfold leadingTag Binary.leadingClass at h
  simp only [ite_eq_left he] at h
  split at h <;> omega

theorem horizontal_rising {f : Coeff} :
    Rising f (1,0) ↔ f 9 = 0 ∧ 0 < kappa f * f 3 := by
  simp [Rising,ang,turn,radial,hom,kappa]

private theorem res_identity {f : Coeff} (h : f 9=0) :
    4*kappa f*leadResultant f =
      f 3*((f 10)^2*disc f - (2*kappa f*f 11-f 10*beta f)^2) := by
  simp [leadResultant,Binary.resultant,kappa,beta,disc,h]
  ring

theorem rising_delta {f : Coeff} (hr : Rising f (1,0))
    (hl : LeadingRegular f) (ht : leadingTag f = 0) : 0 < delta f := by
  obtain ⟨h9,hm⟩ := horizontal_rising.mp hr
  have hk : kappa f ≠ 0 := left_ne_zero_of_mul hm.ne'
  have h3 : f 3 ≠ 0 := right_ne_zero_of_mul hm.ne'
  have h10 : f 10 ≠ 0 := by
    intro he
    simp [kappa,he] at hm
    nlinarith only [hm,sq_nonneg (f 3)]
  have hR : 0 < leadResultant f := by
    apply lt_of_le_of_ne (res_nonneg ht)
    intro he
    have ha := (Binary.proportional_of_no_common ((leading_criterion _).mp hl) he.symm).1
    rw [h9,mul_zero,sub_zero] at ha
    exact mul_ne_zero h3 h10 ha
  rw [horizontal_delta h9]
  apply mul_pos (sq_pos_of_ne_zero hk)
  by_contra! he
  have hc := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f 10)) he
  have he' := congrArg (fun s : ℝ => s*f 3) (res_identity h9)
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f 3))
    (sub_nonpos.mpr (hc.trans (sq_nonneg (2*kappa f*f 11-f 10*beta f))))
  nlinarith only [he',mul_pos hm hR,hh]

private theorem at_root {f : Coeff} {x : ℝ} (h : f 9 = 0)
    (hr : kappa f*x^2+beta f*x-f 5 = 0) :
    ang f (x,1) = 0 ∧ radial f ((x,1),0) = (1+x^2)*(f 10*x+f 11) ∧
      turn f (x,1) = -(1+x^2)*(2*kappa f*x+beta f) := by
  unfold kappa beta at hr
  simp only [ang,radial,turn,kappa,beta,hom,h]
  refine ⟨?_,?_,?_⟩
  · linear_combination hr
  · linear_combination -x*hr
  · linear_combination 3*x*hr

private lemma crossing {f : Coeff} {x : ℝ} (h : f 9 = 0)
    (hr : kappa f*x^2+beta f*x-f 5 = 0)
    (hx : (2*kappa f*x+beta f)*(f 10*x+f 11) < 0) : Rising f (x,1) := by
  obtain ⟨ha,hb,hc⟩ := at_root h hr
  refine ⟨by simp,ha,?_⟩
  rw [hb,hc]
  have hp : 0 < (1+x^2)^2 := by positivity
  nlinarith only [mul_neg_of_pos_of_neg hp hx]

private theorem roots_nonzero {f : Coeff} {x : ℝ} (h : f 9 = 0)
    (hr : kappa f*x^2+beta f*x-f 5 = 0) (hl : LeadingRegular f) : f 10*x+f 11 ≠ 0 := by
  intro he
  apply hl (x,1) (by simp)
  apply Prod.ext
  · unfold kappa beta at hr
    simp only [hom,Prod.fst_zero]
    linear_combination x*he-hr
  · simp only [hom,Prod.snd_zero,h]
    linarith only [he]

private theorem rising_horiz {f : Coeff} (hl : LeadingRegular f)
    (ht : leadingTag f = 0) (hd : 0 < delta f) (h9 : f 9 = 0) : ∃ p, Rising f p := by
  have ha : f 3 ≠ 0 := by
    intro h; exact hl (1,0) (by simp) (by simp [hom,h9,h])
  rw [horizontal_delta h9] at hd
  have hk : kappa f ≠ 0 := by intro he; simp [he] at hd
  have hs := pos_of_mul_pos_right hd (sq_nonneg _)
  rcases lt_or_gt_of_ne (mul_ne_zero hk ha) with hu|hu
  swap
  · exact ⟨(1,0),horizontal_rising.mpr ⟨h9,hu⟩⟩
  let u := kappa f
  let b := beta f
  let d := f 10
  let e := f 11
  let c := f 5
  obtain ⟨x,y,hxy,he⟩ := Binary.two_roots (a:=u) (b:=b) (c:= -c) hk
    (by simpa [disc] using hs)
  have hx : u*x^2+b*x-c=0 := by simpa [Binary.quad,sub_eq_add_neg] using (he x).mpr (.inl rfl)
  have hy : u*y^2+b*y-c=0 := by simpa [Binary.quad,sub_eq_add_neg] using (he y).mpr (.inr rfl)
  have hsum : u*(x+y)+b=0 := by
    have hc : (x-y)*(u*(x+y)+b)=0 := by linear_combination hx-hy
    exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hxy)
  have hprod : u*x*y+c=0 := by linear_combination x*hsum-hx
  have hr : (u*f 3)*((d*x+e)*(d*y+e)) = -leadResultant f := by
    have hi : u*((d*x+e)*(d*y+e)) = -c*d^2-d*e*b+u*e^2 := by
      linear_combination d^2*hprod+d*e*hsum
    rw [mul_comm u (f 3),mul_assoc,hi]
    simp [leadResultant,Binary.resultant,h9,u,b,c,d,e,kappa,beta]
    ring
  have hp : 0 < (d*x+e)*(d*y+e) := by
    rcases lt_or_gt_of_ne (mul_ne_zero (roots_nonzero h9 hx hl) (roots_nonzero h9 hy hl)) with ha|ha
    · have hm : 0 < (u*f 3)*((d*x+e)*(d*y+e)) := mul_pos_of_neg_of_neg hu ha
      rw [hr] at hm
      exact (hm.not_ge (neg_nonpos.mpr (res_nonneg ht))).elim
    · exact ha
  have hq : (2*u*x+b)*(2*u*y+b)<0 := by
    have ha : 2*u*x+b = u*(x-y) := by linarith only [hsum]
    have hb : 2*u*y+b = -u*(x-y) := by linarith only [hsum]
    rw [ha,hb]
    have hN : u*(x-y) ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr hxy)
    nlinarith only [sq_pos_of_ne_zero hN]
  have ht' := mul_neg_of_neg_of_pos hq hp
  rw [mul_mul_mul_comm] at ht'
  rcases mul_neg_iff.mp ht' with hm|hm
  · exact ⟨_,crossing h9 hy hm.2⟩
  · exact ⟨_,crossing h9 hx hm.1⟩

theorem joined_infinity_change {f : Coeff} {M : Matrix2}
    (hf : ¬badInfinity f) (hM : 0 < determinant M) :
    JoinedIn infinitySet f (change M 0 f) := by
  let F := fun N : Matrix2 => change N 0 f
  have hm : ContinuousOn F directMatrices := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact change_cont continuous_subtype_val continuous_const continuous_const
      (fun p : directMatrices => ne_of_gt p.2)
  have hi : F '' directMatrices ⊆ infinitySet := by
    rintro _ ⟨M,h,rfl⟩ hb
    exact hf ((change_spec _ _ _ (ne_of_gt h)).inverse.infinity hb)
  simpa only [F,change_id] using ((join_matrix hM).map hm).mono hi

theorem rising_of_tags {f : Coeff} (hf : ¬badInfinity f) (hl : leadingTag f = 0)
    (ht : angularTag f = 3) : ∃ p, Rising f p := by
  obtain ⟨q,hq,ha⟩ := has_root f
  have hM := rotate_pos hq
  have hj := joined_infinity_change hf hM
  let g := change (rotate q) 0 f
  obtain ⟨ho,hi⟩ := infinity_tags hj
  have hn : 0 < delta g := by
    by_contra hn
    have he : angularTag g = 1 := ite_eq_right hn
    have he' : angularTag g = 3 := hi.symm.trans ht
    omega
  obtain ⟨r,hr⟩ := rising_horiz ((infinity_regular_iff _).mp hj.target_mem).1
    (ho.symm.trans hl) hn (rotate_spec hq ha)
  exact ⟨_,hr.push (change_spec (rotate q) 0 f hM.ne').inverse⟩

theorem rising_exists {f : Coeff} (hf : f ∈ Locus 0 3) : ∃ p, Rising f p :=
  rising_of_tags hf.1 hf.2.1 hf.2.2.1

end Chambers.Node
