import InletOnly261

/-! The negative first-coefficient sheet with upper
    active saddle is an interval over a rectangular base. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def chordRate:=a.q+(1-a.q)*a.u
def gate:=a.chordRate/(1-a.u)
def E:=1/(a.v-1)-a.gate
def offset:=a.q*(a.u+a.v)-2-2*a.q
def W:=a.v+1-a.u+(1+a.v)/a.q
def level (x:ℝ):Sheet:=((a.q,a.u),(a.v,x))
def Frame:=a.q∈Ioo 0 1 ∧ a.Inner ∧ 0≤a.σ 0
theorem sigma:a.σ 0=1-a.u-(a.v-1)*a.chordRate:=by unfold σ B chordRate;ring
theorem offset_val: -a.Z=a.q*(a.w-1)+a.offset:=by unfold Z P B offset;ring
theorem lift_trace (h:a.q≠0):a.atTrace a.v 0=(a.v-1)*a.q*(a.w-a.W):=by
  unfold atTrace B W;field_simp;ring
theorem first_E (h:a.Inner) (hw:1<a.w):a.sign= -a.Z*(1/(a.w-1)+a.E)-a.P:=by
  unfold sign V E gate chordRate
  have hp:=h.2.1
  have hv:=h.2.2
  field_simp [sub_ne_zero.mpr hp.ne',sub_ne_zero.mpr hv.ne,sub_ne_zero.mpr hw.ne];ring
theorem sign_formula (h:a.Inner) (hw:1<a.w):a.sign=a.q+a.offset/(a.w-1)+(a.q*(a.w-1)+a.offset)*a.E-a.P:=by
  rw [a.first_E h hw,a.offset_val]
  field_simp
theorem frame_sig (s:ℝ):(a.level s).σ 0=a.σ 0:=by rw [sigma,sigma];rfl
theorem level_w:a.level a.w=a:=rfl
variable {a}
theorem Inner.valid (h:a.Inner) (hq:a.q∈Ioo 0 1) (hw:a.v<a.w):a.Valid:=by
  have hu:=h.2.1
  have hv:=h.2.2
  have hn:=hv.trans hw
  exact ⟨hq,hu.trans hv,hw,mul_pos (mul_pos (mul_pos hq.1 h.1) (one_pos.trans hv)) (one_pos.trans hn),
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hq.1 (sub_pos.mpr hu)) (sub_neg.mpr hv)) (sub_neg.mpr hn)⟩
namespace Frame
variable (h:a.Frame)
include h
theorem floor:a.v<a.W:=by
  unfold W;linarith only [h.2.1.2.1,div_pos (show 0<1+a.v by linarith only [h.2.1.2.2]) h.1.1]
theorem lead:a.q<a.chordRate:=lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h.1.2) h.2.1.1)
theorem narrow:a.q<a.gate:=by
  exact (lt_div_iff₀ (sub_pos.mpr h.2.1.2.1)).mpr (by linarith only [h.lead,mul_pos h.1.1 h.2.1.1])
theorem bound:(a.v-1)*a.chordRate≤1-a.u:=by have hh:=h.2.2;rw [sigma] at hh;exact sub_nonneg.mp hh
theorem index:0≤a.E:=by
  unfold E gate
  rw [sub_nonneg,div_le_div_iff₀ (sub_pos.mpr h.2.1.2.1) (sub_pos.mpr h.2.1.2.2)]
  linarith only [h.bound]
theorem offset_neg:a.offset<0:=by
  unfold offset
  linarith only [h.bound,mul_lt_mul_of_pos_left h.lead (sub_pos.mpr h.2.1.2.2),
    mul_pos h.1.1 (sub_pos.mpr h.2.1.2.1),h.2.1.1]
theorem weak (hw:a.w=a.W):a.sign<0:=by
  have hp:=h.2.1.2.2.trans (h.floor.trans_eq hw.symm)
  have hz: -a.Z=a.P*(a.v-1):=by
    unfold Z P B;rw [hw];unfold W;field_simp [h.1.1.ne'];ring
  have hu:1/(a.w-1)<a.q:=by
    rw [div_lt_iff₀ (sub_pos.mpr hp),hw]
    have hg:a.q*(a.W-1)=a.q*(a.v-a.u)+(1+a.v):=by unfold W;field_simp [h.1.1.ne'];ring
    rw [hg];linarith only [h.2.1.2.2,mul_pos h.1.1 (sub_pos.mpr (h.2.1.2.1.trans h.2.1.2.2))]
  rw [a.first_E h.2.1 hp,hz]
  have hv:=sub_pos.mpr h.2.1.2.2
  have hh:0<a.P:=by unfold P;linarith only [h.1.1]
  have hi:1/(a.w-1)+a.E<1/(a.v-1):=by unfold E;linarith only [hu,h.narrow]
  have e:a.P*(a.v-1)*(1/(a.v-1))=a.P:=by field_simp
  exact sub_neg.mpr ((mul_lt_mul_of_pos_left hi (mul_pos hh hv)).trans_eq e)
theorem down (hx:a.W≤x) (hy:x<a.w):(a.level x).sign<a.sign:=by
  have hp:1<x:=h.2.1.2.2.trans (h.floor.trans_le hx)
  rw [(a.level x).sign_formula h.2.1 hp,a.sign_formula h.2.1 (hp.trans hy)]
  change a.q+a.offset/(x-1)+(a.q*(x-1)+a.offset)*a.E-a.P<_
  have hu:a.offset/(x-1)<a.offset/(a.w-1):=by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr (hp.trans hy))]
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right hy _) h.offset_neg
  linarith only [hu,mul_nonneg (mul_pos h.1.1 (sub_pos.mpr hy)).le h.index]
theorem north (hw:a.W≤a.w) (he:a.sign<0):a.North:=by
  refine ⟨h.2.1.valid h.1 (h.floor.trans_le hw),h.2.1,h.2.2,?_,he⟩
  rw [a.lift_trace h.1.1.ne']
  exact mul_nonneg (mul_pos (sub_pos.mpr h.2.1.2.2) h.1.1).le (sub_nonneg.mpr hw)
theorem low (ht:0≤a.atTrace a.v 0):a.W≤a.w:=by
  rw [a.lift_trace h.1.1.ne'] at ht
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (mul_pos (sub_pos.mpr h.2.1.2.2) h.1.1))
theorem level (x:ℝ):(a.level x).Frame:=⟨h.1,h.2.1,h.2.2.trans_eq (a.frame_sig x).symm⟩
theorem foot:(a.level a.W).North:=(h.level _).north le_rfl ((h.level _).weak rfl)
end Frame
theorem North.frame (h:a.North):a.Frame:=⟨h.1.1,h.2.1,h.2.2.1⟩
theorem North.reaches (h:a.North) (k:a.Carries f):(a.level a.W).Carries f:=by
  have hh:=h.frame.low h.2.2.2.1
  have hc:Continuous a.level:=by unfold level;fun_prop
  refine k.transfer (isPreconnected_Icc.image _ hc.continuousOn) ?_ ⟨a.w,⟨hh,le_rfl⟩,rfl⟩ ⟨a.W,⟨le_rfl,hh⟩,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  rcases hu.2.eq_or_lt with rfl|hg
  · exact h.supported
  exact ((h.frame.level u).north hu.1 ((h.frame.down hu.1 hg).trans h.2.2.2.2)).supported
end Sheet
end Chambers.Sct.Inlet
