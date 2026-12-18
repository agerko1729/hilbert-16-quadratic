import SecSlice261

/-! Inversion and forward conjugacy of the angle chart. -/
open Set
noncomputable section
namespace Chambers.SecPair.Slice
open Node Node.Elliptic Chambers.Affine Wheel Gauge
variable {w : Slice} {P : Base} {s x y z : ℝ}

theorem identify (he : P.B s=(1-s) • L x y z) (hs : 0<s) : P.x=x ∧ P.u=y := by
  have hh := congrArg (fun M : Matrix2 => M.1.2) he
  simp [Base.B,L] at hh
  have hv : (1-s)*z=s := by linarith only [hh]
  constructor
  · have h := congrArg (fun M : Matrix2 => M.1.1) he
    simp [Base.B,L] at h
    apply mul_left_cancel₀ hs.ne'
    linear_combination -2*h+x*hv
  have h := congrArg (fun M : Matrix2 => M.2.1) he
  simp [Base.B,L] at h
  apply mul_left_cancel₀ hs.ne'
  linear_combination h+y*hv

theorem recover_model (hx : P.x=w.X) (hu : P.u=w.Y) (hw : P.W=w.W) : P=w.model := by
  have hr : P.r=w.W 10-w.X := by rw [←hw,←hx];simp [Base.W,SecWeak.S,Base.d]
  have hv : P.v= -w.W 11 := by rw [←hw];simp [Base.W,SecWeak.S]
  exact Prod.ext (Prod.ext hx hu) (Prod.ext hr hv)

namespace Valid
variable (h : w.Valid)
include h

theorem decode : w.model.Valid ∧ w.model.W=w.W := by
  obtain ⟨_,_,a,b,j,d,hg,hW⟩ := h.frame
  have he := h.push
  rw [hW] at he
  have hu := domain h.hd
  have ht : L w.x w.u 1=M (1/w.u) (-w.x/w.u) (-w.u) := by rw [Gauge.equiv h.hd];ring_nf
  have hf := fits_push hu h.factor_back he
  have hp := conj_positive (definite h.hd) hu h.direct
  rw [←ht,h.conjug] at hf hp
  have hh : trace (L w.X w.Y (1/w.k))=2 := by unfold trace L;ring
  obtain ⟨P,s,w',hp,hs,_,he⟩ := build hg hf hh hp
  obtain ⟨hx,hu⟩ := identify he hs
  have hw := hp.trans hW.symm
  rw [recover_model hx hu hw] at w' hw
  exact ⟨w',hw⟩

theorem edge : w.atTime<1 :=
  (div_lt_one (add_pos_of_pos_of_nonneg h.height_frame h.time)).mpr (lt_add_of_pos_left _ h.height_frame)

theorem clock : 0<w.weight := mul_pos (mul_pos (sub_pos.mpr h.edge) h.frame.1) h.invert

theorem forward : Pushes w.A 0 (w.weight • w.f) (w.model.F w.atTime) := by
  let t := w.duration*w.u
  have hu := h.height_frame
  have hb : w.matrix=M (1/w.u) (-w.x/w.u) t := by rw [matrix,Gauge.equiv h.hd,neg_neg]
  have he := h.push
  rw [←h.decode.2,back,hb] at he
  unfold weight
  rw [hb]
  apply conjug_field he
  have ht : L w.x w.u w.duration=M (1/w.u) (-w.x/w.u) (-t) := by rw [Gauge.equiv h.hd,neg_mul]
  rw [←ht,h.conjug,B_eq _ h.edge]
  have hd : w.atTime/(1-w.atTime)=w.duration/w.k := by
    have hk := (add_pos_of_pos_of_nonneg hu h.time).ne'
    unfold atTime;field_simp;ring_nf;field_simp
  rw [hd];rfl

theorem start : w.model.d=w.c*(tr w.f (peg 1)-w.duration*w.slope) := by
  have hv := (h.push.eigenvalues (peg 1)).1
  rw [h.peg_frame,add_zero,smul_tr,back,matrix,w.push_slope,←h.decode.2,←w.model.begin,w.model.flow] at hv
  linarith only [hv]

theorem position : tr (w.model.F w.atTime) (peg 1)=w.weight*tr w.f (peg 1) := by
  have hv := (h.forward.eigenvalues (peg 1)).1
  rwa [h.peg_frame,add_zero,smul_tr] at hv

theorem when (ht : 0<tr w.f 0) : 0<w.atTime :=
  div_pos (div_pos ht h.hz) (add_pos_of_pos_of_nonneg h.height_frame h.time)

theorem criterion :
    4*det (w.model.F w.atTime) 0-tr (w.model.F w.atTime) 0^2=w.weight^2*(4*det w.f 0-tr w.f 0^2) := by
  have hv := h.forward.eigenvalues 0
  rw [act_zero,add_zero,smul_tr,smul_det] at hv
  rw [hv.1,hv.2];ring

theorem live (ht : 0<tr w.f 0) (hm : tr w.f 0^2<4*det w.f 0) :
    w.atTime∈h.decode.1.path.interval := by
  have hv := mul_pos (sq_pos_of_pos h.clock) (sub_pos.mpr hm)
  rw [←h.criterion] at hv
  exact ⟨h.when ht,w.model.earlier (h.when ht) h.edge (sub_pos.mp hv)⟩

theorem node (ht : 0<tr w.f 0) (hm : tr w.f 0^2=4*det w.f 0) : w.atTime=w.model.stop := by
  have hv := h.criterion
  rw [hm,sub_self,mul_zero,w.model.test] at hv
  have he : 1-w.atTime=w.atTime*w.model.C := by
    nlinarith only [hv,mul_nonneg (h.when ht).le w.model.positive,h.edge]
  exact (eq_div_iff (by linarith only [w.model.positive] : 1+w.model.C≠0)).mpr (by linarith only [he])

end Valid
end Chambers.SecPair.Slice
