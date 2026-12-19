import CorkReach261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing.Ok
variable {a:Sheet} {z:ℝ} (h:Ok a z)
include h
theorem law:(kit a z).Law a (rad a) 0 (turnS a z):=by
  refine ⟨h.1,h.bp,h.cp,h.jp,h.west,h.transfer,h.rp,h.liftQ,
    h.low _ _ h.1.un h.west h.transfer rfl,h.low _ _ (bound h.1).2.1 h.transfer h.west (mul_comm ..),?_⟩
  intro p
  have ha:=axes a (rad a) 0 (turnS a z) p
  have ht:=terms a (rad a) 0 (turnS a z) p
  let y:=p.2+z*p.1
  have hl:rN a z*(p.1-p.2)-z*a.q*n a*sc a p=heightX a z*p.1-sep a z*y:=by
    unfold heightX sep y rN rad r₀ Δ n sc;ring
  have hk:run a z*tiltS a z=rN a z*z*a.u*m a/front a z:=by unfold run tiltS;field_simp [h.gp.ne']
  have hc:rN a z*turnS a z+z*a.q=rN a z*z/front a z:=by unfold turnS;field_simp [h.rp.ne',h.fp.ne'];ring
  have he:rN a z*p.1*p.2+(rN a z*turnS a z+z*a.q)*sc a p*bar a p=run a z*(p.1+tiltS a z*y)*y:=by
    rw [hc,show run a z*(p.1+tiltS a z*y)*y=run a z*p.1*y+(run a z*tiltS a z)*y^2 by ring,hk]
    unfold run;field_simp [h.fp.ne']
    unfold gap front sc bar y;ring
  have hv:run a z*(kit a z).C=heightX a z:=mul_div_cancel₀ _ h.jp.ne'
  have hh:(kit a z).speed=sep a z+heightX a z*tiltS a z:=mul_div_cancel₀ _ h.jp.ne'
  change _+z*_=run a z*(p.1+tiltS a z*y)*((kit a z).C+y)-(kit a z).speed*y
  rw [hh]
  unfold rN at he hl
  linear_combination z*ha +(1+z*rad a)*ht + he + hl - (p.1+tiltS a z*y)*hv
theorem weak:tr (seek a (rad a) 0 (turnS a z)) 0=(kit a z).speed*0:=by rw [(center ..).2.2];simp [rad]
theorem pos (hz:0<z):0<turnS a z:=by
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ h.rp h.fp).mpr
  have ht:=mul_lt_mul_of_pos_right h.1.good.1.2 h.fp
  have hv:a.q*front a z<rN a z:=by linarith only [ht,h.fs,h.strength]
  linarith only [mul_lt_mul_of_pos_left hv hz]
theorem passive (hz:0<z) (ha:0<tr (a.F 0) (loc a)) (hf:¬Tests.At (a.F 0) (loc a)):
    Twin.Pair.Absent ((step a z).F 0) (loc (step a z)):=by
  apply h.law.occupancy h.weak
  have hm:(m a)<rad a:=((bound h.1).2.1.trans one_pos).trans (proto h.1)
  rw [←start] at ha hf
  have hall:(zeros (seek a (rad a) 0 0)).Finite:=by rw [rad,start];exact Zeros.finite (h.1.good.hl _) (h.1.good.simple _)
  exact stretches h.1 ((bound h.1).1.trans hm) hm.ne' (h.pos hz).le (by simp only [zero_add];exact mul_pos (h.pos hz) (bound h.1).2.2) ha hf h.law.finite hall
theorem numeric:(kit a z).speed*tr ((step a z).F 0) (loc (step a z))=
    tr (a.F 0) (loc a)+(rad a-a.u)*turnS a z*height a ∧
    (kit a z).speed^2*det ((step a z).F 0) (loc (step a z))=det (a.F 0) (loc a):=by
  obtain ⟨ht,hd⟩:=(h.law.fixed h.weak).eigenvalues (loc (step a z))
  unfold step at ht hd ⊢
  rw [add_zero,h.law.spot,smul_tr] at ht
  rw [add_zero,h.law.spot,smul_det] at hd
  rw [←ht,←hd,freq _ _ _ _ _ (chord h.1),zero_add]
  rw [←start a 0]
  change _=tr (seek a (rad a) 0 0) (loc a)+_ ∧ _=det (seek a (rad a) 0 0) (loc a)
  constructor
  · unfold height;ring
  rw [Bowing.pos _ _ _ h.1,Bowing.pos _ _ _ h.1]
theorem rate (ha:0<tr (a.F 0) (loc a)):0<tr ((step a z).F 0) (loc (step a z)):=by
  rcases h.2.1.eq_or_lt with rfl|hz
  · rwa [first h.1]
  apply pos_of_mul_pos_right _ h.law.fast.le
  rw [h.numeric.1]
  exact add_pos ha (mul_pos (mul_pos (sub_pos.mpr ((h.1.un.trans one_pos).trans (proto h.1))) (h.pos hz))
    ((bound h.1).2.2.trans (sub_pos.mp (limit h.1))))
end Sheet.Bowing.Ok
end Chambers.Sct.Inlet
