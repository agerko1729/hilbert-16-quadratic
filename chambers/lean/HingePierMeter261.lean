import HingePierFrame261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}

def space (f:Coeff) (m v:Plane):=act (jac f m) (det f m • hom f v 0+hom f (act (jac f m) v) 0)
def meter (f:Coeff) (m v:Plane):=tr f (m+space f m v)-tr f m
theorem derivative (h:Pushes M u f g) (m v:Plane):
    act (jac g (act M m+u)) (act M v)=act M (act (jac f m) v):=
  (act_comp ..).symm.trans ((congrArg (fun k=>act k v) (h.derivative m)).trans (act_comp ..))
theorem space_push (h:Pushes M u f g) (m v:Plane):space g (act M m+u) (act M v)=act M (space f m v):=by
  unfold space
  rw [(h.eigenvalues m).2,derivative h,h.boundary,h.boundary,←act_scale,←act_add,derivative h]
theorem meter_push (h:Pushes M u f g) (m v:Plane):meter g (act M m+u) (act M v)=meter f m v:=by
  unfold meter;rw [space_push h,add_right_comm,←act_add,(h.eigenvalues _).1,(h.eigenvalues m).1]
theorem mark_scale (s:ℝ) (p:Vec) (v:Plane):meter (s • raw p) 0 v=s^5*Affine.sq v*power p:=by
  simp [meter,space,smul_hom,smul_det,smul_tr,jac_smul,raw,Ore.positive,Ore.F,hom,act,jac,tr,det,
    Affine.sq,power,Ore.first,Ore.T];ring
theorem View.heat (h:View p f m z) (hp:0<power p) (hn:v≠0):0<meter f m v:=by
  obtain ⟨M,s,hd,hs,h,_⟩:=h
  have hv:=meter_push h 0 (act (inv M) v)
  rw [act_zero,zero_add,act_inv _ _ hd.ne',mark_scale] at hv
  rw [hv]
  have hu:act (inv M) v≠0:=fun he=>hn (by rw [←act_inv M v hd.ne',he,act_zero])
  exact mul_pos (mul_pos (pow_pos hs _) (Affine.sq_pos hu)) hp
theorem measured (h:Mark b):meter (model b) (vertex b) (1,0)=(omega b)^3*Hopf.first (model b) (vertex b):=by
  have he:(omega b)^3*Hopf.first (model b) (vertex b)=
    (omega b)^2*((1+b.A)*b.q-1)+(1+b.A)*(-b.k*b.t^2+b.t*b.A+b.C*b.A^2):=by
    rw [show omega b ^ 3=omega b ^ 2*omega b by ring,mul_assoc,h.value]
    unfold Ascend.ratio₀;have hh:=h.freq_pos.ne';field_simp;ring
  rw [he,h.sq]
  have ht:=h.bank.ne'
  simp [meter,space,act,model,tr,det,jac,hom,vertex]
  unfold Params.k Params.t
  generalize hx:1+2*b.q=t at ht ⊢
  field_simp;rw [←hx];ring
theorem View.grade (h:View p (model b) (vertex b) z) (hp:0<power p) (hb:Mark b):
    0<Ascend.Shelf.grade b:=by
  have ht:=h.heat hp (v:=(1,0)) (by simp)
  rw [measured hb] at ht
  exact (Ascend.Basin.Vale.grade_pos hb).mpr (pos_of_mul_pos_right ht (pow_pos hb.freq_pos _).le)

end Pier

end Chambers.Hinge
