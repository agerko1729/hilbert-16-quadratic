import PorticoGate261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Sct.Jump (Site F decode)
open Ascend.Basin (Mark)
variable {a:Site→Plane} {u:Site}
def Tie (f:Coeff):=∃v,Quay.Harbor (-f) v ∧ Sct.Jump.Fade.score (decode v)=0
lemma mark_meter {p:FourCycles.Params} (h:Mark p):
    Hinge.Pier.meter (Bautin.model p) (Ascend.vertex p) (1,0)=
      p.A*p.k*(1+p.A)^2*p.β*Sct.Jump.Fade.score p:=by
  rw [Hinge.Pier.measured h,h.first]
  have ha:=add_pos zero_lt_one h.toArea.pos
  have hk:=h.k_pos
  have hb:=h.theta.trans h.toArea.back
  unfold Ascend.score Sct.Jump.Fade.score FourCycles.Params.f FourCycles.Params.p
  field_simp;unfold FourCycles.Params.k;ring
lemma settled (h:Quay.Settle (-f) u) (k:Quay.Peak u a):Near f (F u) (a u):=by
  apply (k.works.prodMk k.smooth.continuousAt).tendsto.frequently
  refine (h.and_eventually k.place).mono ?_
  rintro v ⟨⟨hi,hj⟩,hv⟩
  have hk:=hv hi.toShore
  exact ⟨hk.room.zero,(Ascend.trace ..).symm.trans_lt (hk.tr_neg hi.active),hj⟩
lemma harbor (h:Quay.Harbor (-f) u):Known f ∨ Tie f:=by
  obtain ⟨he,hz,⟨a,k⟩,hs⟩:=h
  rcases hs with hh|⟨hh,hc,hq⟩
  · exact .inr ⟨u,⟨he,hz,⟨a,k⟩,.inl hh⟩,hh⟩
  left
  obtain ⟨hv,hm⟩:=k.sound.toArea.at_vertex k.eval k.height (k.trace_eq.mpr hz)
  have hp:0<Hinge.Pier.meter (F u) (a u) (1,0):=by
    rw [F,hv,mark_meter hm]
    have ha:=hm.toArea.pos
    have hk:=hm.k_pos
    have hb:=hm.theta.trans hm.toArea.back
    positivity
  have ht:tr (F u) (a u)=0:=(Ascend.trace ..).symm.trans (k.trace_eq.mpr hz)
  have hd:0<(jac (F u) (a u)).1.2:=by simpa [F,jac,Bautin.model] using k.height
  exact (settled he k).finish k.room ht (mark_positive ht k.room.det hd) ⟨hq,hc⟩ hp

end Chambers.Portico
