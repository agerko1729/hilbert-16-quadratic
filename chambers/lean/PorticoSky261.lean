import PorticoNeedle261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Compass
open Rock.Marina (Sharp)
variable {M N:Matrix2} {u:Offset.Raw} {m:Plane} {s:ℝ}
def Ready (f:Coeff):Prop:=Rock.Flat f ∧ Sharp (f 3) (f 4) (f 5)
def Keyed (f:Coeff):Prop:=∃M,Bearing f M ∧ Ready (read f M)
lemma from_sharp (h:Pushes M m u.make f) (hd:0<determinant M) (hs:Sharp u.q u.B u.C):Keyed f:=by
  have hr:Hinge.Order u:=⟨hs.1.le,hs.2.1,hs.2.2.1.le⟩
  obtain ⟨hb,he⟩:=true_frame h hd hr hs.pos
  let N:=basis f (dial M)
  let t:=‖M.2‖⁻¹
  have ht:0<t:=inv_pos.mpr (norm_pos_iff.mpr (fun h=>by simp [determinant,wedge,h] at hd))
  have hn:0<determinant N:=by unfold N;rw [he];change 0<wedge M.1 (t • M.2);rw [wedge_scale₂];exact mul_pos ht hd
  let g:=read f (dial M)
  have hj:Pushes (inv N) 0 f g:=change_spec _ _ _ (det_inv_pos hn).ne'
  let b:Offset.Raw:=⟨u.q,t*u.B,t^2*u.C,0,0,0,0⟩
  have heq (v:Plane):act N v=act M (v.1,t*v.2):=by
    unfold N;rw [he];ext <;>simp [act,normed,t] <;>ring
  have hu:Hinge.Same g b.make:=by
    intro v
    have hh:=hj.boundary (act N v)
    rw [inv_act _ _ hn.ne',heq,h.boundary] at hh
    have h₂:act M (hom u.make (v.1,t*v.2) 0)=act N (hom b.make v 0):=by
      rw [heq];congr 1;ext <;>simp [hom,b,Offset.Raw.make] <;> ring
    rw [hh,h₂,inv_act _ _ hn.ne']
  obtain ⟨hq,hB,hC,h₁,h₂,h₃⟩:=hu.coeffs
  refine ⟨_,hb,⟨h₁,h₂,h₃⟩,?_⟩
  change Sharp (g 3) (g 4) (g 5)
  rw [hq,hB,hC]
  refine ⟨hs.1,hs.2.1,?_,mul_ne_zero ht.ne' hs.2.2.2⟩
  change 0<(1-u.q)*(1+2*u.q)^2*(t^2*u.C)+u.q*(1+u.q)*(t*u.B)^2
  linarith only [mul_pos (sq_pos_of_pos ht) hs.2.2.1]
lemma same_rate (he:Hinge.Same f g):rate f p=rate g p:=by
  obtain ⟨hq,hB,hC,h₁,h₂,h₃⟩:=he.coeffs
  simp [rate,tr,hq,hB,h₂,h₃];ring
lemma Keyed.same (h:Keyed f) (hf:LeadingRegular f) (he:Hinge.Same f g):Keyed g:=by
  obtain ⟨M,h,hg⟩:=h
  have ht:0<determinant (inv (basis f M)):=det_inv_pos (h.regular hf).2
  have hh:Bearing g M:=by unfold Bearing;rw [←same_rate he,←he,←he];exact h
  have hk:basis f M=basis g M:=by unfold basis length;rw [same_rate he,he]
  have hv:Hinge.Same (read f M) (read g M):=by
    unfold read;rw [←hk];exact he.push (change_spec _ _ _ ht.ne') (change_spec _ _ _ ht.ne')
  obtain ⟨hq,hB,hC,h₁,h₂,h₃⟩:=hv.coeffs
  refine ⟨M,hh,?_⟩
  unfold Ready Rock.Flat;rw [←hq,←hB,←hC,←h₁,←h₂,←h₃];exact hg
end Compass
end Chambers.Portico
