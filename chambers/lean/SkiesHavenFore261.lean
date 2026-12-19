import SkiesHavenClip261
import SkiesCoastRepel261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Haven
def ratio₀ (_h:p.Shore):=w.q.2/p.center.2
theorem Ypos:0<p.center.2:=by unfold center;rw [w.zenith];exact h.order.2.2.2.2
theorem ratio_pos:0<h.ratio₀:=div_pos (center_level h.h) h.Ypos
omit h in
theorem raw_trace (r:Offset.Raw) (x:Plane):tr r.make x=r.d+2*r.q*x.1+r.B*x.2+x.1:=by
  simp [tr,Offset.Raw.make]
omit h in
theorem raw_det (r:Offset.Raw) (x:Plane) (ht:tr r.make x=0):
    det r.make x= -x.1^2-(r.e+r.B*x.1+2*r.C*x.2)*x.2:=by
  rw [raw_trace] at ht
  simp [det,Offset.Raw.make]
  linear_combination x.1*ht
theorem root_trace (ht:Weak w):w.D+2*w.k*w.q.1+w.m*w.q.2+w.q.1=0:=by
  have he:=raw_trace w.original w.q
  rw [h.h.orig_id,ht] at he
  change 0=w.f 1+2*w.f 3*w.q.1+w.f 4*w.q.2+w.q.1 at he
  rw [h.h.grad,h.h.k_id,h.h.shear] at he
  exact he.symm
theorem root_det (ht:Weak w):det w.f w.q= -w.q.1^2-(w.f 2+w.m*w.q.1-2*(p.j*p.z)*w.q.2)*w.q.2:=by
  have he:=raw_det w.original w.q (by rw [h.h.orig_id];exact ht)
  rw [h.h.orig_id] at he
  change det w.f w.q= -w.q.1^2-(w.f 2+w.f 4*w.q.1+2*w.f 5*w.q.2)*w.q.2 at he
  rw [he,h.h.shear,area_eq h.h,←p.prod,mul_neg,neg_mul,sub_eq_add_neg (w.f 2+w.m*w.q.1)]
theorem fore (ho:p.σ=1) (ht:Weak w):
    w.k*p.center.2-p.center.1=w.q.1+p.z*w.q.2 ∧
    w.q.2*p.l*p.center.2=(w.q.1+p.z*w.q.2)^2+det w.f w.q:=by
  have he:=h.root_trace ht
  have hd:=h.root_det ht
  have ha:p.H*p.l= -(w.D*p.z+w.f 2):=div_mul_cancel₀ _ (p.nonzero h.h)
  rw [center,p.view,ho,hd]
  simp only [pull,l,j,neg_one_mul] at ha ⊢
  constructor
  · linear_combination -he
  linear_combination w.q.2*ha-w.q.2*p.z*he
theorem focus_frame (ho:p.σ=1) (ht:Weak w):
    Ux p.center=w.k-h.ratio₀*(Ux w.q+p.z) ∧
    Vx p.raw p.center=h.ratio₀*Vx w.original w.q ∧
    p.l=h.ratio₀*((Ux w.q+p.z)^2+(Vx w.original w.q)^2):=by
  obtain ⟨h₁,h₂⟩:=h.fore ho ht
  have hd:det p.raw.make p.center=det w.f w.q:=((p.frame h.h).eigenvalues w.q).2
  have hu:0<w.q.2:=center_level h.h
  have hv:=h.Ypos
  unfold Ux Vx ratio₀
  rw [hd,h.h.orig_id]
  refine ⟨?_,?_,?_⟩
  · field_simp;linarith only [h₁]
  · field_simp
  field_simp
  rw [Real.sq_sqrt h.h.marked.2.1.2.le]
  linarith only [h₂]
end Chambers.Skies.Median.Pole.Shore