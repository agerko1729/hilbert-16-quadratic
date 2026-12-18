import HoldFactor261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w L X D Box)
open Glide (K)
variable (P:Base) (r t:ℝ) (A B:Plane)
def stock (v:SetPoint):=w v.1 v.2*D v.1*unit v.1
def tax:=((w P r)^2*(factorU P (center P)+factorD P)+D P*(factorU P r+factorW P r)
  +w P r*slopeW P r (aim P (center P))+slopeD P (aim P r))/((w P r)^2+D P)
theorem blendW : slopeW P r (t • A+(1-t) • B)=t*slopeW P r A+(1-t)*slopeW P r B:=by
  simp [slopeW,rho];ring
theorem blendU : slopeU P (t • A+(1-t) • B)=t*slopeU P A+(1-t)*slopeU P B:=by
  simp [slopeU];ring
theorem blendD : slopeD P (t • A+(1-t) • B)=t*slopeD P A+(1-t)*slopeD P B:=by
  simp [slopeD];ring
variable {P r}
theorem rate_stock (h:Box P r):
    HasDerivAt (fun t=>stock (ride P r (steer P r) t))
    (tax P r*stock (P,r)-w P r*D P*P.first) 0:=by
  let B:=steer P r
  have h₁:=rate_width B h
  have h₂:=rate_disc B h
  have h₃:=rate_unit B h
  apply ((h₁.mul h₂).mul h₃).congr_deriv
  simp only [Pi.mul_apply,curve0 B h.root,ride0 B h.root]
  obtain ⟨hc,hr,_⟩:=distinct h
  rw [show B=weight P r • aim P (center P)+(1-weight P r) • aim P r from rfl,
    blendW,blendD,blendU,scaled_unit P _ h.time.ne' hc,scaled_unit P _ h.time.ne' hr,
    scaled_disc P h.time.ne' h.pos hc,scaled_width P r h]
  have ht:=((shut h).disjoint h.pos).ne'
  simp only [weight,stock,tax]
  field_simp;ring
theorem stock_pos (h:Box P r):0<stock (P,r):=by
  unfold stock;dsimp only;rw [unit_eq h.time.ne']
  exact mul_pos (mul_pos h.width h.disc) (mul_pos (sq_pos_of_pos h.time) h.ticks)
theorem retained (h:Shut P r) (hs:0<stock (P,r)) : 0<w P r ∧ 0<D P ∧ 0<meter P ∧ 0<Rich.pressure P r:=by
  unfold stock at hs
  dsimp only at hs
  rw [unit_eq h.time.ne'] at hs
  have hv:=pos_of_mul_pos_right hs (mul_nonneg h.width h.disc)
  have ht:=pos_of_mul_pos_right hv (sq_nonneg P.d)
  have hr:=pos_of_mul_pos_left hs hv.le
  exact ⟨pos_of_mul_pos_left hr h.disc,pos_of_mul_pos_right hr h.width,ht,h.pressure_pos ht⟩
theorem cstock:Continuous stock:=by unfold stock w D unit K Base.a Base.b Base.d Base.h;fun_prop
end Chambers.Sct.Hold