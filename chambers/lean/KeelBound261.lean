import ReedTheLimit261
import KeelRidge261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

def depth (p:Plane):=- (Reed.cutoff p+1)*(p.2+(1+p.1)*(Reed.unitT p)^2+
     2*(Reed.theta p+(Reed.unitT p)^2*Reed.cutoff p/(4*p.1)))
theorem Contact.depth (h:Contact f v) (hf:Blocked f):depth v.1≤v.2.2.1:=by
  let p:=decode v
  have hq:0<p.q:=h.well.mode.2.2.1
  have ht:0<p.θ:=h.well.bound.1.2.2.2
  have hb:0<p.β:=h.toLast.toShore.back
  obtain ⟨a,k⟩:=h.toLast.toShore.peak
  obtain ⟨x,hx⟩:=h.toLast.contact hf.one h.active k
  obtain ⟨G,_,hr⟩:=hx.1.ray.orbit k.eval hx.1.fix
  have hn:=hx.2
  rw [dr_eq (k.at_hit hx.1).differentiableAt,delta_eq hx.1.ray k.eval,sub_eq_zero] at hn
  have hs:=k.surrounds G hr.periodic
  have hG:=upper_orbit hr.periodic hs k.eval k.height
  let A:=Reed.cutoff v.1
  obtain ⟨z,hz,he⟩:=h.wet
  have h₁:0< -z:=neg_pos.mpr hz
  have h₂: -z<1:=by
    have hh: -1<z:=lt_of_not_ge fun hh=>he.not_gt (h.well.low hh)
    linarith only [hh]
  have h₃:p.R (- -z)≤0:=by rw [neg_neg];exact he.le
  have hA:0<p.A:=h.well.mode.1
  have hp:p.A<A:=ChamberSplitBound.physical hq h.well.bound.1.2.1 hA h.active hb ht le_rfl h₁ h₂ h₃ hG hr hn.le
  have ha:0<A:=hA.trans hp
  let B:=2*(p.θ+p.t^2*A/(4*p.q))
  have h₄:p.α≤p.A*p.β/2:=h.soft.le
  have h₅:p.β≤B:=by
    have hi:=ChamberSplitBound.beta_bound hq h.well.mode.2.2.2 h.tall.le h.active ht h₁ h₂ h₃
    have hu:p.α/p.A≤p.β/2:=(div_le_iff₀ hA).mpr (by linarith only [h₄])
    have hh:p.t^2*(p.A-1)/(4*p.q)≤p.t^2*A/(4*p.q):=by gcongr;linarith only [hp]
    unfold B;linarith only [hi,hh,hu]
  have hh:p.α≤A*B:=by
    linarith only [h₄,mul_pos hA hb,mul_le_mul hp.le h₅ hb.le ha.le]
  let C:=p.C+(1+p.q)*p.t^2
  have hc:0<C:=by have he:p.C>0:=h.well.mode.2.1;unfold C;positivity
  change -(A+1)*(C+B)≤p.e
  have he:p.e=C*(1-p.A)-p.β-p.α:=p.interpolate_e hA (by positivity)
  linarith only [he,hc,h₅,hh,mul_lt_mul_of_pos_right hp hc]
namespace Roof
variable (h:Roof f u)
include h
theorem present:(ridge f u).Nonempty:=h.entry.mono subset_closure
theorem compact : IsCompact (ridge f u):=by
  obtain ⟨M,hm⟩:=Params.coefficient_bound u.1.1 u.1.2 (depth u.1)
  let K:={u.1} ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M))
  have hK:IsCompact K:=isCompact_singleton.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro z hz
  obtain ⟨ha,he,hj⟩:=hm (decode z) (h.pressure hz).1 (congrArg Prod.fst hz.1.symm) (congrArg Prod.snd hz.1.symm) (by rw [hz.1];exact hz.2.depth h.toBlocked)
  exact ⟨hz.1.symm,abs_le.mp ha,abs_le.mp he,abs_le.mp hj⟩

end Roof
end Chambers.Sct.Jump.Shoal.Keel
