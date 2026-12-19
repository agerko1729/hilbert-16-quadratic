import JettyWalls261
import JettyArc261
import StrandRefNegativeAction261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open Wheel Lift
open Chambers.Affine (wedge)
open Ascend.Basin (Area)
open Ascend.Basin.Turn (central centered)
open FourCycles (Params)
variable {p:Params} {K:Set Plane} {f:Coeff} {m u:Plane}
open FourCycles hiding wedge
open Trident (Sound Y G tilt)
variable {z s:Plane}
open Bautin (model)
open Ascend (model_field)
theorem vertex (hm:Sound p m) (hf:m∈p.field.good) (hg:0<G p) (hk:Crest.Tip p s)
    (h:Guard (central p m) K) (hz:z∈rim K) (he:vel (central p m) z=0):z=s-m:=by
  have hy:=wall h hm (Guard.rim_closure hz)
  have hY:=pocket h hm hf hg (Guard.rim_closure hz)
  let u:=z+m
  have hu:p.field.eval u=0:=(back_vel hm.mark z).symm.trans he
  have hc:=hm.toArea.negative_C hm.dn
  have hs:p.field.det u<0:=by
    rw [←model_field,field_det]
    apply (Corners.scope hm.dn hc hf).others ((Ascend.evalu p u).symm.trans hu)
    intro he;apply h.nonzero hz.1
    exact add_right_cancel (show z+m=0+m by simpa only [zero_add] using he)
  apply eq_sub_iff_add_eq.mpr
  apply hk.only hm.toArea hc hu
  apply (Crest.up_trace hm.toArea hu hy).mp
  by_contra! hn
  obtain ⟨v⟩:=Oblique.negative_frame hm.low hm.dn hm.theta
  have he:=Trident.names v hc
  exact (hg.trans_eq he.1).ne' (Trident.active v hm.toArea hm.dn (hg.trans_eq he.1).le
    hu hy hn hs (hY.trans_eq (he.2.2 u)).le).1
theorem bridge (hm:Sound p m) (hg:0<G p) (hk:Crest.Tip p s)
    (hn:circuit (model p)):Nonempty (ChamberHomoclinic.Path p s.2):=by
  have hc:=hm.toArea.negative_C hm.dn
  obtain ⟨hf,K,hk',hs⟩:=hm.toArea.anchor hc.le (hm.toArea.negative_simple hm.dn hm.mark hm.up hm.det)
    hm.mark hm.det hm.up hn
  let g:=Ascend.Basin.Turn.translate hm.mark
  have hh:=hk'.push g
  rw [show place Affine.Id2 (-m) m=0 by unfold place;rw [Affine.act_id,add_neg_cancel]] at hh
  have h:=hh.guard (Ascend.Basin.rotor hf hm.up) ((good_det (Ascend.Basin.centered_focus hf)).trans_eq (field_det ..))
  obtain ⟨w,hw,⟨t,u,htu⟩,hl,hr⟩:=connect h (hs.transport g.conjugacy) (fun _ h₁ h₂=>vertex hm hf hg hk h h₁ h₂)
  have hv:=Params.nullcline_of_mark (hm.pos.trans hk.1) hk.2.1
  have hh:=hk.2.1
  rw [hv,p.field_nullcline (hm.pos.trans hk.1).ne'] at hh
  refine ⟨⟨hk.1,congrArg Prod.fst hh,fun t=>w t+m,?_,⟨t,u,fun he=>htu (add_right_cancel he)⟩,?_,?_⟩⟩
  · intro t;rw [←back_vel hm.mark,←field_eval];exact (hw t).add_const m
  · rw [←hv];simpa only [sub_add_cancel] using hr.add_const m
  rw [←hv];simpa only [sub_add_cancel] using hl.add_const m
end Chambers.Jetty