import JettyDescent261
import AscendValeBright261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Vale (Pin Core)
variable {a:Patch→Plane}
def Ledge (p:Params) (m:Plane) (I J:ℝ):Prop:=
  I<J ∧ (∀ r∈Icc I J,HasRay p.field m r) ∧ 0<δ p m I ∧ δ p m J<0
theorem ledge (u:Cross p m x) (hd:deriv (δ p m) x<0):∃ I J,x<J ∧ Ledge p m I J:=by
  obtain ⟨R,hx,hr⟩:=larger_span u
  have h:=eventually_nhdsWithin_sign_eq_of_deriv_neg hd (sub_eq_zero.mpr u.fix)
  obtain ⟨I,hI,hi⟩:=((show ∀ᶠ y in 𝓝[<] x,y∈Ioo 0 x from Ioo_mem_nhdsLT u.ray.pos).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨J,hJ,hj⟩:=((show ∀ᶠ y in 𝓝[>] x,y∈Ioo x R from Ioo_mem_nhdsGT hx).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨I,J,hJ.1,hI.2.trans hJ.1,fun _ h=>hr _ ⟨hI.1.trans_le h.1,h.2.trans hJ.2.le⟩,
    sign_eq_one_iff.mp (hi.trans (sign_pos (sub_pos.mpr hI.2))),
    sign_eq_neg_one_iff.mp (hj.trans (sign_neg (sub_neg.mpr hJ.1)))⟩
namespace Ledge
variable (w:Ledge p m I J)
include w
theorem keeps (h:Area p) (ha:Pin p m a) (hz:p.field.eval m=0):
    ∀ᶠ z in 𝓝 (code p),Ledge (Basin.form z) (a z) I J:=by
  have hv (x:ℝ) (hx:x∈Icc I J):Tendsto (fun v=>δ (Basin.form v) (a v) x) (𝓝 (code p)) (𝓝 (δ p m x)):=by
    simpa [ha.point] using (Vale.echo_cont h.toIndex ha hz (w.2.1 _ hx)).tendsto
  filter_upwards [band h.toIndex ha hz w.2.1,(hv _ ⟨le_rfl,w.1.le⟩).eventually (Ioi_mem_nhds w.2.2.1),
    (hv _ ⟨w.1.le,le_rfl⟩).eventually (Iio_mem_nhds w.2.2.2)] with v hh hl hr
  exact ⟨w.1,hh,hl,hr⟩
theorem falls (he:p.field.eval m=0) (hm:0<m.2):∃ x∈Icc I J,Cross p m x:=by
  obtain ⟨x,hx,hz,_⟩:=find_cross false (f:=δ p m) w.1 (fun r hr=>((w.2.1 _ hr).regular he).1.sub analyticAt_id)
    ⟨w.2.2.1.le,w.2.2.2.le⟩
  exact ⟨x,hx,he,hm,w.2.1 _ hx,sub_eq_zero.mp hz⟩
theorem core (he:p.field.eval m=0) (hm:0<m.2):Core p m J:=by
  obtain ⟨x,hx,u⟩:=w.falls he hm
  refine ⟨u.ray.pos.trans_le hx.2,?_,w.2.2.2⟩
  intro t ht;rcases le_total I t with hv|hv
  · exact w.2.1 t ⟨hv,ht.2⟩
  exact disk_return u.periodic u.surrounds he (horiz p) u.ray.pos u.launch_mem t ⟨ht.1,hv.trans hx.1⟩
theorem curl (he:p.field.eval m=0) (hm:0<m.2) (ht:p.field.trace m<0):∃ L,Curl p m L I J:=by
  obtain ⟨x,hx,u⟩:=w.falls he hm
  obtain ⟨L,_,hL,hl,_,he',_⟩:=sink_window u ht (w.2.1 _ ⟨le_rfl,w.1.le⟩).pos hx.1
  exact ⟨L,he,hm,ht,hl,w.1,fun t h=>(w.core he hm).2.1 t ⟨hL.trans_le h.1,h.2⟩,he',w.2.2.1,w.2.2.2⟩
end Ledge
end Chambers.Jetty