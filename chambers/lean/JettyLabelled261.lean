import JettyRecover261
import JettyLightBirth261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  (H:Signed (field (model p)) (Ascend.vertex p))
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
variable {f:Coeff}
theorem open_no_loop (h:Dock p) (hk:¬circuit (model p)):∀ᶠ v in 𝓝 (code p),¬circuit (F v):=by
  have hs:=h.mark.toArea.negative_simple h.dn h.mark.zero h.apos h.mark.positive
  exact (Basin.model_cont (v:=code p) h.mark.toArea.toIndex).eventually
    (Limit.simple_no_circuit hs h.mark.toArea.infinity hk)
theorem full (hf:Label f p) {w:Observation} (hw:w∈Visit f) (hu:LeastSide (decode w.2.1))
    (hc:Curl (decode w.2.1) w.2.2 L w.1 J):Nonempty (Pair (decode w.2.1) w.2.2):=
  pair (hc.sized hu hw.2.target_mem ((Fence.Parity.count_join hw.2).symm.trans hf.1)) hc.sink
theorem tangent (h:Dock p) (hf:Label f p):0≤Trident.G p:=by
  by_contra! hn
  obtain ⟨a,ha⟩:=Vale.pin h.mark
  obtain ⟨J,_,hh⟩:=Vale.second_range h.mark h.first h.strength zero_lt_one
  have hv:Tendsto (fun w:Observation=>w.2.1) (𝓝 (initial p)) (𝓝 (code p)):=continuousAt_snd.fst
  have ht:∀ᶠ v in 𝓝 (code p),Trident.G (Basin.form v)<0:=
    (Trident.cont_data h.mark.toArea h.dn 0).1.eventually_lt_const hn
  obtain ⟨w,hw,hu,he⟩:=((mem_closure_iff_frequently.mp hf.2).and_eventually
    ((h.curls ha hh.2.1).and (hv.eventually ht))).exists
  obtain ⟨_,hp,L,hr⟩:=hu hw.1
  obtain ⟨u⟩:=full hf hw hp hr
  obtain ⟨s⟩:=Oblique.negative_frame hp.left hp.right hp.theta
  have hd:0<Trident.G (decode w.2.1):=by
    rw [(Trident.names s ((Basin.negative (u.least hp)).negative_C hp.right)).1]
    exact Trident.other_pos s u.live u.good u.low.pos u.sink u.count.ge
  exact he.not_ge hd.le
theorem positive (h:Dock p) (hf:Label f p) (hn:circuit (model p)):0<Trident.G p:=
  (h.tangent hf).lt_of_ne (fun he=>h.sound.edgeCase he.symm h.mark.weak.le hn)
theorem within (u:Pair p m) (w:Curl p m L I J):u.c<J:=by
  obtain ⟨x,hx,hc,_⟩:=w.first
  obtain ⟨y,hy,hd,_⟩:=w.second
  have hf:=u.all ⟨hc.ray,sub_eq_zero.mpr hc.fix⟩
  have hg:=u.all ⟨hd.ray,sub_eq_zero.mpr hd.fix⟩
  have he:=hx.2.trans hy.1
  rcases hf with hf|hf <;>rcases hg with hg|hg <;>linarith only [hf,hg,he,u.lc,hy.2]
end Dock
end Chambers.Jetty