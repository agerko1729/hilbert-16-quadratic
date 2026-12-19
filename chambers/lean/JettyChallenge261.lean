import JettyAhead261
import JettyQuiet261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
variable {a:Patch→Plane}
namespace Arrival
open Crest.Transfer (Input first step advance)
variable (w:Arrival p)
open Vale (echo straight raise)
variable {d:Base} {u:ℝ}
def Assured (a:Patch→Plane) (J:ℝ) (d:Base):Prop:=
  ∃ T>0,∀ᶠ n in (tail:Filter ℕ),∀ t∈Ioc 0 T,ClosedSide a (straight d (code (w.v n),t)) J
theorem advance_inner (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0)
    (ha:Pin w.chart w.src a) (hj:w.c<J) (hc:Core w.chart w.src J) (hd:0<Vale.lever w.chart a w.c d):
    ∀ᶠ z:(ℝ×Patch)×ℝ in 𝓝 ((w.c,code w.chart),0),0<z.2 → echo a z.1=0 →
      ClosedSide a (straight d (z.1.2,z.2)) J → Trip a (straight d (z.1.2,z.2)):=by
  have hu:=w.strong ht
  obtain ⟨L,_,hL,hl,_,hneg,_⟩:=sink_window hu ht hu.ray.pos le_rfl
  have hspan:=w.hold ht ha (hl.trans hj).le hneg hc.2.2 (fun t hs=>hc.2.1 _ ⟨hL.trans_le hs.1,hs.2⟩)
  let f (z:(ℝ×Patch)×ℝ):=straight d (z.1.2,z.2)
  have hv:Continuous f:=by unfold f straight;fun_prop
  have he:Tendsto f (𝓝 ((w.c,code w.chart),(0:ℝ))) (𝓝 (code w.chart)):=by
    simpa [f,straight] using hv.tendsto ((w.c,code w.chart),0)
  filter_upwards [Vale.echo_gain w.range ha hu hd,he.eventually hspan,he.eventually (Trident.vicinity w.range hq),
    he.eventually (repin ha),continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds hl hj)] with v hh hs hv hp hl ht hz hc
  obtain hk:=hs _ hl (hz.symm.trans_lt (hh ht))
  exact ⟨hv.1,pair (hk.prepared hv.1 hp hc) hk.sink⟩
theorem challenge (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0)
    (ha:Pin w.chart w.src a) (hj:w.c<J) (hc:Core w.chart w.src J)
    (hd:0<Vale.lever w.chart a w.c d) (hs:d.1<0):¬w.Assured a J d:=by
  rintro ⟨T,hT,hv⟩
  obtain ⟨R,hR,hu⟩:=Motion.duration (w.advance_inner hq ht ha hj hc hd)
  apply w.forbid (a:=a) (lt_min hT hR) hs
  filter_upwards [(w.radius.prodMk_nhds w.here).eventually hu,w.pointed ha,hv,
    w.here.eventually (Trident.vicinity w.range hq)] with n hu hb hv hn t ht
  rcases ht.1.eq_or_lt with rfl|ht'
  · simp only [straight,zero_smul,add_zero,Prod.mk.eta,Trip,form_code,hb]
    exact ⟨hn.1,⟨w.nests n⟩⟩
  have he:echo a ((w.nests n).c,code (w.v n))=0:=by
    change δ (w.v n) (a (code (w.v n))) _=0
    rw [hb];exact sub_eq_zero.mpr (w.nests n).mid.fix
  exact hu t ⟨ht'.le,ht.2.trans (min_le_right ..)⟩ ht' he (hv t ⟨ht',ht.2.trans (min_le_left ..)⟩)
end Arrival
end Chambers.Jetty