import JettyLedge261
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
open Vale (depth)
def loss (u:Patch×ℝ):ℝ:=1+u.1.2.1+u.2*(2*u.1.1.2*u.1.2.1+u.1.2.2.1)-u.2^2-u.1.1.2*u.2^3
theorem loss_eq (z:Patch) (t:ℝ):depth (route z t)=depth z-t*loss (z,t):=by
  simp [route,direction,Vale.depth,loss,Ascend.height,Basin.form,Ascend.base,Ascend.ceiling,Params.t];ring
theorem fall (h:Area p):∀ᶠ u:Patch×ℝ in 𝓝 (code p,0),0<u.2 → depth u.1≤0 → depth (route u.1 u.2)<0:=by
  have hc:Continuous loss:=by unfold loss;fun_prop
  have hv:0<loss (code p,0):=by simpa [loss,code,Ascend.base] using add_pos zero_lt_one h.pos
  filter_upwards [hc.continuousAt.eventually_const_lt hv] with u hu ht hd
  rw [loss_eq];exact sub_neg.mpr (hd.trans_lt (mul_pos ht hu))
theorem weak_mission (hq:w.chart.q<0) (ha:Pin w.chart w.src a) (k:Ledge w.chart w.src I J):
    ∀ᶠ u:Patch×ℝ in 𝓝 (code w.chart,(0:ℝ)),0<u.2 → Vale.depth u.1≤0 → Seal a J u.1 → Trip a (route u.1 u.2):=by
  obtain ⟨hm,he⟩:=w.mark hq
  have hc:=w.range.negative_C hq
  obtain ⟨s,hs⟩:=Crest.tip w.range hc
  obtain ⟨V⟩:=Crest.Below.twin w.range hq hs w.focus w.upper w.tr_le (i:=1) zero_le_one
  have hb:=deny (V.up.moves ha w.range hc hs w.focus w.upper (k.core w.zero w.upper) w.tr_le (fun _=>w.toCargo.nonnegative hq))
  have ht:Tendsto transfer (𝓝 (code w.chart,(0:ℝ))) (𝓝 (first w.chart (Vale.raise 1))):=by
    simpa only [transfer_start] using transfer_cont.tendsto (code w.chart,(0:ℝ))
  have hv:Tendsto (fun u:Patch×ℝ=>route u.1 u.2) (𝓝 (code w.chart,(0:ℝ))) (𝓝 (code w.chart)):=ht.fst_nhds.fst_nhds
  have hy:0<(a (code w.chart)).2:=by rw [ha.point];exact w.upper
  filter_upwards [ht.eventually hb,fall w.range,hv.eventually (Vale.Germ.true_sink hm (he ▸ ha)),
    hv.eventually (k.keeps w.range ha w.zero),hv.eventually (repin ha),hv.eventually (Trident.vicinity w.range hq),
    hv.eventually (ha.smooth.continuousAt.snd.eventually_const_lt hy)] with u hu hd hz hh ha hl hy hr hd' hs
  rw [transfer_end u] at hu
  obtain ⟨hz,htr⟩:=hz (hd hr hd')
  obtain ⟨L,k⟩:=hh.curl hz hy htr
  exact ⟨hl.1,pair (k.prepared hl.1 ha (hu hr hs)) htr⟩
theorem collapses (hq:w.chart.q<0):w.c=0:=by
  rcases w.root with h|h
  · exact h.1
  exfalso
  obtain ⟨I,J,hj,k⟩:=ledge h (w.descending hq h)
  obtain ⟨a,ha⟩:=w.graph
  obtain ⟨T,hT,h⟩:=Motion.duration (w.weak_mission hq ha k)
  apply w.obstruction (a:=a) hT
  filter_upwards [w.here.eventually h,w.pointed ha,w.radius.eventually (Iio_mem_nhds hj),
    w.here.eventually (k.keeps w.range ha w.zero),w.here.eventually (Trident.vicinity w.range hq)]
    with n hh he hl hu hv t ht
  rcases ht.1.eq_or_lt with rfl|ht'
  · rw [route_start,Trip,form_code,he]
    exact ⟨hv.1,⟨w.nests n⟩⟩
  rw [form_code] at hv
  have hs:=Basin.negative ((w.nests n).least hv.1)
  apply hh t ht ht'
  · change Ascend.height (w.v n) (Ascend.base (w.v n))≤0
    rw [←height_eq hs.range];exact hs.R_A
  rw [Seal,form_code,he]
  rw [form_code,he] at hu
  have hv:=hu.core (w.nests n).low.zero (w.nests n).low.pos
  exact ⟨w.sink n,hv,(w.nests n).sealed hl hv⟩
end Arrival
end Chambers.Jetty