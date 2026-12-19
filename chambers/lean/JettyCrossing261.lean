import JettyFlank261
import DuplexCover261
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
open Sct.Jump.Wire.Flex (Panel)
variable {k:Sct.Jump.Knot (code w.chart)} {b:Bool}
theorem passage (P:Panel (code w.chart) k) (hp:signed b (fderiv ℝ P.gap (code w.chart) (0,d))) (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0)
    (ha:Pin w.chart w.src a) (hj:w.c<J) (hc:Core w.chart w.src J) (hd:0<Vale.lever w.chart a w.c d):
    ∀ᶠ z:(ℝ×Patch)×ℝ in 𝓝 ((w.c,code w.chart),0),0<z.2 → echo a z.1=0 →
      flank b (P.gap z.1.2) →
      let y:=straight d (z.1.2,z.2)
      LeastSide (Basin.form y) ∧ model (Basin.form y)∈U ∧ ∃ L,Curl (Basin.form y) (a y) L z.1.1 J:=by
  have hu:=w.strong ht
  obtain ⟨L,_,hL,hl,_,hneg,_⟩:=sink_window hu ht hu.ray.pos le_rfl
  have hspan:=w.hold ht ha (hl.trans hj).le hneg hc.2.2 (fun t hs=>hc.2.1 _ ⟨hL.trans_le hs.1,hs.2⟩)
  let f (z:(ℝ×Patch)×ℝ):=straight d (z.1.2,z.2)
  have hv:Continuous f:=by unfold f straight;fun_prop
  have he:Tendsto f (𝓝 ((w.c,code w.chart),(0:ℝ))) (𝓝 (code w.chart)):=by
    simpa [f,straight] using hv.tendsto ((w.c,code w.chart),0)
  have hgain:=gain P.analytic hp
  have hb:Continuous (fun z:(ℝ×Patch)×ℝ=>(z.1.2,z.2)):=by fun_prop
  have hh:0<Trident.G (Basin.form (code w.chart)):=by rw [form_code];exact (w.contacts hq ht).2.2.2
  have hg:∀ᶠ v in 𝓝 (code w.chart),0<Trident.G (Basin.form v):=
    (Trident.cont_data w.range hq w.src).1.eventually_const_lt hh
  filter_upwards [Vale.echo_gain w.range ha hu hd,he.eventually hspan,he.eventually (Trident.vicinity w.range hq),
    he.eventually P.rails,he.eventually hg,(hb.tendsto ((w.c,code w.chart),0)).eventually hgain,
    continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds hl hj)] with v hh hs hv hk hg hm hl ht hz hd
  have hu:=hs _ hl (hz.symm.trans_lt (hh ht))
  exact ⟨hv.1,clear P hk hu hv.1 hg (hm ht hd),_,hu⟩
theorem crossing (P:Panel (code w.chart) k) (hp:signed b (fderiv ℝ P.gap (code w.chart) (0,d)))
    (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0)
    (ha:Pin w.chart w.src a) (hj:w.c<J) (hc:Core w.chart w.src J)
    (hd:w.Favours a d) (hf:∀ᶠ n in (tail:Filter ℕ),flank b (P.gap (code (w.v n)))):False:=by
  obtain ⟨T,hT,hu⟩:=Motion.duration (w.passage P hp hq ht ha hj hc hd.2)
  apply w.forbid (a:=a) hT hd.1
  filter_upwards [(w.radius.prodMk_nhds w.here).eventually hu,w.pointed ha,hf,
    w.here.eventually (Trident.vicinity w.range hq)] with n hu hb hf hn t ht
  rcases ht.1.eq_or_lt with rfl|ht'
  · simp only [straight,zero_smul,add_zero,Prod.mk.eta,Trip,form_code,hb]
    exact ⟨hn.1,⟨w.nests n⟩⟩
  have he:echo a ((w.nests n).c,code (w.v n))=0:=by
    change δ (w.v n) (a (code (w.v n))) _=0
    rw [hb];exact sub_eq_zero.mpr (w.nests n).mid.fix
  let F (t:ℝ):=model (Basin.form (straight d (code (w.v n),t)))
  have hz:F 0=model (w.v n):=by simp [F,straight]
  have hv:Continuous F:=by
    change Continuous (fun t:ℝ=>model (fit (w.v n) (Ascend.base (w.v n)+t • d)))
    exact (fit_cont _).comp (by fun_prop)
  have hh:∀ s∈Icc 0 T,F s∈U:=by
    intro s hs
    rcases hs.1.eq_or_lt with rfl|hs'
    · rw [hz];exact (w.nests n).live
    exact (hu s hs hs' he hf).2.1
  have hj:JoinedIn U (F 0) (F t):=by
    have hb:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,hT.le⟩).image' hv.continuousOn
    exact (hb.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,hT.le⟩) _ (mem_image_of_mem _ ht)).mono
      (image_subset_iff.mpr hh)
  rw [hz] at hj
  rw [form_code] at hn
  have hct:(field (F t)).cycles.encard=2:=by
    rw [←Fence.Parity.count_join hj,(Corners.scope hn.1.right hn.2 (w.nests n).good).all,model_field]
    exact (w.nests n).count
  obtain ⟨hp,hh,L,hu⟩:=hu t ht ht' he hf
  exact ⟨hp,pair (hu.sized hp hh hct) hu.sink⟩
end Arrival
end Chambers.Jetty