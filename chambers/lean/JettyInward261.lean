import JettyLabelled261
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
variable {f:Coeff} {r:ℝ} {k:Sct.Jump.Knot (code p)}
open Sct.Jump.Wire.Flex (Panel)
theorem shrunk (h:Dock p) (hf:Label f p) (hr:0<r):
    ∀ᶠ w in 𝓝 (initial p),w∈Visit f → ∀ G,(decode w.2.1).field.PeriodicOrbit G →
      G⊆Metric.ball (Ascend.vertex p) r:=by
  obtain ⟨a,ha⟩:=Vale.pin h.mark
  let m:=Ascend.vertex p
  have ht:=Vale.point_trace h.mark
  obtain ⟨d,hd,hh⟩:=shrinks ht (half_pos hr)
  have hb:Continuous (fun w:Plane×ℝ=>FourCycles.launch w.1 w.2):=by unfold FourCycles.launch;fun_prop
  have hz:FourCycles.launch m 0=m:=by simp [FourCycles.launch,show ((0,0):Plane)=0 from rfl]
  have hv:=hb.tendsto (m,0)
  change Tendsto _ _ (𝓝 (FourCycles.launch m 0)) at hv
  rw [hz] at hv
  obtain ⟨R,hR,hv⟩:=prod_radius (hv.eventually (Metric.ball_mem_nhds _ hd))
  obtain ⟨J,hj,hc⟩:=Vale.second_range h.mark h.first h.strength hR
  have ht:Tendsto (fun w:Observation=>w.2.1) (𝓝 (initial p)) (𝓝 (code p)):=continuousAt_snd.fst
  have hm:Tendsto (fun w:Observation=>w.2.2) (𝓝 (initial p)) (𝓝 m):=continuousAt_snd.snd
  have hg:=((Basin.model_cont (v:=code p) h.mark.toArea.toIndex).tendsto.comp ht).prodMk_nhds hm
  filter_upwards [((Hopf.params.tendsto _).comp hg).eventually hh,hm.eventually hv,
    hm.eventually (Metric.ball_mem_nhds _ (half_pos hr)),h.curls ha hc.2.1] with w hh hv hw he hu G hG
  simp only [Function.comp_apply,model_field,Flow.field_coefficients] at hh
  obtain ⟨_,hp,L,b⟩:=he hu.1
  obtain ⟨v⟩:=full hf hu hp b
  have hs:Surrounds G w.2.2:=(Corners.scope hp.right ((Basin.negative (v.least hp)).negative_C hp.right) v.good).surround hG
  obtain ⟨u,_,hy,he⟩:=launches hG hs
  have ht:=disk_return hG hs b.zero (horiz _) hy (he true) _ ⟨hy,le_rfl⟩
  have hk:=periodic_fixed hG hs b.zero (horiz _) hy (he true)
  have hl:u true≤v.c:=by
    rcases v.all ⟨ht,sub_eq_zero.mpr hk⟩ with hl|hl
    · exact hl.trans_le v.lc.le
    exact hl.le
  have hj:=hl.trans_lt ((within v b).trans hj)
  have he:=hh (horiz _) b.zero _ hG hs ⟨_,he true,hv _ ((abs_of_pos hy).trans_lt hj)⟩
  intro t hT
  exact (dist_triangle t w.2.2 m).trans_lt ((add_lt_add (he hT) hw).trans_eq (add_halves r))
theorem inward (h:Dock p) (hf:Label f p) (P:Panel (code p) k):
    ∀ᶠ w in 𝓝 (initial p),w∈Visit f → P.gap w.2.1≤0:=by
  let m:=Ascend.vertex p
  let z:=P.S.a (code p)
  have hz:m.2<z.2:=(lt_add_of_pos_right _ k.top).trans_eq P.S.info.high
  have he:z≠m:=fun he=>hz.ne (congrArg Prod.snd he.symm)
  let r:=dist z m/2
  have hr:0<r:=half_pos (dist_pos.mpr he)
  have hv:Tendsto (fun w:Observation=>w.2.1) (𝓝 (initial p)) (𝓝 (code p)):=continuousAt_snd.fst
  filter_upwards [h.shrunk hf hr,hv.eventually (P.emits (Metric.ball_mem_nhds z hr))] with w hh hg hw
  by_contra! hn
  obtain ⟨G,hG,t,ht,hz⟩:=hg hn
  have ht':dist t m<r:=hh hw G hG ht
  have hz':dist z t<r:=(dist_comm ..).trans_lt hz
  exact (lt_irrefl (dist z m)) ((dist_triangle z t m).trans_lt ((add_lt_add hz' ht').trans_eq (add_halves _)))
end Dock
end Chambers.Jetty