import JettyOnly261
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
theorem downhill (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0) (ha:Pin w.chart w.src a):
    ∃ d:Base,d.1<0 ∧ 0<Vale.lever w.chart a w.c d:=by
  have hr:=w.strong ht
  have hu:=Vale.lever_up w.range ha hr (w.flat hq ht hr) zero_lt_one
  have hc:Continuous direction:=by unfold direction;fun_prop
  have hh:∀ᶠ t in 𝓝 0,0<Vale.lever w.chart a w.c (direction t):=
    ((Vale.lever_cont w.chart a w.c).comp hc).continuousAt.eventually_const_lt hu
  obtain ⟨t,ht,hv⟩:=(eventually_mem_nhdsWithin.and (hh.filter_mono
    (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨direction t,ht,hv⟩
theorem forbid {T:ℝ} (ht:0<T) (hd:d.1<0)
    (hr:∀ᶠ n in (tail:Filter ℕ),∀ t∈Icc 0 T,Trip a (straight d (code (w.v n),t))):False:=by
  have hn:w.chart.A<w.chart.A-T*d.1:=by linarith only [mul_neg_of_pos_of_neg ht hd]
  obtain ⟨n,hv,hu⟩:=(hr.and (w.here.snd_nhds.fst_nhds.eventually (Iio_mem_nhds hn))).exists
  let q:=w.v n
  let c (t:ℝ):=straight d (code q,t)
  let F (t:ℝ):=model (Basin.form (c t))
  have hz:F 0=model (w.v n):=by simp [F,c,straight,q]
  have hf:Continuous F:=by
    change Continuous (fun t:ℝ=>model (fit q (Ascend.base q+t • d)))
    exact (fit_cont q).comp (by fun_prop)
  have hh:∀ t∈Icc 0 T,F t∈U:=fun t ht=>(hv t ht).2.some.live
  have hj:JoinedIn U (F 0) (F T):=by
    have hb:=((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,ht.le⟩).image' hf.continuousOn
    exact (hb.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,ht.le⟩) _ (mem_image_of_mem _ ⟨ht.le,le_rfl⟩)).mono
      (image_subset_iff.mpr hh)
  rw [hz] at hj
  have hb:=hv T ⟨ht.le,le_rfl⟩
  have hk:=w.bound (Basin.form (c T)) (a (c T)) (w.fixed n).1 (w.fixed n).2 hb.1 ((w.joined n).trans hj) hb.2.some
  change w.chart.A≤(w.v n).A+T*d.1 at hk
  change (w.v n).A<w.chart.A-T*d.1 at hu
  linarith only [hk,hu]
end Arrival
end Chambers.Jetty