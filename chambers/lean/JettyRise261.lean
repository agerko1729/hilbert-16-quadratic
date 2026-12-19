import JettyPress261
import AscendValeLever261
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
theorem hold (ht:w.chart.field.trace w.src<0) (ha:Pin w.chart w.src a)
    (hl:L≤J) (hL:δ w.chart w.src L<0) (hJ:δ w.chart w.src J<0)
    (hh:∀ r∈Icc L J,HasRay w.chart.field w.src r):
    ∀ᶠ v in 𝓝 (code w.chart),∀ u∈Ioo L J,0<echo a (u,v) → Curl (Basin.form v) (a v) L u J:=by
  have hv (r:ℝ) (hr:r∈Icc L J) (h:δ w.chart w.src r<0):∀ᶠ v in 𝓝 (code w.chart),δ (Basin.form v) (a v) r<0:=by
    rw [←ha.point] at h
    exact (Vale.echo_cont w.range.toIndex ha w.zero (hh r hr)).eventually_lt_const h
  rw [←ha.point] at ht
  have hz:0<(a (code w.chart)).2:=by rw [ha.point];exact w.upper
  filter_upwards [ha.trueAt,ha.smooth.continuousAt.snd.eventually_const_lt hz,(continuity ha).eventually_lt_const ht,
    band w.range.toIndex ha w.zero hh,hv L ⟨le_rfl,hl⟩ hL,hv J ⟨hl,le_rfl⟩ hJ] with v h₀ hy ht hr hl hj x hx hp
  exact ⟨h₀,hy,ht,hx.1,hx.2,hr,hl,hp,hj⟩
theorem primary (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0) (ha:Pin w.chart w.src a)
    (hc:Cross w.chart w.src x):∀ᶠ t in 𝓝[>] (0:ℝ),0<echo a (x,straight (raise 1) (code w.chart,t)):=by
  have hk:=Vale.echo_gain w.range ha hc (Vale.lever_up w.range ha hc (w.flat hq ht hc) zero_lt_one)
  have hv:Tendsto (fun t:ℝ=>((x,code w.chart),t)) (𝓝 0) (𝓝 ((x,code w.chart),0)):=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he:echo a (x,code w.chart)=0:=by
    change δ w.chart (a (code w.chart)) x=0
    rw [ha.point];exact sub_eq_zero.mpr hc.fix
  filter_upwards [(hv.eventually hk).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t hh ht
  exact he.symm.trans_lt (hh ht)
theorem between (hq:w.chart.q<0) (ht:w.chart.field.trace w.src<0)
    (h:Cross w.chart w.src x) (k:Cross w.chart w.src y) (hx:x<y)
    (hg:∀ t∈Ioc 0 y,HasRay w.chart.field w.src t):∃ u∈Ioo x y,δ w.chart w.src u<0:=by
  by_contra! he
  have hc (u:ℝ) (hu:u∈Ioo x y):Cross w.chart w.src u:=by
    have hp:=h.ray.pos.trans hu.1
    have hv:=w.nonpos hq ht hp (fun _ ht=>hg _ ⟨ht.1,ht.2.trans hu.2.le⟩)
    exact ⟨w.zero,w.upper,hg _ ⟨hp,hu.2.le⟩,sub_eq_zero.mp (le_antisymm hv (he u hu))⟩
  obtain ⟨u,hu,hv⟩:=exists_between hx
  obtain ⟨v,hh,hg⟩:=exists_between hv
  let s:Stack w.chart w.src:=⟨x,u,v,hu,hh,h,hc u ⟨hu,hv⟩,hc v ⟨hu.trans hh,hg⟩,ht.ne⟩
  have he:y=x ∨ y=u ∨ y=v:=s.all ⟨k.ray,sub_eq_zero.mpr k.fix⟩
  rcases he with he|he|he <;>linarith
end Arrival
end Chambers.Jetty