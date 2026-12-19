import JettyCollapse261
import AscendValePoints261
import LocalLaunch261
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
theorem tiny (hq:w.chart.q<0) (ha:Pin w.chart w.src a):
    ∃ r>0,∀ᶠ v in 𝓝 (code w.chart),∀ x∈Ioc 0 r,HasRay (Basin.form v).field (a v) x:=by
  obtain ⟨hm,he⟩:=w.mark hq
  have ht:ZeroTrace (field (model w.chart)) w.src:=he.symm ▸ Vale.point_trace hm
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  have hv:Tendsto (fun z:Patch=>(model (Basin.form z),a z)) (𝓝 (code w.chart)) (𝓝 (model w.chart,w.src)):=by
    rw [←ha.point]
    exact (Vale.input_reg w.range.toIndex ha).continuousAt.tendsto
  refine ⟨R/2,half_pos hR,?_⟩
  filter_upwards [((Hopf.params.tendsto _).comp hv).eventually hg,ha.trueAt] with v hh hs x hx
  simp only [Function.comp_apply,model_field,Flow.field_coefficients] at hh
  exact hh x ((abs_of_pos hx.1).trans_lt (hx.2.trans_lt (half_lt_self hR))) hs hx.1
theorem to_zero (hq:w.chart.q<0):Tendsto (fun n=>(w.nests n).c) tail (𝓝 0):=by
  rw [←w.collapses hq];exact w.radius
theorem silent (hq:w.chart.q<0) (hj:0<J) (hg:∀ t∈Ioc 0 J,HasRay w.chart.field w.src t):
    δ w.chart w.src J≤0:=by
  obtain ⟨a,ha⟩:=w.graph
  obtain ⟨r,hr,hv⟩:=w.tiny hq ha
  have hu:=band w.range.toIndex ha w.zero (L:=r) (J:=J) (fun t ht=>hg t ⟨hr.trans_le ht.1,ht.2⟩)
  have ht:=((Vale.echo_cont w.range.toIndex ha w.zero (hg _ ⟨hj,le_rfl⟩)).tendsto.comp w.here)
  rw [ha.point,form_code] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [w.here.eventually hv,w.here.eventually hu,w.pointed ha,
    (w.to_zero hq).eventually (Iio_mem_nhds hj)] with n hv hu he hh
  rw [form_code,he] at hv hu
  simp only [Function.comp_apply,form_code,he]
  refine ((w.nests n).outside hh ?_).le
  intro t ht
  rcases le_total t r with h|h
  · exact hv _ ⟨(w.nests n).mid.ray.pos.trans_le ht.1,h⟩
  exact hu _ ⟨h,ht.2⟩
theorem turns (hq:w.chart.q<0):Hopf.first (model w.chart) (Ascend.vertex w.chart)=0 ∧ 5<Focused.strength w.chart:=by
  obtain ⟨hm,he⟩:=w.mark hq
  obtain ⟨a,ha⟩:=w.graph
  obtain ⟨r,hr,hv⟩:=w.tiny hq ha
  have hh:=hv.self_of_nhds
  rw [form_code,ha.point] at hh
  have hle (t:ℝ) (ht:t∈Ioo 0 r):δ w.chart (Ascend.vertex w.chart) t≤0:=by
    rw [←he];exact w.silent hq ht.1 (fun _ hu=>hh _ ⟨hu.1,hu.2.trans ht.2.le⟩)
  have hz:vel (model w.chart) (Ascend.vertex w.chart)=0:=(evalu ..).symm.trans hm.zero
  have hf:Hopf.first (model w.chart) (Ascend.vertex w.chart)=0:=by
    rcases hm.nonneg.eq_or_lt with he|he
    · exact he.symm
    obtain ⟨t,ht,hu⟩:=positive_test hz ((Ascend.trace ..).symm.trans hm.weak)
      (hm.positive.trans_eq (field_det (model w.chart) _)) he hr
    exact (hu.not_ge (hle t ht)).elim
  refine ⟨hf,w.range.strength.lt_of_ne ?_⟩
  intro he
  obtain ⟨P,hP⟩:=Vale.order_exists hm ⟨hf,he.symm⟩
  obtain ⟨t,ht,hu⟩:=Hopf.stable_test P (Vale.point_trace hm) (mul_pos hP (show (0:ℝ)<1 by norm_num)) hr
  have hs:0<δ w.chart (Ascend.vertex w.chart) t:=by
    simpa [Hopf.displacement,model_field,δ] using hu.self_of_nhds hz
  exact hs.not_ge (hle t ht)
end Arrival
end Chambers.Jetty