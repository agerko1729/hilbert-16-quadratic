import JettyMinimumTrace261
import AscendValeCurve261
import AscendValePace261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
theorem larger_span (h:Cross p m x):∃ R>x,∀ s∈Ioc 0 R,HasRay p.field m s:=by
  have ha : ∀ᶠ y in 𝓝 x, HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (h.ray.family h.zero).2
  obtain ⟨l,r,hr,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨R,hx,ht⟩:=exists_between hr.2
  refine ⟨R,hx,?_⟩
  intro s hs
  rcases le_total s x with hh|hh
  · exact disk_return h.periodic h.surrounds h.zero (horiz p) h.ray.pos h.launch_mem s ⟨hs.1,hh⟩
  exact hv ⟨hr.1.trans_le hh,hs.2.trans_lt ht⟩
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
variable {a:Patch→Plane}
namespace Arrival
open Crest.Transfer (Input first step advance)
variable (w:Arrival p)
open Vale (echo straight raise)
variable {d:Base} {u:ℝ}
theorem mark (hq:w.chart.q<0):Basin.Mark w.chart ∧ w.src=Ascend.vertex w.chart:=by
  have ht:=w.weak hq
  have hz:=axis_zero w.range w.zero
  rw [hz.2.2.2.2,Params.h] at ht
  have h₁:0<1+w.src.2:=add_pos zero_lt_one w.upper
  have he:w.src.2=w.chart.A:=sub_eq_zero.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right w.upper.ne')).resolve_right h₁.ne')
  have hm:Basin.Mark w.chart:=⟨w.range,by rw [Params.α,←he,hz.2.2.1,neg_zero,zero_div]⟩
  exact ⟨hm,Prod.ext (hz.2.1.trans (he.symm ▸ hm.anchor)) he⟩
theorem descending (hq:w.chart.q<0) (h:Cross w.chart w.src w.c):deriv (δ w.chart w.src) w.c<0:=by
  have hf:deriv (δ w.chart w.src) w.c≤0:=by
    rw [←Vale.pace_eq h.zero h.ray]
    apply le_of_tendsto ((Vale.pace_cont h.zero h.ray).tendsto.comp ((w.lands.mono_left tail_le).prodMk_nhds w.radius))
    apply Eventually.of_forall;intro n
    change Vale.pace ((model (w.v n),w.a n),(w.nests n).c)≤0
    rw [Vale.pace_eq (w.nests n).mid.zero (w.nests n).mid.ray]
    exact (w.nests n).slopes.2.le
  obtain ⟨hm,_⟩:=w.mark hq
  have hg:= (Vale.grade_pos hm).mpr (hm.nonneg.lt_of_ne (fun he=>(hm.rises he.symm h).not_ge hf))
  refine hf.lt_of_ne ?_
  intro he
  obtain ⟨R,hr,hret⟩:=larger_span h
  have hs:=Vale.right_pos (f:=δ w.chart w.src) ((h.ray.regular h.zero).1.sub analyticAt_id)
    (sub_eq_zero.mpr h.fix) he (Vale.curve_positive hm hg h he)
  obtain ⟨J,hj,hc,hu⟩:=(hs.and (Ioo_mem_nhdsGT hr)).exists
  exact hj.not_ge (w.last h.ray.pos hc (fun _ h=>hret _ ⟨h.1,h.2.trans hu.le⟩))
end Arrival
end Chambers.Jetty