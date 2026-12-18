import AscendEachPin261
import AscendEachDefend261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Glow
open FlatSheet.Mark (pivot)
variable {b : FlatSheet.Mark p} {H : Signed (field (model p)) (vertex p)}

theorem Pin.local_guard (u : Pin b H) (h : Minimal x p) :
    ∀ᶠw in 𝓝 (pivot p,(0:ℝ)),w.1∈track x p b.map → 0<w.2 →
      0<height p (u.traceP w) ∧ ¬Danger (fit p (u.traceP w)) := by
  let o := (pivot p,(0:ℝ))
  have hc : ContinuousAt (fun z : (Point × ℝ) × ℝ=>(z.2,z.1.1.2)) (o,0) := by fun_prop
  have hp : Tendsto (fun z : (Point × ℝ) × ℝ=>(z.2,u.traceP z.1)) (𝓝 (o,0)) (𝓝 (pivot p)) := by
    exact continuousAt_snd.prodMk_nhds (u.tendsto.comp continuousAt_fst)
  have hu : ∀ᶠz in 𝓝 (o,(0:ℝ)),0<z.1.2 →
      Test b H (z.2,z.1.1.2) ∧ Test b H (z.2,u.traceP z.1) ∧ T b H (z.2,u.traceP z.1)<T b H (z.2,z.1.1.2) := by
    filter_upwards [hc.eventually (test b H),hp.eventually (test b H),u.depress h.high] with z hv hw hd ht
    exact ⟨hv,hw,hd ht⟩
  obtain ⟨R,hR,hU⟩ := Motion.duration hu
  have htest : ∀ᶠw in 𝓝 o,w.1∈track x p b.map → 0<w.2 →
      0<height p (u.traceP w) ∧ ∀r∈Ioo 0 R,¬unitAt (fit p (u.traceP w)) (b.map (u.traceP w)) r := by
    filter_upwards [u.level,continuousAt_fst.fst.eventually_mem (Iio_mem_nhds hR),hU] with w hl hr hU hw ht
    change b.scaled H (u.path w) = _ at hl
    rw [u.pinned] at hl
    exact defend hw.1.1 hw.2 hr.le hl (fun t ht' => hU t ht' ht)
  have hguard : ∀ᶠw in 𝓝 o,w.1∈track x p b.map ∧ 0<w.2 → ¬Danger (fit p (u.traceP w)) := by
    apply minimal_guard b h u.tendsto
    filter_upwards [continuousAt_fst.eventually htest,continuousAt_snd.eventually_mem (Iio_mem_nhds hR)]
      with z hz hr hw hu
    exact (hz hw.1 hw.2).2 _ ⟨hu.1.ray.pos,hr⟩ hu
  exact (htest.and hguard).mono fun _ w h ht=>⟨(w.1 h ht).1,w.2 ⟨h,ht⟩⟩
end Glow

theorem Minimal.impossible (h : Minimal x p) : False := by
  obtain ⟨b⟩ := FlatSheet.exists_mark (h.alert.flat h.alert.mark.choose_spec h.cold).2 h.alert.close.side
  obtain ⟨H⟩ := (FlatSheet.focus_trace b.focus).sectionFlow
  obtain ⟨u⟩ := Glow.pin b H
  apply h.descend (Glow.approaches b h) u.traceP u.begins
    (u.smooth.eventually_analyticAt.mono fun _ hv=>hv.continuousAt)
  · filter_upwards [Motion.Fix.begins u] with z hz hK
    rw [Glow.Pin.traceP,hz];exact hK.1
  · filter_upwards [u.speed h.alert,u.local_guard h] with z hv hh ht hs
    obtain ⟨h₁,h₂⟩ := hh ht hs
    refine ⟨hv,Eventually.of_forall fun s=>?_,h₁,h₂⟩
    simp only [u.ordinate,le_refl]
  apply drops u.rate u.begins b.range
  simp [effect,coast]

theorem Interior.balanced (h : Interior x p) : Balanced x := by
  have go {x : U} {p : Params} (h : Interior x p) (hd : 0≤depth p) : Balanced x := by
    rcases hd.eq_or_lt with hd|hd
    · exact all_matched h hd.symm
    rcases le_or_gt p.q (2/3) with hq|hq
    · exact low_q h hq
    by_contra hn
    exact (minimum h hq hd hn).choose_spec.impossible
  rcases le_or_gt 0 (depth p) with hd|hd
  · exact go h hd
  have he : 0<depth p.flipped := lt_of_not_ge (fun hi=>hd.not_ge ((depth_back h.1.toLargerSide).mp hi))
  simpa only [mirrorX_twice] using (go h.flip he.le).flip

end Chambers.Ascend.Duets.OneEach
