import AscendEachDemote261
import AscendEachGlow261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Glow
open FlatSheet.Mark (pivot args')
variable (b : FlatSheet.Mark p) (H : Signed (field (model p)) (vertex p))

theorem origin_ne (hn : Shelf.grade p≠0) : T b H (pivot p)≠0 := by
  have h := (b.jet_all H).self_of_nhds.2
  rw [show sheet p (FlatSheet.axis p)=p from b.focus.sheet_eq] at h
  have he : Hopf.first (model p) (vertex p)≠0 := mt (Shelf.grade_zero b.focus).mpr hn
  have hv := mul_ne_zero (Chambers.Hopf.pref_pos (model p,vertex p) 2 (FlatSheet.focus_trace b.focus)).ne'
    (div_ne_zero he (by norm_num : (8:ℝ)≠0))
  have hb : B b H (pivot p)≠0 := by
    unfold B
    rw [Function.comp_apply,b.args_zero,FlatSheet.D,FlatSheet.origin,h]
    exact div_ne_zero hv (b.margin_positive H).ne'
  rw [T,show (pivot p).1=0 from rfl,zero_mul,add_zero]
  exact mul_ne_zero (by norm_num) hb

include H in
theorem zero_safe (hn : Shelf.grade p≠0) :
    ∀ᶠw in 𝓝 (pivot p),¬unitAt (fit p w.2) (b.map w.2) w.1 := by
  filter_upwards [Glow.test b H,(T_reg b H).continuousAt.eventually_ne (origin_ne b H hn)] with w hw hh hs
  have he := (hw.root hs.1).2
  rw [hs.2] at he
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs.1.ray.pos.ne') hw.scale.ne') hh he.symm

include H in
theorem zero_guard (hn : Shelf.grade p≠0) (d : Base) : Guard p b.map 0 (slice x p) d := by
  let o := ((d,(base p,(0:ℝ))),(0:ℝ))
  have hp : ContinuousAt guidePoint o := by unfold guidePoint L;fun_prop
  have hm : Tendsto guidePoint (𝓝 o) (𝓝 (pivot p)) := by simpa only [guidePoint,o,L₀,pivot] using hp.tendsto
  exact (hm.eventually (zero_safe b H hn)).mono fun _ h _ _=>h

end Glow

theorem Minimal.high (h : Minimal x p) : Shelf.grade p=0 := by
  obtain ⟨b⟩ := FlatSheet.exists_mark (h.alert.flat h.alert.mark.choose_spec h.cold).2 h.alert.close.side
  let k := Glow.bridge b h.alert
  obtain ⟨H⟩ := (FlatSheet.focus_trace b.focus).sectionFlow
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · have hg : ∀ᶠd in 𝓝 (backStep p 0), Shield p (slice x p) d := by
      apply k.tilt
      rintro r (⟨rfl,_⟩|hr)
      · exact Glow.zero_guard b H hn _
      exact (back_guard h.alert k h.cold hr).2
    have hc : Continuous (backStep p) := by unfold backStep;fun_prop
    obtain ⟨t,ht,hg⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
      ((hc.continuousAt.eventually hg).filter_mono nhdsWithin_le_nhds)).exists
    exact h.launch h.alert.close (fun _ h=>h) (back_down h.alert b.focus he ht) hg
  let d := coast (p.A/2)
  refine h.launch h.alert.close (fun _ h=>h) (move_down h.alert (half_pos b.range.pos) (.inr (half_lt_self b.range.pos))) ?_
  apply Eventually.self_of_nhds
  apply k.tilt
  rintro r (⟨rfl,_⟩|hr)
  · exact Glow.zero_guard b H hn d
  exact ((back_guard h.alert k h.cold hr).1.not_ge he.le).elim

end Chambers.Ascend.Duets.OneEach
