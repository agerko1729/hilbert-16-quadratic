import SurgeRelease261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Trip
variable (w:Trip f q C r m)
theorem noFold (hy:K r<m.2) (hg:m∈(field (F q C r)).good) (hx:Tendsto w.x tail (𝓝 x))
    (hz:Red q C r m x G) (hn:deriv (Confinement.delta (field (F q C r)) m) x=0):False:=by
  obtain ⟨T,hT,h⟩:=Fold.go w.camp hy hg hz.hit hn
  obtain ⟨t,ht,hu⟩:=((cuts w.camp.area).and (Ioo_mem_nhdsGT hT)).exists
  have hc:Continuous (fun u:Slice=>budget q (road u (contact q C r) t)):=
    (budget_cont q).comp (by unfold road;fun_prop)
  have hv:=((w.params.prodMk_nhds w.marks).prodMk_nhds hx).eventually h
  obtain ⟨i,hi,hk⟩:=(hv.and (w.params.eventually (hc.continuousAt.eventually_lt_const ht))).exists
  exact hk.not_ge (w.camp.toMin.le _ (hi (w.haul i) (w.red i).hit t ⟨hu.1,hu.2.le⟩))
include w in
theorem settled:Reef.Lens.Meets f .right:=by
  let z:=w.camp
  have he:(field (F q C r)).eval m=0:=(field_eval ..).trans z.zero
  rcases z.limit with ⟨hh,hb,h₀⟩|⟨ht,h₀⟩
  · have hg:m∈(field (F q C r)).good:=by
      refine ⟨he,?_⟩
      rw [field_trace,field_det,h₀];linarith only [z.room.det]
    rcases (show 0≤gap q C r from sub_nonneg.mpr z.area.toll).eq_or_lt with ha|ha
    · exact w.caught hh hb ha.symm
    exact (w.noWitness hg (w.signal hh hb ha)).elim
  rcases w.fork with ⟨_,hg⟩|⟨x,G,hx,h⟩
  · exact (h₀.ne hg).elim
  have hg:m∈(field (F q C r)).good:=(disk_marks _).subset_good ⟨G,
    strong_orbit h.orbit he (horizon (chart q C r)) ((field_trace ..).trans_ne h₀.ne) (z.room.surround h.orbit)⟩
  rcases h.up.eq_or_lt with hd|hd
  · exact (w.noFold ht hg hx h hd.symm).elim
  exact (w.noWitness hg (w.ordinary hx h hd)).elim
end Trip
theorem sink_class (hp:p.SmallRegion) (hf:Corners.Loaded 2 (model p) m) (hs:Sink p m):
    Reef.Lens.Meets (model p) .right:=by
  obtain ⟨r,hr⟩:=minimum (trailStart hp hf hs)
  obtain ⟨n,hn⟩:=hr.stay
  exact hn.trip.some.settled
theorem sink_access (hp:p.SmallRegion) (hf:Corners.Loaded 2 (model p) m) (hs:Sink p m):
    Reef.Rest (Corners.clockwise (model p) m):=by
  have he:p.field.eval m=0:=(field_eval (model p) m).trans hf.zero
  have ht:p.field.trace m<0:=(weight hp.hp he hf.pos.ne').trans_lt (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (sub_pos.mpr (hp.hp.1.trans hs.1)) (sub_pos.mpr hs.1))) hf.pos)
  exact Reef.Zoom.reaches (sink_class hp hf hs) (mul_pos_of_neg_of_neg ((field_trace ..).symm.trans_lt ht) neg_one_lt_zero)
end Chambers.Rock.Surge