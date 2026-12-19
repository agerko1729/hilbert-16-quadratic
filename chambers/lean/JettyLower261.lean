import JettyStrict261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
namespace Curl
variable (w:Curl p m L I J)
include w
theorem good:m∈p.field.good:=by
  obtain ⟨_,_,h,_⟩:=w.first
  exact enclosed_good h.surrounds h.zero
theorem least (hp:LeastSide p):LeastBounds p:=by
  obtain ⟨r,_,s,hm⟩:=w.second
  have hz:m∈p.field.marks:=by
    by_contra! he
    have hv: (p.field.nest m)=∅:=not_nonempty_iff_eq_empty.mp he
    have h:=hit_count w.good (horiz p) w.sink.ne
    rw [hv,encard_empty,nonpos_iff_eq_zero,encard_eq_zero] at h
    exact Set.notMem_empty _ (h ▸ (show r∈hits p.field m from ⟨s.ray,sub_eq_zero.mpr s.fix⟩))
  have hα:0<p.α:=by
    rcases Params.sign_of_upper_mark hp.hp w.pos hz with h|⟨h,_⟩|⟨h,_⟩
    · exact h.2
    · exact (w.sink.ne h).elim
    exact (w.sink.not_ge h.le).elim
  rw [δ,delta_eq s.ray s.zero,sub_nonpos] at hm

  have hn : p.q≠ -1 := by linarith [hp.left]
  have hc : 1+2*p.q≠0 := by linarith [hp.left]
  obtain ⟨_,_,hb,hl,ht,_⟩ := ChamberNegative.sink_single hp.pos hp.right hn hc hα hp.theta.le
    s.zero s.pos s.ray.pos s.hit hm
  obtain ⟨hi,hu⟩ := ChamberNegative.sink_quantitative hp.pos hp.right hn hc hα hp.theta.le
    s.zero s.pos s.ray.pos s.hit hm
  exact ⟨hp,hα,hb,hl,ht,hi,hu⟩
theorem lower (hx:0<x): ∃ t<x,Curl p m t I J:=by
  obtain ⟨u,hu,h,_⟩:=w.first
  have hl:0<L:=(w.ret _ ⟨le_rfl,(w.li.trans w.ij).le⟩).pos
  obtain ⟨a,b,ha,hb,hc,hd,_,hs⟩:=sink_window h w.sink (lt_min hl hx) ((min_le_left ..).trans hu.1.le)
  refine ⟨a,hb.trans_le (min_le_right ..),w.zero,w.pos,w.sink,(hb.trans_le (min_le_left ..)).trans w.li,w.ij,?_,hd,w.up,w.down⟩
  intro t ht
  rcases le_total L t with hh|hh
  · exact w.ret _ ⟨hh,ht.2⟩
  exact hs _ ⟨ha.trans_le ht.1,hh.trans (hu.1.trans hc).le⟩
theorem rising (hp:SinkMode p) (h:Cross p m x) (hx:x<I):0<deriv (δ p m) x:=by
  obtain ⟨t,ht,hw⟩:=w.lower h.ray.pos
  exact hw.rise_strict hp h ⟨ht,hx⟩
theorem inner_simple (hp:SinkMode p) (h:Cross p m x) (hx:x<J):deriv (δ p m) x≠0:=by
  rcases lt_trichotomy x I with hh|rfl|hh
  · exact (w.rising hp h hh).ne'
  · exact (w.up.ne' (sub_eq_zero.mpr h.fix)).elim
  exact (w.fall_strict hp h ⟨hh,hx⟩).ne
end Curl
end Chambers.Ascend.Basin