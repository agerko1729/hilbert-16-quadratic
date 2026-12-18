import AscendLeastFrame261
import AscendSinkStack261
import AscendLargerBound261
import AscendSecondary261

/-! Reduction of all marked source triples with three directions
at infinity to four normalized families. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane model)
open FourCycles Saddle Restoration Confinement One.Stable
variable {p : Params} {m : Plane} {x : U}

theorem Stack.down_cross (t : Stack p m) :
    ∃ x, Cross p m x ∧ deriv (rayReturn p.field m) x≤1 := by
  have hu := disk_return t.high.periodic t.high.surrounds t.low.zero (horiz p)
    t.high.ray.pos t.high.launch_mem
  have hr (x : ℝ) (hx : x∈Icc t.l t.c) := hu x ⟨t.low.ray.pos.trans_le hx.1,hx.2.trans t.cr.le⟩
  have hf : ∀ x∈Icc t.l t.c, AnalyticAt ℝ (Confinement.delta p.field m) x := fun x hx =>
    ((hr x hx).regular t.low.zero).1.sub analyticAt_id
  have hl : Confinement.delta p.field m t.l=0 := sub_eq_zero.mpr t.low.fix
  have hc : Confinement.delta p.field m t.c=0 := sub_eq_zero.mpr t.mid.fix
  obtain ⟨x,hx,hzx,hdx⟩ := find_cross false t.lc hf ⟨hl.ge,hc.le⟩
  have hs : Cross p m x := by
    rcases t.all ⟨hr x hx,hzx⟩ with he|he|he
    · exact he ▸ t.low
    · exact he ▸ t.mid
    exact he ▸ t.high
  change deriv (Confinement.delta p.field m) x≤0 at hdx
  rw [delta_eq hs.ray hs.zero] at hdx
  exact ⟨x,hs,sub_nonpos.mp hdx⟩

structure LeastBounds (p : Params) : Prop extends LeastSide p where
  shift : 0<p.α
  back : 0<p.β
  low : p.pStar<p.p
  cut : (p.β+p.α)*p.f p.p<p.θ
  index : (1+p.A)*p.θ < p.β*(4*(1+p.k-p.p)^3/27)
  top : (p.k-p.p)*p.α < p.A*(p.θ-p.β*p.f p.p)

theorem Stack.least_bounds (t : Stack p m) (h : LeastSide p) : LeastBounds p := by
  obtain ⟨r,s,hm⟩ := t.down_cross
  have hα := (t.least_sink h).2
  have hn : p.q≠ -1 := by linarith [h.left]
  have hc : 1+2*p.q≠0 := by linarith [h.left]
  obtain ⟨_,_,hb,hl,ht,_⟩ := ChamberNegative.sink_single h.pos h.right hn hc hα h.theta.le
    s.zero s.pos s.ray.pos s.hit hm
  obtain ⟨hi,hu⟩ := ChamberNegative.sink_quantitative h.pos h.right hn hc hα h.theta.le
    s.zero s.pos s.ray.pos s.hit hm
  exact ⟨h,hα,hb,hl,ht,hi,hu⟩

structure Secondary (p : Params) : Prop where
  sign : p.C<0
  range : p.admissible
  shift : 0<p.α
  index : (1+p.A)*125*p.k*p.θ/32<p.β
  top : p.α<p.A*(p.β-p.θ)

def SinkSide (p : Params) := LeastBounds p ∨ (p.indefinite ∧ p.admissible) ∨ Secondary p
theorem SinkSide.mode (h : SinkSide p) : SinkMode p := by
  rcases h with h|h|h
  · exact .inr ⟨h.pos,h.left,h.right,h.theta.le,h.shift⟩
  · exact .inl h.2
  exact .inl h.range

theorem three_frame (hz : (x.val,m)∈Lane) (ha : angularTag x.val=3) :
    ∃ (p : Params) (a : Plane), Nonempty (Stack p a) ∧
      ((LargerSide p ∧ 0≤p.β ∧ JoinedIn U x.val (reflect (model p))) ∨
        (SinkSide p ∧ p.field.trace a<0 ∧ JoinedIn U x.val (-(model p)))) := by
  rcases leadingTag_cases x.val with ht|ht|ht
  · obtain ⟨p,a,h,⟨s⟩,hj⟩ := least_frame hz ht
    exact ⟨p,a,⟨s⟩,.inr ⟨.inl (s.least_bounds h),(s.least_sink h).1,hj⟩⟩
  · obtain ⟨p,a,h,had,⟨s⟩,hj⟩ := medium_frame hz ht
    exact ⟨p,a,⟨s⟩,.inr ⟨.inr (.inl ⟨h,had⟩),(s.indefinite_sink h).1,hj⟩⟩
  obtain ⟨p,a,h,⟨s⟩,hj⟩ := larger_frame hz ht ha
  rcases le_or_gt 0 p.β with hb|hb
  · exact ⟨p,a,⟨s⟩,.inl ⟨h,hb,hj⟩⟩
  obtain ⟨z,b,hC,hr,hl,hi,hu,hm,hs,hj⟩ := s.switching h hb hj
  exact ⟨z,b,hs,.inr ⟨.inr (.inr ⟨hC,hr,hl,hi,hu⟩),hm,hj⟩⟩

end Chambers.Ascend
