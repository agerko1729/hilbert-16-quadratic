import WakeRudder261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (Follows LimitRay)
theorem small (k:Peak v w) (hw:(decode v).α=0) (hp:Push v w) (hx:0<x):
    ∀ᶠ z in 𝓝 v,∀ y,Solo w z y → y<x:=by
  obtain ⟨r,hr,hh⟩:=Shoal.tiny k hw
  obtain ⟨s,hs,hg⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (min r x) from Ioo_mem_nhdsGT (lt_min hr hx)).and hp).exists
  have hi:= (Shoal.ca k (hh.self_of_nhds _ ⟨hs.1,(hs.2.trans_le (min_le_left ..)).le⟩)).eventually_const_lt hg
  exact hi.mono (fun _ h _ hy=>(Keel.Solo.before hy hs.1 h).trans (hs.2.trans_le (min_le_right ..)))
def One (f:Coeff):=(field f).cycles.encard=1
theorem follows (k:Peak v w) (hw:(decode v).α=0) (hp:Push v w) (ho:One f) (he:See f v):Follows w v 0:=by
  by_contra! hn
  obtain ⟨r,hr,hh⟩:=Metric.eventually_nhds_iff.mp (not_frequently.mp hn)
  obtain ⟨u,⟨hu,hj⟩,hs,hp,hd⟩:=(he.and_eventually ((small k hw hp hr).and (k.place.and (Metric.ball_mem_nhds _ hr)))).exists
  obtain ⟨s,hs'⟩:=(hp hu hj.target_mem).linked hj ho
  have ht:dist (s,u) ((0:ℝ),v)<r:=by
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs'.hit.ray.pos]
    exact max_lt (hs _ hs') hd
  exact hh ht hs'
theorem avoids (k:Peak v w) (hw:(decode v).α=0) (hp:Push v w) (ho:One f) (he:See f v)
    (hh:3*(decode v).θ<(decode v).β):¬circuit (F v):=by
  intro hi
  have hg:=k.well
  have hu:ChamberLoopMass.General (decode v):=⟨hg.bound.1.1,hg.bound.1.2.1,hg.bound.2.1,hg.mode.2.1,hg.bound.2.2.1,hh,k.excess⟩
  obtain ⟨m,hm,hh⟩:=hg.curl hi
  obtain ⟨z⟩:=hm.curve hg hh
  obtain ⟨c,_,hc,_,hk,_⟩:=ChamberSingleLoop.general hu z
  obtain ⟨p⟩:=make hm hg hc hk.2.1
  have hs:0<fderiv ℝ p.gap v B.2:=by
    change 0<fderiv ℝ p.gap v (vector ChamberTimeIntegral.jDir)
    rw [p.measure];exact hk.2.2.1
  exact Keel.excludes k p hs (.inl ⟨rfl,hw⟩) (follows k hw hp ho he)
theorem under (k:Peak v w) (hw:(decode v).α=0) (hg:Fade.score (decode v)=0)
    (ha:v.2.1≤Fade.start v.1.1):Push v w:=by
  have hf:=(focus k hw).2
  have he:=sub_eq_zero.mp hg
  have hr: (decode v).p≤(decode v).pStar:=le_of_not_gt (mt (Fade.star hf.pos k.q).mp ha.not_gt)
  rcases hr.eq_or_lt with hh|hh
  · have hk:=(decode v).k_gt k.well.bound.1.2.1
    exact pushes k hw (hf.septic he hh hk.ne') (by linarith only [hk])
  exact pushes k hw (hf.quintic he hh.ne) (sub_pos.mpr hh)
theorem still (h:Water v) (he:See f v) (ho:One f) (ha:v.2.1≤Fade.start v.1.1)
    (hg:Fade.score (decode v)=0):¬circuit (F v):=by
  obtain ⟨w,k⟩:=h.peak
  apply avoids k h.weak (under k h.weak hg ha) ho he
  apply lt_trans _ (Gauge.margin h.high.mode h.back hg.le)
  exact mul_lt_mul_of_pos_right (by nlinarith only [h.high.bound.2.1]) h.high.bound.1.2.2.2
theorem bright (k:Peak v w) (hw:(decode v).α=0) (hs:0<Fade.score (decode v))
    (ho:One f) (h:Hit w v x):∀ᶠ z:Node in 𝓝 (x,v),Visit f z.2 → 0<D w z:=by
  obtain ⟨r,hr,_,hj⟩:=(show LimitRay w v x from .inr h).above k
  obtain ⟨y,hy,hx⟩:=exists_between h.ray.pos
  filter_upwards [continuousAt_fst.eventually_const_lt hx,continuousAt_fst.eventually_lt_const hr,
    continuousAt_snd.eventually k.place,continuousAt_snd.eventually (small k hw (Shoal.positive k hw hs) hy),
    continuousAt_snd.eventually (Keel.controlled k hw hj)] with z hz hr hp hu hv hh
  obtain ⟨s,hs⟩:=(hp hh.1 hh.2.target_mem).linked hh.2 ho
  exact hs.right ((hu _ hs).trans hz) (fun _ hi=>hv _ ⟨hs.hit.ray.pos.trans_le hi.1,hi.2.trans hr.le⟩)
end Chambers.Sct.Jump.Shoal.Wake
