import ReedPrice261
import ReedHigh261

/-! The power restriction supplies the last
    compact supremum, excluding unbounded
    pressure stops of a blocked label. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
theorem pacing {b:Plane} {B:ℝ} (hq:0<b.1) (hk:b.1<1/3) (hh:0<theta b) (hB:0<B):
    0<ChamberCoercive.time b.1 (theta b) B:=by
  have hi:0<1-b.1:=by linarith only [hk]
  unfold ChamberCoercive.time ChamberCoercive.C ChamberCoercive.c ChamberCoercive.m ChamberCoercive.U ChamberCoercive.k
  positivity

theorem Roof.impossible (h:Roof f u):False:=by
  obtain ⟨hq,hk,hC,hh⟩:=h.mode
  obtain ⟨N,hN⟩:=ChamberCoercive.eventually_large hq hk (B:=1) one_pos (theta u.1)
  obtain ⟨w,hw,hA⟩:=h.high (max N (cutoff u.1))
  let A:=w.2.1
  have large(t:ℝ)(ht:A≤t):ChamberCoercive.Large u.1.1 t:=(hN t (((le_max_left ..).trans hA.le).trans ht)).1
  let B:=max 1 (Power.weight w)
  have hb:0<B:=zero_lt_one.trans_le (le_max_left ..)
  have hb':Power.weight w≤B:=le_max_right ..
  obtain ⟨M,hM⟩:=ChamberCoercive.eventually_large hq hk hb (theta u.1)
  let T:=max A M+1
  let τ:=ChamberCoercive.time u.1.1 (theta u.1) B
  let L:=Power.limit u.1 B T τ
  have ht:0<τ:=pacing hq hk hh hb
  have hb₀:w∈board f u A L:=by
    refine ⟨hw,le_rfl,?_⟩
    have ho:Power.Open w.1 w.2.1:=by rw [←hw.1];exact Power.large (large A le_rfl)
    unfold L;rw [hw.1]
    apply max_le
    · apply (Power.compare hw.2.well.mode ho).mp
      rwa [Power.raw]
    have he:A<T:=(le_max_left ..).trans_lt (lt_add_one _)
    exact ((Power.strict hw.2.well.mode ho).mp (Power.before ho he hb ht hb')).le
  have he:Deck f u A L:=by
    refine ⟨h,h.height hw,⟨w,hb₀⟩,?_,fun t h'=>(Power.large (large t h')).smooth B T τ⟩
    refine ⟨(ChamberCoercive.C u.1.1*(T^τ*B)/theta u.1)^(τ⁻¹),?_⟩
    rintro v ⟨⟨hr,hv⟩,ha,hg⟩
    obtain ⟨a,k⟩:=hv.toLast.toShore.peak
    obtain ⟨x,hx⟩:=hv.inner h.toBlocked k
    have hl:ChamberCoercive.Large v.1.1 v.2.1:=by rw [←hr];exact large _ ha
    unfold L at hg
    rw [hr] at hg ⊢
    exact Power.bounded k hv.active hx.1 hl ht ((le_max_right ..).trans hg)
  obtain ⟨v,a,x,hi,ha,hl,k,hs,hx,hn⟩:=he.obstructed
  have he: u.1=v.1:=(h.skeleton hi.ridge).1
  have hL:ChamberCoercive.Large v.1.1 v.2.1:=by rw [←he];exact large _ ha
  have hd:Dry v:=by
    by_contra hc
    have h':=(sealed k hs (h.skeleton hi.ridge).2 hx.1 hc).1
    rw [←he] at h'
    exact h'.not_ge (((le_max_right ..).trans hA.le).trans ha)
  apply hn
  unfold L at hl ⊢;rw [he] at hl ⊢
  refine Power.restricts k.well.mode hd hL hb ht (by rw [←he]) ?_ hl
  intro hz
  rw [←he]
  exact (hM _ (((le_max_right A M).trans (le_add_of_nonneg_right zero_le_one)).trans hz)).2

end Chambers.Sct.Jump.Reed
