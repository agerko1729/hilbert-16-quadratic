import QuayBent261

/-! The ordered pressure excludes two neutral returns, without
    assuming the sign or nonvanishing of any third derivative. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)

namespace Strong
theorem separated (k:Peak v a) (ha:0<(decode v).α) (hx:Critical a v x) (hy:Critical a v y) (hxy:x<y):False:=by
  obtain ⟨l,r,hl,hlx,hyr,hl',_,ht⟩:=sink_window hy.1 (k.tr_neg ha) hx.1.ray.pos hxy.le
  have w:Band a v l r:=⟨k.eval,k.height,k.tr_neg ha,fun _ hz=>ht _ ⟨hl.trans_le hz.1,hz.2⟩,hl'⟩
  have hv:=w.stays (hlx.trans (hxy.trans hyr)).le k
  have ca (t:ℝ) (h:l<t) (h':t<r):ContinuousAt (fun w=>D a (t,w)) v:=k.ca (w.ret _ ⟨h.le,h'.le⟩)
  obtain ⟨z,⟨hxz,hzy⟩,hz⟩:=later hxy ((isolated k ha hx.1).filter_mono (nhdsGT_le_nhdsNE _))
  have hc:=ca z (hlx.trans hxz) (hzy.trans hyr)
  rcases lt_or_gt_of_ne hz with hz|hz
  · have hN:=hv.and (hc.eventually_lt_const hz)
    rcases signs k hy with hj|hj|hj
    · obtain ⟨t,⟨hzt,hty⟩,ht⟩:=prior hzy hj
      have hT:=(ca t (by linarith) (hty.trans hyr)).eventually_const_lt ht
      obtain ⟨v,⟨hp,hn⟩,⟨hw,hz⟩,ht⟩:=((mixed k ha hx hy hxy).and_eventually (hN.and hT)).exists
      exact hw.alternate hlx hxz hzt hty hyr.le hp hz ht hn
    · obtain ⟨t,⟨hyt,htr⟩,ht⟩:=later hyr hj
      have hT:=(ca t (by linarith) htr).eventually_lt_const ht
      obtain ⟨v,⟨hp,hp'⟩,⟨hw,hz⟩,ht⟩:=((high k hx hy).and_eventually (hN.and hT)).exists
      exact hw.alternate hlx hxz hzy hyt htr.le hp hz hp' ht
    obtain ⟨v,⟨hb,hp,_⟩,hw,hz⟩:=((bent k ha hy hx hj).and_eventually hN).exists
    obtain ⟨s,⟨hzs,hsy⟩,hs⟩:=hb.left hzy
    obtain ⟨t,⟨hyt,htr⟩,ht⟩:=hb.right hyr
    exact hw.alternate hlx hxz hzs (hsy.trans hyt) htr.le (hp hxy) hz hs ht
  have hP:=hv.and (hc.eventually_const_lt hz)
  rcases signs k hx with hj|hj|hj
  · obtain ⟨t,⟨hlt,htx⟩,ht⟩:=prior hlx hj
    have hT:=(ca t hlt (by linarith)).eventually_const_lt ht
    obtain ⟨v,⟨hn,hn'⟩,⟨hw,hz⟩,ht⟩:=((low k hx hy).and_eventually (hP.and hT)).exists
    exact hw.alternate hlt htx hxz hzy hyr.le ht hn hz hn'
  · obtain ⟨t,⟨hxt,htz⟩,ht⟩:=later hxz hj
    have hT:=(ca t (hlx.trans hxt) (by linarith)).eventually_lt_const ht
    obtain ⟨v,⟨hp,hn⟩,⟨hw,hz⟩,ht⟩:=((mixed k ha hx hy hxy).and_eventually (hP.and hT)).exists
    exact hw.alternate hlx hxt htz hzy hyr.le hp ht hz hn
  obtain ⟨v,⟨hb,_,hn⟩,hw,hz⟩:=((bent k ha hx hy hj).and_eventually hP).exists
  obtain ⟨s,⟨hls,hsx⟩,hs⟩:=hb.left hlx
  obtain ⟨t,⟨hxt,htz⟩,ht⟩:=hb.right hxz
  exact hw.alternate hls (hsx.trans hxt) htz hzy hyr.le hs ht hz (hn hxy)

theorem unique (k:Peak v a) (ha:0<(decode v).α) (hx:Critical a v x) (hy:Critical a v y):x=y:=by
  rcases lt_trichotomy x y with h|h|h
  · exact (separated k ha hx hy h).elim
  · exact h
  exact (separated k ha hy hx h).elim
end Strong
end Chambers.Quay
