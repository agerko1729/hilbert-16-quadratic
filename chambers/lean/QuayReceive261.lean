import QuayEmber261
import JettyDetect261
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

theorem compact_down (k:Peak v a) (hx:0<x):IsCompact {y | x≤y ∧ Drop a v y}:=by
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro l hl
  obtain ⟨y,hy,h⟩:=stable_down (r:=id) (l:=l) k hx tendsto_const_nhds hl
  exact ⟨y,h,tendsto_id'.mp hy⟩

theorem excludes (k:Peak v a) (p:Panel v c) (hp:0<fderiv ℝ p.gap v B.2)
    (h:LimitRay a v x):¬Follows a v x:=by
  intro hh
  have hi (y:ℝ) (hy:x≤y) (hv:LimitRay a v y):∃ z,y<z ∧ Drop a v z:=by
    obtain ⟨t,ht,he,hr⟩:=hv.above k
    have hl:=hh.pos h k (hy.trans_lt ht) hr he
    obtain ⟨z,hz,h₁⟩:=forces k p hp (hv.sign.trans_lt ht) hr hl
    exact ⟨z,ht.trans_le hz,h₁⟩
  obtain ⟨z,hz,h₁⟩:=hi x le_rfl h
  obtain ⟨r,hr,hr'⟩:=(compact_down k h₁.1.ray.pos).exists_isGreatest ⟨z,le_rfl,h₁⟩
  obtain ⟨t,ht,he⟩:=hi r (hz.le.trans hr.1) (.inr hr.2.1)
  exact ht.not_ge (hr' ⟨hr.1.trans ht.le,he⟩)

theorem toward (k:Peak v a) (hg:0<Trident.G (decode v)) (p:Panel v c) (hp:0<fderiv ℝ p.gap v B.2):
    ∀ᶠ w in 𝓝 v,Sct.Jump.Wire.Flex.Edge (decode w) → ∀ x,Solo a w x → 0<p.gap w:=by
  obtain ⟨y,_,hy,he⟩:=p.receives
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hh
  have h:∀ᶠ w in (l:Filter Site),∃ x,Solo a w x ∧ Low (decode w) y:=by
    filter_upwards [Ultrafilter.eventually_not.mpr hh,he.filter_mono hl] with w hw hg
    push Not at hw
    obtain ⟨hw,x,hx,hg'⟩:=hw
    exact ⟨x,hx,fun G hG z hz=>le_of_not_gt fun hv=>hg'.not_gt (hg hw G hG ⟨z,hz,hv⟩)⟩
  obtain ⟨r,hr⟩:=h.choice
  have ht:=tendsto_id.mono_left hl
  have hs:Crest.Tip (decode v) (p.S.a v):=by
    have hj:=p.S.info.solve.self_of_nhds
    refine ⟨?_,(Ascend.evalu ..).trans hj.eval,(Ascend.determinant ..).trans_lt hj.neg⟩
    rw [←p.S.info.high];exact lt_add_of_pos_right _ c.top
  obtain ⟨x,hx,hs⟩:=strip_limit k.sound hg hs hy ht (k.smooth.continuousAt.tendsto.comp ht) (hr.mono fun _ h=>h.1.hit) (hr.mono fun _ h=>h.2)
  exact excludes k p hp (k.adapt hs) ((hx.prodMk_nhds ht).frequently (hr.mono fun _ h=>h.1).frequently)

theorem panel (k:Peak v a) (hi:circuit (F v)):
    ∃ c:Knot v,∃ p:Panel v c,0<fderiv ℝ p.gap v B.2:=by
  have h:=k.sound
  have hC:=h.toArea.negative_C h.dn
  obtain ⟨s,hs⟩:=Crest.tip h.toArea hC
  obtain ⟨r⟩:=Jetty.bridge h (k.sunny hi) hs hi
  obtain ⟨y,hy,hy',hR⟩:=Jetty.underneath h k.trace
  obtain ⟨c,t,hc,_,hk,hj,_⟩:=ChamberNegativeAction.connection r (by linarith only [h.low]) h.dn
    hC h.alpha (h.theta.trans h.toArea.back) hy hy' hR
  obtain ⟨P⟩:=Jetty.gauge h.toArea hs hc hk
  refine ⟨c,P,?_⟩
  change 0<fderiv ℝ P.gap (code (decode v)) (Sct.Jump.Wire.vector ChamberTimeIntegral.jDir)
  rw [P.measure];exact hj

end Chambers.Quay
