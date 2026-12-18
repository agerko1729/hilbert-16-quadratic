import ReedEmber261

/-! Opposite to the two-orbit chamber, the
    one-orbit chamber approaches the loop
    with strictly positive splitting. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
theorem compact_down (k:Peak v a) (hx:0<x):IsCompact {y | x≤y ∧ Down a v y}:=by
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro l hl
  obtain ⟨y,hy,h⟩:=stable_down (r:=id) (l:=l) k hx tendsto_const_nhds hl
  exact ⟨y,h,tendsto_id'.mp hy⟩

theorem excludes (k:Peak v a) (p:Panel v c) (hp:0<fderiv ℝ p.gap v B.2)
    (h:LimitRay a v x):¬Follows a v x:=by
  intro hh
  have hi (y:ℝ) (hy:x≤y) (hv:LimitRay a v y):∃ z,y<z ∧ Down a v z:=by
    obtain ⟨t,ht,he,hr⟩:=hv.above k
    have hl:=hh.pos h k (hy.trans_lt ht) hr he
    obtain ⟨z,hz,h₁⟩:=forces k p hp (hv.sign.trans_lt ht) hr hl
    exact ⟨z,ht.trans_le hz,h₁⟩
  obtain ⟨z,hz,h₁⟩:=hi x le_rfl h
  obtain ⟨r,hr,hr'⟩:=(compact_down k h₁.1.ray.pos).exists_isGreatest ⟨z,le_rfl,h₁⟩
  obtain ⟨t,ht,he⟩:=hi r (hz.le.trans hr.1) (.inr hr.2.1)
  exact ht.not_ge (hr' ⟨hr.1.trans ht.le,he⟩)

theorem toward (k:Peak v a) (p:Panel v c) (hp:0<fderiv ℝ p.gap v B.2):
    ∀ᶠ w in 𝓝 v,Well (decode w) → ∀ x,Solo a w x → 0<p.gap w:=by
  obtain ⟨y,_,hy,he⟩:=p.receives
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hh
  have h:∀ᶠ w in (l:Filter Site),∃ x,Solo a w x ∧ Low w y:=by
    filter_upwards [Ultrafilter.eventually_not.mpr hh,he.filter_mono hl] with w hw hg
    push Not at hw
    obtain ⟨hw,x,hx,hg'⟩:=hw
    exact ⟨x,hx,fun G hG z hz=>le_of_not_gt fun hv=>hg'.not_gt (hg hw G hG ⟨z,hz,hv⟩)⟩
  obtain ⟨r,hr⟩:=h.choice
  have ht:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hs⟩:=strip_limit k p.S.info.solve.self_of_nhds hy ht (hr.mono fun _ h=>h.1.hit) (hr.mono fun _ h=>h.2)
  exact excludes k p hp hs ((hx.prodMk_nhds ht).frequently (hr.mono fun _ h=>h.1).frequently)

theorem panel (k:Peak v a) (ha:2≤(decode v).A) (hi:circuit (F v)):
    ∃ c:Knot v,∃ p:Panel v c,0<fderiv ℝ p.gap v B.2:=by
  have hg:=k.well
  have hw:ChamberLoopMass.General (decode v):=⟨hg.bound.1.1,hg.bound.1.2.1,hg.bound.2.1,hg.mode.2.1,hg.bound.2.2.1,
    (mul_le_mul_of_nonneg_right (by linarith only [ha]) hg.bound.1.2.2.2.le).trans_lt k.excess,k.excess⟩
  obtain ⟨m,hm,hh⟩:=hg.curl hi
  obtain ⟨z⟩:=hm.curve hg hh
  obtain ⟨c,_,hc,_,hk,_⟩:=ChamberSingleLoop.general hw z
  obtain ⟨p⟩:=make hm hg hc hk.2.1
  refine ⟨c,p,?_⟩
  change 0<fderiv ℝ p.gap v (vector ChamberTimeIntegral.jDir)
  rw [p.measure];exact hk.2.2.1
theorem recedes (k:Peak v a) (ha:2≤(decode v).A)
    (h:∃ᶠ t in 𝓝[<] 0,Well (decode (lane v t)) ∧ ∃ x,Solo a (lane v t) x):¬circuit (F v):=by
  intro hi
  obtain ⟨c,p,hp⟩:=panel k ha hi
  have ht:Tendsto (lane v) (𝓝[<] 0) (𝓝 v):=by simpa only [begin] using (analytic v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨hw,x,hx⟩,hh,he,hneg⟩:=(h.and_eventually ((ht.eventually (toward k p hp)).and
    (((sign p hp).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin))).exists
  exact (sign_eq_neg_one_iff.mp (he.trans (sign_neg hneg))).not_gt (hh hw x hx)
end Chambers.Sct.Jump.Reed
