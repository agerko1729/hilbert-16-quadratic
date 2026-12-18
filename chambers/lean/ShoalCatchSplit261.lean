import ShoalLatchSplit261

/-! A fixed open half-plane above the mark
    catches all caps close to the saddle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
variable {m:Plane} {a:Site→Plane}
theorem high_mem {P:Site×Plane→Prop} (hm:North v (a v)) (hw:High (decode v)) (ha:ContinuousAt a v)
    (hp:∀ᶠ z in 𝓝 (v,a v),P z):∃ u,0<u ∧ u<(a v).2 ∧ ∀ᶠ w in 𝓝 v,∀ y:ℝ,u<y → y<(a w).2 →
      P (w,point w y):=by
  have hh:(1+2*v.1.1)*(a v).2≠0:=by
    have hq:0<v.1.1:=hw.mode.2.2.1
    exact (mul_pos (by positivity) (hm.pos hw)).ne'
  have hc:ContinuousAt (fun z:Site×ℝ=>(z.1,point z.1 z.2)) (v,(a v).2):=by
    unfold point Params.xNull decode
    fun_prop (disch:=assumption)
  have he:point v (a v).2=a v:=(hm.form hw).symm
  rw [←he] at hp
  obtain ⟨S,hS,T,hT,hh⟩:=mem_nhds_prod_iff.mp (hc.eventually hp)
  obtain ⟨l,r,hr,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨u,hu,hu'⟩:=exists_between (max_lt (hm.pos hw) hr.1)
  refine ⟨u,(le_max_left ..).trans_lt hu,hu',?_⟩
  filter_upwards [hS,ha.snd.eventually_lt_const hr.2] with w hw hi y h₁ h₂
  exact hh (show (w,y)∈S ×ˢ T from ⟨hw,ht ⟨((le_max_right ..).trans_lt hu).trans h₁,h₂.trans hi⟩⟩)

theorem Board.receives (p:Board v c):∃ u,0<u ∧ u<(p.S.a v).2 ∧
    ∀ᶠ w in 𝓝 v,High (decode w) → ∀ G,(decode w).field.PeriodicOrbit G → (∃x∈G,u<x.2) → 0<p.gap w:=by
  obtain ⟨b⟩:=p.scene
  obtain ⟨s⟩:=b.signal
  obtain ⟨u,hu,hu',h⟩:=high_mem p.S.info.solve.self_of_nhds p.S.info.well p.S.info.smooth.continuousAt s.detects
  refine ⟨u,hu,hu',?_⟩
  filter_upwards [h,p.S.info.solve] with w hh hm hw G hg he
  obtain ⟨y,hy,hy'⟩:=he
  obtain ⟨x,hx⟩:=cap hw.mode hg ⟨y,hy,hu.trans hy'⟩
  have hi:=hh x.2 (hy'.trans_le (hx.bound y hy)) (cap_below hx hw hm)
  rw [←hx.center] at hi
  exact hi G hw hg hx

end Chambers.Sct.Jump.Shoal
