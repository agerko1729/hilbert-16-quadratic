import SkiesCoastHolds261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Arc
open Chambers.Affine Trine Chart Wheel
variable {w:Data} (g:Arc w)
def edge (b:Bool):Plane:=if b then g.b else g.a
def limit (b:Bool):=(g.edge b).1/(g.edge b).2
theorem late:Tendsto (g.clock true) atTop atTop:=by
  apply tendsto_atTop.2
  intro r
  let s:=max g.dip r
  filter_upwards [eventually_gt_atTop (g.y s)] with y hy
  obtain ⟨ht,hj⟩:=g.good true ((g.bottom s).trans_lt hy)
  change g.dip<g.clock true y at ht
  by_contra! hn
  exact hy.not_ge (hj ▸ (g.mono.monotoneOn ht.le (le_max_left g.dip r) (hn.le.trans (le_max_right g.dip r))))
theorem soon:Tendsto (g.clock false) atTop atBot:=by
  apply tendsto_atBot.2
  intro r
  let s:=min g.dip r
  filter_upwards [eventually_gt_atTop (g.y s)] with y hy
  obtain ⟨ht,hj⟩:=g.good false ((g.bottom s).trans_lt hy)
  change g.clock false y<g.dip at ht
  by_contra! hn
  exact hy.not_ge (hj ▸ (g.anti.antitoneOn (min_le_left g.dip r) ht.le ((min_le_right g.dip r).trans hn.le)))
theorem horizon (b:Bool):(g.edge b,0)∈g.N.knots ∧ 0<(g.edge b).2 ∧
    Tendsto (g.z ∘g.clock b) atTop (𝓝 (g.edge b,0)):=by
  cases b
  · exact ⟨g.run.left,g.hA,g.run.start.comp g.soon⟩
  exact ⟨g.run.right,g.hB,g.run.stop.comp g.late⟩
theorem infinity (b:Bool):Tendsto (fun y=>g.wing b y/y) atTop (𝓝 (g.limit b)):=by
  obtain ⟨_,hy,ht⟩:=g.horizon b
  have hh:=((continuous_fst.fst.tendsto _).comp ht).div ((continuous_fst.snd.tendsto _).comp ht) hy.ne'
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop g.floorY] with y hy
  let t:=g.clock b y
  change (g.z t).1.1/(g.z t).1.2=g.x t/y
  have he:g.y t=y:=(g.good b hy).2
  rw [←he]
  unfold x Arc.y affine
  dsimp;field_simp [(g.above t).ne',(g.inner t).ne']
theorem ends (b:Bool):poly w (g.limit b)=0:=by
  obtain ⟨hq,hy,_⟩:=g.horizon b
  have ht:=congrArg (fun p:Space=>p.1.1) (g.N.isSaddle hq).2.1
  rw [compact,Mast.height_rad g.h g.pivot hq] at ht
  simp [hom,g.h.k_id,g.h.shear,area_eq g.h] at ht
  unfold poly limit;field_simp;linarith only [ht]
def mix (a b u:ℝ):=(1-u)*a+u*b
theorem interval {u:ℝ} (hu:u∈Icc (0:ℝ) 1):poly w (mix (g.limit false) (g.limit true) u)≤0:=by
  have he (a b:ℝ):poly w (mix a b u)=mix (poly w a) (poly w b) u-u*(1-u)*(w.k-1)*(a-b)^2:=by
    unfold poly mix;ring
  rw [he,g.ends,g.ends];unfold mix
  have ha:=sub_nonneg.mpr hu.2
  have hb:=sub_nonneg.mpr g.h.k.le
  have hc:=hu.1
  simp only [mul_zero,add_zero,zero_sub,neg_nonpos];positivity
end Chambers.Skies.Median.Coast.Arc