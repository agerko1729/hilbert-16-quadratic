import SkiesCypressBand261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

variable {z:Signal} {a b L H:ℝ}

namespace Critical
variable (h:Critical m p D z)
include h
theorem strike (L H:ℝ):
    ∃t∈Ioo 0 (m.time z.1),pace m p z t<0∧0<surplus m p z t L∧0<surplus m p z t H:=by
  obtain ⟨s,hs,hY,hp⟩:=crossing (regular_fit h.reg) h.q rfl h.low h.zero h.neutral
  have hk:=Ioo_subset_Icc_self hs
  have hg(a:ℝ):0<surplus m p z s a:=by
    have he:=h.area.pos
    have hv:0<normW m (par p z) z.1 s:=by rw [par,value (regular_fit h.reg) hk];exact Real.exp_pos _
    have hd:=h.active
    unfold surplus worth;dsimp only;rw [show (m.run z.1 s).2=(par p z).A from hY,sub_self,zero_mul,sub_zero]
    positivity
  have ht(a:ℝ):ContinuousAt (fun t=>surplus m p z t a) s:=
    (h.enough hk a).comp (f:=fun t:ℝ=>(z,t)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨t,hu,hv,hh,he⟩:=(hp.and_eventually ((show ∀ᶠt in 𝓝 s,t∈Ioo 0 (m.time z.1) from Ioo_mem_nhds hs.1 hs.2).and
    (((ht L).eventually_const_lt (hg L)).and ((ht H).eventually_const_lt (hg H))))).exists
  exact ⟨t,hv,hu,hh,he⟩
theorem margin (L H:ℝ):∃a b r:ℝ,0<a∧a<b∧0<r∧∀ᶠw in 𝓝 z,b<m.time w.1∧
      ∀t∈Icc a b,pace m p w t<0∧∀v∈Icc L H,r≤surplus m p w t v:=by
  obtain ⟨a,ha,hp,hL,hH⟩:=h.strike L H
  obtain ⟨r,hr,hg⟩:=exists_between (lt_min hL hH)
  have hk:=Ioo_subset_Icc_self ha
  have he:∀ᶠx in 𝓝 (z,a),pace m p x.1 x.2<0∧r<surplus m p x.1 x.2 L∧r<surplus m p x.1 x.2 H:=
    ((h.F hk).snd.eventually_lt_const hp).and (((h.enough hk L).eventually_const_lt (lt_min_iff.mp hg).1).and
      ((h.enough hk H).eventually_const_lt (lt_min_iff.mp hg).2))
  obtain ⟨V,hV,U,hU,hu⟩:=mem_nhds_prod_iff.mp he
  obtain ⟨l,t,hl,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨b,hb,hh⟩:=exists_between (lt_min ha.2 hl.2)
  refine ⟨a,b,r,ha.1,hb,hr,?_⟩
  filter_upwards [hV,h.mtime.eventually_const_lt (lt_min_iff.mp hh).1] with w hw he
  refine ⟨he,fun s hs=>?_⟩
  obtain ⟨hp,hL,hH⟩:=hu (show (w,s)∈V×ˢU from ⟨hw,ht ⟨hl.1.trans_le hs.1,hs.2.trans_lt (lt_min_iff.mp hh).2⟩⟩)
  exact ⟨hp,fun v hv=>(lt_min hL hH).le.trans (bound (linear m p w s) hv).1⟩
theorem free:∀ᶠw in 𝓝 z,¬Nonempty (Shape m p D w):=by
  obtain ⟨L,H,hH⟩:=h.band
  obtain ⟨a,b,r,ha,hb,hr,hh⟩:=h.margin L H
  filter_upwards [hH,hh,stop_bound h L H (mul_pos hr (sub_pos.mpr hb))] with w hw hv hl hg
  obtain ⟨g⟩:=hg
  have he:Icc a b⊆Icc 0 (m.time w.1):=Icc_subset_Icc ha.le hv.1.le
  let f:=fun t=>g.X t-r*t
  have hD(t)(ht:t∈Icc a b):HasDerivAt f (deriv g.X t-r) t:=by
    simpa using (g.smooth _ (he ht)).hasDerivAt.fun_sub ((hasDerivAt_id' t).const_mul r)
  have hm:MonotoneOn f (Icc a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht=>(hD t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hs:=interior_subset ht
    rw [(hD t hs).deriv]
    obtain ⟨hp,hg⟩:=hv.2 t hs
    exact sub_nonneg.mpr ((hg _ (hw g _ (he hs))).trans (g.rate _ (he hs) hp))
  have ht:0≤m.time w.1:=(ha.trans (hb.trans hv.1)).le
  have he' :=hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  have hL:=g.mono (left_mem_Icc.mpr ht) (he (left_mem_Icc.mpr hb.le)) ha.le
  have hR:=g.mono (he (right_mem_Icc.mpr hb.le)) (right_mem_Icc.mpr ht) hv.1.le
  have hu:=hl _ (hw g 0 (left_mem_Icc.mpr ht))
  change endpt m (par p w) D w.1 w.2.1 w.2.2 (g.X 0)-g.X 0<_ at hu
  rw [←g.stop] at hu
  unfold f at he'
  linarith only [he',hL,hR,hu]
end Critical
end Chambers.Skies.Median.Haven.Cypress