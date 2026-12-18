import CoveTerminal261
import StrandEdgeAlong261
/-! A local two-crossing test without the
    exceptional-parameter restriction. No
    neutral orbit can escape to a loop. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
theorem row (k:Peak v a) (h:Quint v):Focus.Test (decode v) 4 ((decode v).pStar-(decode v).p):=
  (focus k h.1).2.quintic (sub_eq_zero.mp h.2.1) h.2.2.ne'
theorem inward (k:Peak v a) (h:Quint v):∀ᶠ t in 𝓝[>] (0:ℝ),D a (t,v)<0:=by
  obtain ⟨he,hw⟩:=focus k h.1
  obtain ⟨g,b,hb,hc,hg,_,ht⟩:=((row k h).order_sign hw).2
  have hh:g 0<0:=hg.trans_lt (mul_neg_of_pos_of_neg hb (sub_neg.mpr h.2.2))
  filter_upwards [eventually_mem_nhdsWithin,ht,(hc.eventually_lt_const hh).filter_mono nhdsWithin_le_nhds]
    with t ht hv hh
  change rayReturn (decode v).field (a v) t-t<0
  rw [he,hv];exact mul_neg_of_pos_of_neg (pow_pos ht _) hh

theorem small (k:Peak v a) (h:Quint v) {r:ℝ} (hr:0<r):
    ∀ᶠ w in 𝓝 v,∀ x,Down a w x → x<r:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra he
  have hu:∀ᶠ w in (l:Filter Site),∃ x,Down a w x ∧ r≤x:=by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with w hw
    push Not at hw
    exact hw
  obtain ⟨x,hx⟩:=hu.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨z,hz,hq⟩:=k.down_limit hi (hx.mono fun _ hw=>hw.1)
  rcases hq with ⟨rfl,_⟩|hq
  · exact hr.not_ge (ge_of_tendsto hz (hx.mono fun _ hw=>hw.2))
  have h₁:=hz.prodMk_nhds hi
  have h₂:∀ᶠ w in (l:Filter Site),dr a (x w,w)≤0:=by
    filter_upwards [hx,h₁.eventually (k.at_hit hq).eventually_analyticAt] with w hw hh
    exact (dr_eq hh.differentiableAt).trans_le hw.1.2
  have hh:=le_of_tendsto ((k.at_slope hq).continuousAt.tendsto.comp h₁) h₂
  have hd:Down a v z:=⟨hq,(dr_eq (k.at_hit hq).differentiableAt).symm.trans_le hh⟩
  exact (rises k h.1 hd h.2.1.ge).ne' h.2.1

theorem two_small (k:Peak v a) (h:Quint v):∃ r>0,∀ᶠ w in 𝓝 v,
    Frame w a → ∀ x y,Hit a w x → Hit a w y → x<r → y<r → x≠y → F w∈U:=by
  obtain ⟨e,hw⟩:=focus k h.1
  obtain ⟨P,_⟩:=row k h
  rw [←e] at P
  obtain ⟨r,hr,hh⟩:=FourCycles.Confinement.Hopf.local_pair_simple P (e.symm ▸ hw.zt) k.eval
  have hc:=((Jump.smooth k.q).prod k.smooth).continuousAt
  refine ⟨r,hr,?_⟩
  filter_upwards [hc.eventually hh,small k h hr] with w hh ht hf x y hx hy hxr hyr hxy
  apply hf.regular
  intro z hz
  have hs:deriv (scalar a w) z=0:=(dr_eq (hf.at_hit hz.1).differentiableAt).symm.trans hz.2
  have hzr:=ht z ⟨hz.1,hs.le⟩
  have hu (s:ℝ) (hi:Hit a w s) (hr:s<r):z=s:=by
    by_contra hn
    exact hh hf.zero z s ⟨hz.1.ray.pos,hzr⟩ ⟨hi.ray.pos,hr⟩ hn
      (sub_eq_zero.mpr hz.1.fix) (sub_eq_zero.mpr hi.fix) hs
  exact hxy ((hu x hx hxr).symm.trans (hu y hy hyr))

theorem Band.forces {l r:ℝ} (h:Band a v l r) (k:Frame v a):∃x y,Hit a v x ∧ Hit a v y ∧ x<y ∧ y<r:=by
  obtain ⟨hl,hr,hh,h₁,h₂⟩:=h
  have hc:ContinuousOn (scalar a v) (Ioc 0 r):=fun t ht=>
    (((hh t ht).regular k.zero).1.sub analyticAt_id).continuousAt.continuousWithinAt
  have hu (t:ℝ) (ht:t∈Ioc 0 r) (he:scalar a v t=0):Hit a v t:=⟨k.zero,k.height,hh _ ht,sub_eq_zero.mp he⟩
  have he:Icc l r⊆Ioc 0 r:=fun _ ht=>⟨hl.trans_le ht.1,ht.2⟩
  obtain ⟨y,hy,hy'⟩:=intermediate_value_Ioo' hr.le (hc.mono he) ⟨h₂,h₁⟩
  have hit:=hu y (he (Ioo_subset_Icc_self hy)) hy'
  obtain ⟨s,hs,ht⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 l from Ioo_mem_nhdsGT hl).and
    ((sink_sign ⟨k.good hit,k.tr_neg⟩).filter_mono nhdsWithin_le_nhds)).exists
  have ha:Icc s l⊆Ioc 0 r:=fun _ ht=>⟨hs.1.trans_le ht.1,ht.2.trans hr.le⟩
  obtain ⟨x,hx,hx'⟩:=intermediate_value_Ioo hs.2.le (hc.mono ha)
    ⟨ht (hh _ (ha (left_mem_Icc.mpr hs.2.le))),h₁⟩
  exact ⟨x,y,hu x (ha (Ioo_subset_Icc_self hx)) hx',hit,hx.2.trans hy.1,hy.2⟩

theorem safe (k:Peak v a) (h:Quint v):∃ r>0,∀ᶠ w in 𝓝 v,Frame w a → ∀ s∈Ioo 0 r,0<D a (s,w) → F w∈U:=by
  obtain ⟨R,hR,hu⟩:=two_small k h
  obtain ⟨S,hS,hv⟩:=tiny k h.1
  obtain ⟨r,hr,hh⟩:=((show ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioo 0 (min R S) from Ioo_mem_nhdsGT (lt_min hR hS)).and (inward k h)).exists
  have h₁:=hr.2.trans_le (min_le_left R S)
  have h₂:=hr.2.trans_le (min_le_right R S)
  have ht:=ca k (hv.self_of_nhds _ ⟨hr.1,h₂.le⟩)
  refine ⟨r,hr.1,?_⟩
  filter_upwards [hu,hv,ht.eventually_lt_const hh] with w hu hv hh hf s hs ht
  have hb:Band a w s r:=⟨hs.1,hs.2,fun t ht=>hv t ⟨ht.1,ht.2.trans h₂.le⟩,ht,hh⟩
  obtain ⟨x,y,hx,hy,hxy,hyr⟩:=hb.forces hf
  exact hu hf _ _ hx hy ((hxy.trans hyr).trans h₁) (hyr.trans h₁) hxy.ne

end Chambers.Sct.Jump.Shoal
