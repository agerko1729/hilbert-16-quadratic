import SkiesRowanWall261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}


theorem stays (v:Flight p) (hl:d<g p-dip p) (hh:d< -p.C)
    (hr:∀c∈Ioo 0 d,∀z∈Icc (0:ℝ) 1,H p z c=0→ rateZ p z c<0) (hy:0<y):d≤S v y:=by
  by_contra! hv
  have hk:0<p.k:=sub_pos.mpr v.good.upper
  have he: -p.C≤Bautin.Sky.slope v.b:=by
    have he: p.k*(Bautin.Sky.slope v.b)^2-Bautin.Sky.slope v.b=p.C:=(v.north.shape hk v.good.endneg).2.1
    linarith only [he,mul_nonneg hk.le (sq_nonneg (Bautin.Sky.slope v.b))]
  obtain ⟨a,ha,hb,hc⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),0<a from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds).and ((low v).eventually_const_lt hl))).exists
  obtain ⟨b,hf,hg⟩:=((eventually_gt_atTop y).and ((high v).eventually_const_lt (hh.trans_le he))).exists
  have hY:y∈Icc a b:=⟨hb.le,hf.le⟩
  have hF:ContinuousOn (S v) (Icc a b):=fun u hu=>(rate v (ha.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,hi⟩:=isCompact_Icc.exists_isMinOn ⟨y,hY⟩ hF
  have hd:S v u<d:=(hi hY).trans_lt hv
  have h₁:a<u:=hu.1.lt_of_ne (fun e=>by subst u;exact hc.not_ge hd.le)
  have h₂:u<b:=hu.2.lt_of_ne (fun e=>by subst u;exact hg.not_ge hd.le)
  have hU:=ha.trans h₁
  obtain ⟨hz,hj⟩:=floor v hU (hi.isLocalMin (Icc_mem_nhds h₁ h₂))
  exact (hr _ ⟨pos v hU,hd⟩ _ (Ioo_subset_Icc_self (s_mem hU)) hz).not_ge hj
theorem bound (h:Area p) (hq:0<p.q) (he:p.C<0):∃b>0,∀ᶠz in 𝓝 (code p),∀v:Flight (form z),∀y,0<y→b≤S v y:=by
  obtain ⟨U,hU,W,hW,hB⟩:=mem_nhds_prod_iff.mp (wall h hq he)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp hW
  have hl:0<g p-dip p:=by
    have ha:=h.pos
    have hg:0<g p:=by unfold g;positivity
    exact sub_pos.mpr (div_lt_self hg (by linarith))
  obtain ⟨b,hb,hb'⟩:=exists_between (lt_min hr (lt_min hl (neg_pos.mpr he)))
  obtain ⟨h₁,h₂,h₃⟩:=by simpa only [lt_min_iff] using hb'
  have hc:ContinuousAt (fun z:Patch=>g (form z)-dip (form z)) (code p):=by
    have hp:0<(code p).1.1:=hq
    simp only [dip,g,Basin.form];fun_prop (disch:=positivity)
  have hv:ContinuousAt (fun z:Patch=> -(form z).C) (code p):=by simp only [Basin.form];fun_prop
  refine ⟨b,hb,?_⟩
  filter_upwards [hU,hc.eventually_const_lt h₂,hv.eventually_const_lt h₃] with z hz hL hH v y hy
  refine stays v hL hH ?_ hy
  intro c hh
  have hW:c∈W:=hR (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hh.1] using hh.2.trans h₁)
  exact hB (show (z,c)∈U ×ˢ W from ⟨hz,hW⟩)
end Chambers.Skies.Median.Haven.Rowan