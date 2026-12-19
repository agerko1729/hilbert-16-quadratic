import SkiesCypressFrame261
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

theorem tall (h:Regular m p D u) (hp:0<p.q) (hu:u.2=base p)
    (hl:(m.run u 0).2<p.A) (hz:D u=0) (hr:col D rad u=0):
    ∃t∈Ioo 0 (m.time u),p.A<(m.run u t).2:=by
  by_contra! hn
  let Y:=fun t=>(m.run u t).2
  let W:=m.weight p u
  let f:=fun t=>Real.log (W t)+(1+2*p.q)*Real.log (Y t)
  have hh(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt f ((p.A-Y t)*(1+Y t)/Y t) t:=by
    have hW:=h.weightD ht
    have hY:HasDerivAt Y ((fit p u.2).field.eval (m.run u t)).2 t:=(h.solution ht).snd
    rw [hu,original] at hW hY
    have hv:0<m.weight p u t:=Real.exp_pos _
    have hy:=h.upper t ht
    apply ((hW.log hv.ne').fun_add ((hY.log hy.ne').const_mul _)).congr_deriv
    dsimp only [Y]
    field_simp
    linarith only [Yew.trace_id hp (m.run u t)]
  have hm:MonotoneOn f (Icc 0 (m.time u)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t ht=>(hh t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hh t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hh t (interior_subset ht)).deriv]
    have hy:=h.upper _ (interior_subset ht)
    rw [interior_Icc] at ht
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hn t ht)) (add_pos zero_lt_one hy).le) hy.le
  have he:f (m.time u)=f 0:=by simp only [f,W,Y,weighted_unit h hz hr,Regular.weight_zero,h.closed hz]
  have ha:=left_mem_Icc.mpr h.period_pos.le
  have hy:=h.upper 0 ha
  have hg:0<deriv f 0:=by rw [(hh 0 ha).deriv];exact div_pos (mul_pos (sub_pos.mpr hl) (add_pos zero_lt_one hy)) hy
  have hv:=eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t=>f t-f 0) (by rw [deriv_sub_const];exact hg) (sub_self _)
  obtain ⟨t,ht,hu⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (m.time u) from Ioo_mem_nhdsGT h.period_pos).and (hv.filter_mono nhdsWithin_le_nhds)).exists
  have hd:=sub_pos.mp (sign_eq_one_iff.mp (hu.trans (sign_pos (sub_pos.mpr ht.1))))
  exact hd.not_ge ((hm (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr h.period_pos.le) ht.2.le).trans_eq he)
theorem crossing (h:Regular m p D u) (hp:0<p.q) (hu:u.2=base p)
    (hl:(m.run u 0).2<p.A) (hz:D u=0) (hr:col D rad u=0):
    ∃a∈Ioo 0 (m.time u),(m.run u a).2=p.A ∧ ∃ᶠt in 𝓝 a,(p.field.eval (m.run u t)).2<0:=by
  obtain ⟨b,hb,hB⟩:=tall h hp hu hl hz hr
  let Y:=fun t=>(m.run u t).2
  let S:=Icc b (m.time u)∩Y ⁻¹' Ici p.A
  have hb':b∈S:=⟨⟨le_rfl,hb.2.le⟩,hB.le⟩
  have hc:ContinuousOn Y (Icc b (m.time u)):=fun t ht=>
    (h.solution ⟨hb.1.le.trans ht.1,ht.2⟩).continuousAt.snd.continuousWithinAt
  have hk:IsCompact S:=isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨a,⟨ha,hA⟩,hm⟩:=hk.exists_isMaxOn ⟨_,hb'⟩ continuous_id.continuousOn
  have hh:a∈Ioo 0 (m.time u):=⟨hb.1.trans_le ha.1,ha.2.lt_of_ne (fun e=>hl.not_ge (by
    change p.A≤(m.run u a).2 at hA;rw [e,h.closed hz] at hA;exact hA))⟩
  have he(t)(ht:t∈Ioc a (m.time u)):Y t<p.A:=lt_of_not_ge fun hn=>ht.1.not_ge (hm (show t∈S from ⟨⟨ha.1.trans ht.1.le,ht.2⟩,hn⟩))
  have hY:ContinuousAt Y a:=(h.solution (Ioo_subset_Icc_self hh)).continuousAt.snd
  have hi:Y a=p.A:=le_antisymm (le_of_tendsto (hY.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi a)))
    ((show ∀ᶠt in 𝓝[>] a,t∈Ioc a (m.time u) from Ioc_mem_nhdsGT hh.2).mono fun t ht=>(he t ht).le)) hA
  refine ⟨a,hh,hi,?_⟩
  intro hn
  obtain ⟨c,hc',hneg⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hn.filter_mono (nhdsWithin_le_nhds (s:=Ioi a)))
  obtain ⟨r,hr,ht⟩:=exists_between (lt_min hc' hh.2)
  have ht:=lt_min_iff.mp ht
  have hd(t)(hs:t∈Icc a r):HasDerivAt Y (p.field.eval (m.run u t)).2 t:=by
    have hh:=(h.solution ⟨hh.1.le.trans hs.1,hs.2.trans ht.2.le⟩).snd
    rwa [hu,original] at hh
  have hf:MonotoneOn Y (Icc a r):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t hs=>(hd t hs).continuousAt.continuousWithinAt)
      (fun t hs=>(hd t (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro t hs
    rw [(hd t (interior_subset hs)).deriv]
    rw [interior_Icc] at hs
    exact le_of_not_gt (hneg ⟨hs.1,hs.2.trans ht.1⟩)
  exact (he r ⟨hr,ht.2.le⟩).not_ge (hi.symm.trans_le (hf (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le))
end Chambers.Skies.Median.Haven.Cypress