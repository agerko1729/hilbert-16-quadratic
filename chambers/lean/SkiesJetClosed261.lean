import SkiesJetContinue261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine
variable {w:Data} {f:Coeff} {p C t:ℝ}
theorem miss (h:Sheet w) (hg:Lifted (-1) w):
    ∃t<0,Turns (atRate w t) ∧ (atRate w t).f∈U ∧ Lane (-1) (atRate w t) w:=by
  have hh:=rzero h.h h.ht
  have ha:∀ᶠ t in 𝓝 (0:ℝ),Turns (atRate w t):=
    Patch.turns_near (continuous_rate h.h).continuousAt continuousAt_const
      (by rw [hh];exact weak_turns h.h h.ht)
  have hb:∀ᶠ g in 𝓝 w.f,TraceWall.Fair g:=eventually_eventually_nhds.mpr hg.fair
  have he:∀ᶠ t in 𝓝 (0:ℝ),TraceWall.Fair (atRate w t).f:=by
    apply ((continuous_rate h.h).tendsto 0).eventually
    simpa only [hh] using hb
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩:=mem_nhds_iff_exists_Ioo_subset.mp (ha.and he)
  obtain ⟨s,hv,hu⟩:=exists_between hl
  have ht (t:ℝ) (hk:t∈Icc s 0):Lifted (-1) (atRate w t):=by
    rcases hk.2.eq_or_lt with rfl|hc
    · rwa [hh]
    obtain ⟨hn,hf⟩:=hs ⟨hv.trans_le hk.1,hc.trans hr⟩
    have hj:=at_roots h.h t
    refine ⟨hj.regular_roots,hj.chart.infty.1,hf,⟨hj.zn.2.1,?_,hj.marked.2.1.2,by norm_num⟩,
      ⟨hj.zn.2.2,?_,hj.marked.2.2.2,one_ne_zero⟩,?_,fun x hx=>.inl (weak_unique hj hn x hx)⟩
    · change 0≤ -1*tr (atRate w t).f (atRate w t).q
      simpa using (at_neg h.h hc).le
    · change 0≤1*tr (atRate w t).f (atRate w t).r
      rw [one_mul];exact (exclusive hj hn).2.2.le
    exact fun e=>((neg_neg_of_pos h.h.hC).trans h.h.v).ne (congrArg Prod.fst e)
  have hi:=arc hu.le (fun t _=>rt_smooth w t) (fun t _=>at_roots h.h t) ht
  have hj:Turns (atRate w s):=(hs ⟨hv,hu.trans hr⟩).1
  rw [hh] at hi
  exact ⟨s,hu,hj,reg (at_roots h.h s) hi.source_mem hj (at_neg h.h hu),hi⟩
namespace Patch
variable {x y:Patch}
theorem border_lift (hc:0<C) (hy:y∈closure (reached true p C x)) (hh:Sheet (model p y C))
    (hf:Lifted (-1) (model p y C)):Signal (model p y C):=by
  obtain ⟨t,ht,ha,hb,hk⟩:=miss hh hf
  obtain ⟨z,hz,hj⟩:=((mem_closure_iff_frequently.mp hy).and_eventually (sheet_join hh hf)).exists
  have hr:Sheet (model p z C):=(hz.target_mem.1.good hc).1
  obtain ⟨s,hs,hw⟩:Signal (model p z C):=hz.target_mem.2
  have ho:=attach hr hj.target_mem hs hw
  have hi:=active_reg (at_roots hr.h s) hr.hs hw (at_neg hr.h hs)
  have he:=Lane.joins ((ho.trans hj.symm).trans hk.symm) hi hb
  exact ⟨t,ht,transfer hw (at_roots hh.h t) ha he⟩
theorem Border.top (hx:Border true p y) (hc:0<C) (hy:y∈closure (reached true p C x)):
    Median.L (model p y C)=0:=by
  change Median.L (hx.toBase.table.model C)=0
  rw [hx.toBase.table.idL hx.toBase.aligned hc]
  change L p y=0
  apply le_antisymm hx.merit
  by_contra! hl
  have ht:=hx.toBase.of_mark hc hx.opens
  have hb:=border_lift hc hy ht (fair_lift ht (hx.falls hc hl).lift.fair (by norm_num))
  have hm:0<(p+1)*(a (model p y C)-lip (model p y C)):=
    mul_pos ht.h.posK (sub_pos.mpr (hb.strict ht))
  rw [margin ht.h] at hm
  have he:=pos_of_mul_pos_right hm (mul_pos (rise_pos ht.h) hc).le
  exact hx.out ⟨hx.toBase,(hx.toBase.table.opened hc).mpr (hb.active ht).1,sub_pos.mp he,hl⟩
theorem continue_route (hc:0<C) (hy:y∈closure (reached true p C x)) (hh:Sheet (model p y C))
    (hf:Route f (model p x C)) (hs:Signal (model p y C)):Route f (model p y C):=by
  obtain ⟨g,hg⟩:=hs.route hh
  obtain ⟨z,hz,hj⟩:=((mem_closure_iff_frequently.mp hy).and_eventually (kept hh hg)).exists
  exact hg.prepend ((route_joins hc hz hf).join (hz.target_mem.1.good hc).1 hj)
end Patch
end Chambers.Skies.Median.Jet