import SkiesEchoCompact261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
open Jet.Patch (line line_zero extend)
variable {p C R:ℝ} {x y:Box}
theorem up {F:Box→ℝ} {v:Box} {d:ℝ} (h:ContDiffAt ℝ 1 F x)
    (hd:HasDerivAt (F ∘ line x v) d 0) (hp:0<d):
    ∀ᶠ z:Box×ℝ in 𝓝 (x,0),0<z.2→F z.1<F (line z.1 v z.2):=by
  let g:=fun z:Box×ℝ=>line z.1 v z.2
  have hg:ContDiff ℝ 1 g:=by unfold g line;fun_prop
  have hv:ContDiffAt ℝ 1 (fun z=>F (g z)) (x,0):=by
    have he:g (x,0)=x:=line_zero ..
    exact (he.symm ▸ h).comp (x,0) hg.contDiffAt
  simpa only [g,line_zero] using lifts hv hd hp
theorem steps (hc:0<C) (hy:Force p y) (hl:0<L p y):
    ∀ᶠu:Box×ℝ in 𝓝 (y,0),0<u.2→
      let z:=line u.1 (drive p y) u.2
      t p u.1<t p z ∧ (Account p x u.1→Account p x z) ∧ (u.1∈area p C→z∈area p C):=by
  have ht:=move_near y (drive p y)
  have hv:Tendsto (fun u:Box×ℝ=>(line u.1 (drive p y) u.2,-u.2)) (𝓝 (y,0)) (𝓝 (y,0)):=by
    simpa only [neg_zero] using ht.prodMk_nhds (continuousAt_snd (p:=(y,(0:ℝ)))).tendsto.neg
  have h₁:=up hy.cL hy.dL hy.rise
  have h₂:=up (F:= -size p) hy.cs.neg hy.dSize.neg (neg_pos.mpr hy.shrinking)
  have h₅:=up (ct p).contDiffAt hy.timeD hy.fast
  filter_upwards [h₁,h₂,ht.eventually (hy.near hl),hv.eventually (purify hc hy hl),h₅] with u h₁ h₂ h₃ h₄ h₅ hu
  refine ⟨h₅ hu,?_,?_⟩
  · intro hg
    exact ⟨hg.first.trans (le_add_of_nonneg_right (mul_pos hu hy.left).le),
      (add_le_of_nonpos_right (mul_neg_of_pos_of_neg hu hy.middle).le).trans hg.second,
      hg.third.trans (le_add_of_nonneg_right (mul_pos hu hy.right).le),
      hg.rate.trans (h₁ hu).le,hg.time.trans (h₅ hu).le,(neg_lt_neg_iff.mp (h₂ hu)).le.trans hg.speed⟩
  intro hp
  refine ⟨h₃,hp.2.1.trans (h₁ hu),?_⟩
  simp only [minus] at h₄
  exact h₄ (neg_neg_of_pos hu) hp.2.2 hp.2.1 h₃
theorem improves (hc:0<C) (hy:Force p y) (hl:0<L p y) (hr:y∈closure (reached p C x)):
    ∃z∈reached p C x,t p y<t p z:=by
  let v:=drive p y
  obtain ⟨U,hU,V,hV,h⟩:=mem_nhds_prod_iff.mp (steps (x:=x) hc hy hl)
  obtain ⟨a,b,⟨ha,hb⟩,hw⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 b:=Ioo_mem_nhdsGT hb
  have hh:Tendsto (line y v) (𝓝 0) (𝓝 y):=by simpa using (Jet.Patch.line_deriv y v).continuousAt.tendsto
  obtain ⟨t,ht,hu⟩:=(hj.and ((hh.eventually (hy.near hl)).filter_mono nhdsWithin_le_nhds)).exists
  have inc (z:Box) (hz:z∈U) (r:ℝ) (hr:r∈Ioc 0 t):=
    h (a:=(z,r)) ⟨hz,hw ⟨ha.trans hr.1,hr.2.trans_lt ht.2⟩⟩ hr.1
  have hv:Wave.t p y<Wave.t p (line y v t):=(inc y (mem_of_mem_nhds hU) t ⟨ht.1,le_rfl⟩).1
  have he:ContinuousAt (fun z=>Wave.t p (line z v t)) y:=
    (ct p).continuous.continuousAt.comp (f:=fun z=>line z v t) (by unfold line;fun_prop)
  obtain ⟨w,hw,hw',hv⟩:=((mem_closure_iff_frequently.mp hr).and_eventually
    ((show ∀ᶠ z in 𝓝 y,z∈U from hU).and (he.eventually_const_lt hv))).exists
  have hp:=hw.1.target_mem
  have hk:=extend hp ht.1 (fun s hs=>(inc w hw' s hs).2.2 hp)
  exact ⟨_,⟨hw.1.trans hk,(inc w hw' t ⟨ht.1,le_rfl⟩).2.1 hw.2⟩,hv⟩
theorem escape (hc:0<C) (hx:x∈area p C):∃y∈reached p C x,1<t p y:=by
  by_contra! hn
  obtain ⟨y,hy,hm⟩:=(bounded hn).exists_isMaxOn ⟨x,subset_closure (entered hx)⟩ (ct p).continuous.continuousOn
  obtain ⟨hr,hl⟩:=enclose hx hy
  obtain ⟨z,hz,h₁⟩:=improves hc hr hl hy
  exact h₁.not_ge (hm (subset_closure hz))
end Chambers.Skies.Median.Coast.Wave.Echo