import WallLoss261
import WallKeep261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
variable {p:Params} {e L z a:ℝ} {f:Coeff}
def win (a:ℝ) (p:Params):=Real.exp (-(a*p.bounty))*p.gap
theorem cwin:Continuous (win a):=by unfold win gap bounty k v b;fun_prop
theorem Track.grows (h:Track p) (ha:p.price<a):∀ᶠ t in 𝓝[>] (0:ℝ),win a p<win a (p.path t):=by
  have hd: HasDerivAt (fun t=>win a (p.path t))
      (Real.exp (-(a*p.bounty))*(2*a*(p.k*p.di)*p.gap+(p.dB-p.dj))) 0:=by
    apply ((((Track.dbounty p).const_mul a).neg.exp).mul (p.path_b.sub p.path_v)).congr_deriv
    simp only [Pi.sub_apply,Pi.neg_apply,path₀,Params.gap];ring
  have ht: -p.safe<a*(2*(p.k*p.di)):=(div_lt_iff₀ (mul_pos (by norm_num) h.rim.force)).mp ha
  have hv:0<2*a*(p.k*p.di)*p.gap+(p.dB-p.dj):=by
    have hm:0<p.gap:=h.minus
    linarith only [mul_lt_mul_of_pos_left ht hm,h.safe_gap]
  simpa only [path₀] using improves hd (mul_pos (Real.exp_pos _) hv)
theorem Row.move (h:Row f z e L p) (he:0<e) (hL:3<L) (hv:0<win a p)
    (hm:IsMaxOn (win a) (closure (garden f z e L)) p) (ha:p.price<a):lock f:=by
  obtain ⟨hr,hf⟩:=h.fit he
  have ht:=hr.rail (pos_of_mul_pos_right hv (Real.exp_pos _).le)
  have hu:=h.edge he
  have hs:=ht.stop hu
  rcases hs.merit.eq_or_lt with hd|hd
  · exact hs.level hd
  have hn:=ht.toCore.toSeed.signEq.mp hd
  have hg:=ht.toCore.ordered hs
  have hw:Tendsto p.path (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa only [path₀] using (p.pathc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,h₁,h₂,h₃,h₄⟩:=((ht.grows ha).and ((ht.sweep hu hn).and
    ((ht.keeps hg hf he hL).and (hw.eventually (live_near ⟨ht,hg,hn⟩))))).exists
  exact (h₁.not_ge (hm (subset_closure (show p.path t∈garden f z e L from ⟨h₄.1,h₂.self_of_nhds,h₃⟩)))).elim
theorem Track.arrives (h:Track p) (hs:p.num<0) (he:Edge f (p.point z)):lock f:=by
  obtain ⟨q,hq,h₀,hE⟩:=polish h he hs
  obtain ⟨e,L,he,hL,hF⟩:=hq.1.frame_exists hE
  let D:=closure (garden f z e L)
  have hd:IsCompact D:=garden_bound hL
  have hm:q∈D:=subset_closure ⟨hq.1,h₀,hF⟩
  have hc:ContinuousOn price D:=fun r hr=>((Row.fit hr he).1.cprice).continuousWithinAt
  obtain ⟨s,_,hu⟩:=hd.exists_isMaxOn ⟨q,hm⟩ hc
  let a:=s.price+1
  obtain ⟨w,hw,hmax⟩:=hd.exists_isMaxOn ⟨q,hm⟩ (cwin (a:=a)).continuousOn
  have ha:w.price<a:=(hu hw).trans_lt (lt_add_one _)
  have hv:0<win a q:=mul_pos (Real.exp_pos _) hq.1.minus
  exact Row.move hw he hL (hv.trans_le (hmax hm)) hmax ha
end Chambers.Sct.Hold.Wall.Params