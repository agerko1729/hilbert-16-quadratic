import HoldProduct261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w L X D Box)
open Glide (K)
variable {v:SetPoint} {f:Coeff}
set_option maxHeartbeats 900000 in
theorem receipt (h:Shut v.1 v.2) (ha:0<v.1.a) :
    ContinuousAt (fun z:SetPoint=>tax z.1 z.2) v:=by
  have ca:ContinuousAt (fun z:SetPoint=>z.1.a) v:=by unfold Base.a;fun_prop
  have cb:ContinuousAt (fun z:SetPoint=>z.1.b) v:=by unfold Base.b;fun_prop
  have ch:ContinuousAt (fun z:SetPoint=>z.1.h) v:=by unfold Base.h;fun_prop
  have cd:ContinuousAt (fun z:SetPoint=>z.1.d) v:=cd.continuousAt
  have ck:ContinuousAt (fun z:SetPoint=>K z.1) v:=cK.continuousAt
  have cw:ContinuousAt (fun z:SetPoint=>w z.1 z.2) v:=by unfold w;fun_prop
  have cl:ContinuousAt (fun z:SetPoint=>L z.1 z.2) v:=by unfold L;fun_prop
  have ce:ContinuousAt (fun z:SetPoint=>D z.1) v:=by unfold D;fun_prop
  have hd:=h.time.ne'
  have cx:ContinuousAt (fun z:SetPoint=>X z.1) v:=ck.div cd hd
  have cj:ContinuousAt (fun z:SetPoint=>center z.1) v:=ch.div (continuousAt_const.mul ca) (mul_ne_zero two_ne_zero ha.ne')
  obtain ⟨hj,hr⟩:=h.distinct ha
  have ck' (F:SetPoint→ℝ) (cF:ContinuousAt F v) (hn:X v.1≠F v) :
      ContinuousAt (fun z=>aim z.1 (F z)) v ∧ ContinuousAt (fun z=>factorU z.1 (F z)) v:=by
    have hg:ContinuousAt (fun z=>strength z.1 (F z)) v:=(cmeter hd).div ((cx.sub cF).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hn))
    have hi:ContinuousAt (fun z=>step z.1 (F z)) v:=(hg.sub ca).div cd hd
    refine ⟨hi.prodMk ?_,?_⟩
    · exact ((ch.add (ck.mul hi)).sub ((continuousAt_const.mul hg).mul cF)).div cd hd
    unfold factorU
    exact ((continuousAt_const.add (continuousAt_const.mul (cF.pow 2))).sub ((continuousAt_const.mul cF).mul cx)).div
      (cd.mul ((cx.sub cF).pow 2)) (mul_ne_zero hd (pow_ne_zero _ (sub_ne_zero.mpr hn)))
  obtain ⟨ca₁,cu₁⟩:=ck' _ cj hj
  obtain ⟨ca₂,cu₂⟩:=ck' _ continuousAt_snd hr
  have cs:ContinuousAt (fun z:SetPoint=>slopeW z.1 z.2 (aim z.1 (center z.1))) v:=by
    have ht:ContinuousAt (fun z:SetPoint=>rho z.1 z.2 (aim z.1 (center z.1))) v:=by
      unfold rho;refine ContinuousAt.div ?_ (cl.add cw) (h.rigid ha).ne'
      exact (continuousAt_const.add (continuousAt_snd.pow 2)).sub (continuousAt_const.mul ((ca₁.fst.mul continuousAt_snd).add ca₁.snd))
    exact (ca₁.fst.sub continuousAt_snd).add (((continuousAt_const.mul continuousAt_snd).sub cd).mul ht)
  have ct:ContinuousAt (fun z:SetPoint=>slopeD z.1 (aim z.1 z.2)) v:=by
    exact ((continuousAt_const.mul ch).mul ca₂.snd).add ((continuousAt_const.mul ((continuousAt_const.mul cb).sub ca)).mul ca₂.fst)
  have cr:ContinuousAt (fun z:SetPoint=>ray z.1 z.2) v:=(cd.mul continuousAt_snd).sub ck
  have cf:ContinuousAt (fun z:SetPoint=>factorW z.1 z.2) v:=by
    unfold factorW;refine ContinuousAt.div ?_ (cr.pow 2) (pow_ne_zero _ (ray_ne _ _ hd hr));fun_prop
  have cF:ContinuousAt (fun z:SetPoint=>factorD z.1) v:=by
    have hs:4*v.1.a*v.1.d*(X v.1-center v.1)^2≠0:= by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hd) (pow_ne_zero _ (sub_ne_zero.mpr hj))
    unfold factorD;refine ContinuousAt.div ?_ ?_ hs <;>fun_prop
  exact (((((cw.pow 2).mul (cu₁.add cF)).add (ce.mul (cu₂.add cf))).add (cw.mul cs)).add ct).div
    ((cw.pow 2).add ce) (h.disjoint ha).ne'
theorem rate_bound {k l d t:ℝ} (hd:0<d) (hk:k≠ -1):∃M:ℝ,∀v∈shelf f k l d t,0<M+tax v.1 v.2:=by
  have hi:ContinuousOn (fun v:SetPoint=>tax v.1 v.2) (shelf f k l d t):=by
    intro v hv
    have he:=hv.1.close (hd.trans_le hv.2.2.2.1)
    exact (receipt he (he.positive (hv.2.1.trans_ne hk))).continuousWithinAt
  obtain ⟨A,hA⟩:=((bound_shelf k l d t hd).image_of_continuousOn hi).bddBelow
  exact ⟨1-A,fun v hv=>by have hh:=hA (mem_image_of_mem _ hv);change A ≤ tax v.1 v.2 at hh;linarith only [hh]⟩
end Chambers.Sct.Hold