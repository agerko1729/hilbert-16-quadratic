import PorticoRailMath261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
def level (u:Data):=100/(heat u)^4
lemma level_pos (h:Tower u):0<level u:=by
  unfold level
  have ht:0<(heat u)^2:=sq_pos_of_neg h.high
  rw [show (heat u)^4=((heat u)^2)^2 by ring];positivity
lemma fit (h:Tower u) (k:Local.Quill z) (hs:heat z≤heat u):
    speedW (wind z)<0 ∧ |climb z|< -level u*speedW (wind z) ∧ |b (wind z)|< -level u*speedW (wind z) ∧
      level u*speedW (wind z)<trail z:=by
  have hp:0<(heat u)^2:=sq_pos_of_neg h.high
  have hq: (heat u)^2≤(heat z)^2:=by nlinarith only [hs,h.high]
  have hr:=power k.1
  have ht: (heat u)^2≤run z:=hq.trans (weak_bound k.1)
  have he: (heat u)^2≤1:=by nlinarith only [h.high,h.low]
  have hh:2*speedW (wind z)≤ -(heat u)^2*run z:=by
    linarith only [cooling k.1,mul_le_mul_of_nonneg_right hq hr.le]
  have hv:speedW (wind z)<0:=by linarith only [hh,mul_pos hp hr]
  have hj:10*((size z)^2+1)< -level u*speedW (wind z):=by
    have hi:(heat u)^2*((size z)^2+1)≤4*run z:=by
      linarith only [mul_le_mul_of_nonneg_left (square k.1) hp.le,mul_le_mul_of_nonneg_right he hr.le,ht]
    have h₁:=mul_le_mul_of_nonneg_left hi hp.le
    unfold level;rw [←neg_div,div_mul_eq_mul_div,lt_div_iff₀ (show 0<(heat u)^4 by nlinarith only [mul_pos hp hp])]
    linarith only [h₁,hh,mul_pos hp hr]
  obtain ⟨ha,hb⟩:=reach k
  exact ⟨hv,ha.trans_lt hj,hb.trans_lt hj,by linarith only [trail_lb k,hj,sq_nonneg (size z)]⟩
def box (u:Data):Set Data:={v|score v=0 ∧ heat v∈Icc (-(1/5)) (heat u) ∧
    a u*Real.exp (level u*(heat v-heat u))≤a v ∧ a v≤a u*Real.exp (level u*(heat u-heat v)) ∧
    |b v-b u|≤level u*(heat u-heat v) ∧ border u*Real.exp (level u*(heat v-heat u))≤border v}
lemma arrive (h:Tower u):u∈box u:=by
  change score u=0 ∧ _
  exact ⟨h.flat,⟨h.low,le_rfl⟩,by simp⟩
lemma included (h:Tower u) (hv:z∈box u):Tower z:=by
  have hi:= (region h.up h.flat h.high).mp h.base
  have ha:0<a z:=(mul_pos h.up (Real.exp_pos _)).trans_le hv.2.2.1
  have he:0<border z:=(mul_pos hi (Real.exp_pos _)).trans_le hv.2.2.2.2.2
  have ht:=hv.2.1.2.trans_lt h.high
  exact ⟨(region ha hv.1 ht).mpr he,ha,hv.1,hv.2.1.1,ht⟩
lemma compact_box (h:Tower u):IsCompact (box u):=by
  let V:=fun v:Data=>level u*(heat v-heat u)
  let L:=fun v:Data=>level u*(heat u-heat v)
  have hs:=smooth_heat.continuous
  have hc:Continuous score:=by unfold score a c;fun_prop
  have ca:Continuous a:=by unfold a;fun_prop
  have cb:Continuous b:=by unfold b;fun_prop
  have hv:Continuous V:=continuous_const.mul (hs.sub continuous_const)
  have hl:Continuous L:=continuous_const.mul (continuous_const.sub hs)
  have ha:Continuous (fun v=>a u*Real.exp (V v)):=continuous_const.mul (Real.continuous_exp.comp hv)
  have hb:Continuous (fun v=>a u*Real.exp (L v)):=continuous_const.mul (Real.continuous_exp.comp hl)
  have hq:Continuous (fun v=>border u*Real.exp (V v)):=continuous_const.mul (Real.continuous_exp.comp hv)
  have he:IsClosed (box u):=by
    apply isClosed_iff_frequently.mpr
    intro v hm
    have hi: a u*Real.exp (V v)≤a v:=(isClosed_le ha ca).mem_of_frequently_of_tendsto (hm.mono fun _ h=>h.2.2.1) tendsto_id
    have hj:0<a v:=(mul_pos h.up (Real.exp_pos _)).trans_le hi
    refine ⟨(isClosed_eq hc continuous_const).mem_of_frequently_of_tendsto (hm.mono fun _ h=>h.1) tendsto_id,
      isClosed_Icc.mem_of_frequently_of_tendsto (hm.mono fun _ h=>h.2.1) (hs.tendsto _),hi,
      (isClosed_le ca hb).mem_of_frequently_of_tendsto (hm.mono fun _ h=>h.2.2.2.1) tendsto_id,
      (isClosed_le (cb.sub continuous_const).abs hl).mem_of_frequently_of_tendsto (hm.mono fun _ h=>h.2.2.2.2.1) tendsto_id,?_⟩
    by_contra! hh
    obtain ⟨_,hg,hg'⟩:=(hm.and_eventually ((smooth_border hj).continuousAt.eventually_lt hq.continuousAt hh)).exists
    exact hg'.not_ge hg.2.2.2.2.2
  let G:=fun p:ℝ×Plane=>at' p.1 p.2.1 p.2.2
  have hg:Continuous G:=by unfold G at';fun_prop
  let K:=Icc 0 (a u*Real.exp (level u)) ×ˢ (Icc (b u-level u) (b u+level u) ×ˢ Icc (-(1/5):ℝ) (heat u))
  have hK:IsCompact K:=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine (hK.image hg).of_isClosed_subset he ?_
  intro z hz
  have hh:level u*(heat u-heat z)≤level u:=by
    have hk:heat u-heat z≤1:=by linarith only [hz.2.1.1,h.high]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (level_pos h).le
  have ht:=abs_le.mp (hz.2.2.2.2.1.trans hh)
  have hp:a z≤a u*Real.exp (level u):=hz.2.2.2.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) h.up.le)
  exact ⟨(a z,b z,heat z),⟨⟨(included h hz).up.le,hp⟩,⟨by linarith only [ht.1],by linarith only [ht.2]⟩,hz.2.1⟩,force hz.1⟩
end Hill
end Chambers.Portico
