import WakeRudder261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Chambers.Affine Inlet.Basin
theorem low (h:p.indefinite) (ha:1<p.A) (ht:p.e+2*p.A*p.C<0) (hy:0<y)
    (he:p.R y=0) (hh:p.h y<0):0<p.α:=by
  have hb:=h.1
  have hq:=h.2.2.1
  have hk:0<p.t:=by unfold Params.t;positivity
  have hl:y<p.A:=by
    by_contra! hn
    have hr:=sub_nonneg.mpr hn
    exact hh.not_ge (by unfold Params.h;positivity)
  have hv:p.R p.A-p.R y=(p.A-y)*(p.e+(p.A+y)*p.C-p.t*(p.A-1)/y-p.q*p.t^2*(p.A+y)/y^2):=by
    unfold Params.R Params.xNull Params.t
    field_simp;ring
  have hu:p.e+(p.A+y)*p.C-p.t*(p.A-1)/y-p.q*p.t^2*(p.A+y)/y^2<0:=by
    linarith only [ht,mul_lt_mul_of_pos_right hl h.2.1,show 0<p.t*(p.A-1)/y by positivity,show 0<p.q*p.t^2*(p.A+y)/y^2 by positivity]
  exact div_pos (neg_pos.mpr (by linarith only [hv,he,mul_neg_of_pos_of_neg (sub_pos.mpr hl) hu])) (add_pos one_pos hb)
theorem Water.elastic (h:Water v):(decode v).e+2*(decode v).A*(decode v).C<0:=by
  let p:=decode v
  have hm:p.indefinite:=h.high.mode
  have hq:=hm.2.2.1
  have hk:0<p.k:=sub_pos.mpr hm.2.2.2
  have hz:p.α=0:=h.weak
  have hc:p.C<p.θ:=by unfold Params.θ;apply lt_add_of_pos_right;positivity
  have he:=p.interpolate_e hm.1 (Form.high hm).ne'
  have ha:1<p.A:=h.high.bound.2.1
  have ht:0<p.t:=by unfold Params.t;positivity
  have hu:(1+p.A)*p.θ<p.β:=h.excess
  change p.e+2*p.A*p.C<0
  linarith only [hz,he,hu,mul_lt_mul_of_pos_left hc (add_pos one_pos hm.1),
    mul_pos (sub_pos.mpr ha) (mul_pos (add_pos one_pos hq) (sq_pos_of_pos ht))]
def down (v:Site):=∃m:Plane,0<m.2 ∧ vel (F v) m=0 ∧ tr (F v) m<0
theorem Shore.near (h:Shore v):∀ᶠ z in 𝓝 v,down z → Place z:=by
  obtain ⟨w,k⟩:=h.toWater.peak
  have hb:Continuous (fun z:Site=>(decode z).e+2*(decode z).A*(decode z).C):=by unfold decode;fun_prop
  filter_upwards [range_near h.high.mode,hb.continuousAt.eventually_lt_const h.toWater.elastic,
    h.wet.near k.q,environment k,continuousAt_snd.fst.eventually_const_lt h.high.bound.2.1]
    with z hp he hw hk ha hz
  obtain ⟨m,hy,hz,ht⟩:=hz
  have hh:0<(decode z).α:=by
    apply low hp ha he hy (null hp hz).2
    exact ((Params.trace_nullcline _ hy.ne' (Form.high hp).ne').symm.trans
      ((congrArg _ (null hp hz).1.symm).trans (Ascend.trace ..))).trans_lt ht
  exact ⟨hp,(hk hh.le).well,(hk hh.le).excess,hw,hh⟩
theorem anchor {g:Coeff} (h:Sct.Face g) (hb:0<(project g).B)
    (he:vel g 0=0) (hm:tr g 0<0) (hj:JoinedIn U f g):down (attach g) ∧ JoinedIn U f (F (attach g)):=by
  obtain ⟨w⟩:=h.positive.pos_roots hb
  rw [attach,back_data hb w]
  let b:=Binest.raw (Chart.process g)
  have hp:Pushes (Chart.shear g) (Chart.offset g) g b.make:=by
    rw [Binest.make_raw (Chart.processed h.mixed h.level)];exact h.pushes
  have ht:0<w.change.scale:=inv_pos.mpr (mul_pos hb w.hs)
  have hk:=hp.joined (Chart.shear_direct h.mixed) hj.target_mem
  have hl:=hj.trans (hk.trans (Ascend.directed_model (p:=b) w ht hk.target_mem))
  let s:=Chart.offset g
  have hu:vel b.make s=0:=by simpa only [he,act_zero,zero_add] using hp.forward 0
  have hv:tr b.make s<0:=by simpa only [act_zero,zero_add] using (hp.eigenvalues 0).1.trans_lt hm
  have hr:=Ascend.push_model (p:=b) w
  refine ⟨⟨w.change.map s,Tests.Roots.mot w h.height,?_,?_⟩,hl⟩
  · have hx:=hr.forward s
    rw [show vel (_ • b.make) s=0 by rw [vel,smul_hom,←vel,hu,smul_zero],act_zero] at hx
    exact hx
  have hx:=(hr.eigenvalues s).1
  rw [smul_tr] at hx
  exact hx.trans_lt (mul_neg_of_pos_of_neg ht hv)
end Chambers.Sct.Jump.Shoal.Wake
