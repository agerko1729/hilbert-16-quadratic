import QuayBias261
import QuayExpand261
import ReedShelf261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)

structure Fit (p:Params):Prop extends Index p where
  dn:p.q<0
  cc:0<p.C
  pos:0<p.A
  strength:5<Focused.strength p
  shift:0≤p.α
  back:2*(1+p.A)*p.θ<p.β
  cut:(p.β+p.α)*p.f p.p<p.θ
  sun:0<Trident.G p

theorem Fit.focal (h:Fit p):0<p.f p.p:=by
  have hp:p.p<1:=(div_lt_one (add_pos zero_lt_one h.pos)).mpr (by linarith)
  exact div_pos (mul_pos (sub_pos.mpr hp) (by unfold Params.k;linarith only [h.dn,hp])) h.k_pos
theorem Fit.limit (h:Fit p):p.β*p.f p.p<p.θ:=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h.shift) h.focal.le).trans_lt h.cut
theorem Fit.area (h:Fit p):Area p:=
  ⟨h.toIndex,h.strength.le,h.shift,h.back.le,h.limit.le,fun _=>h.cut.le,fun hc=>(h.cc.not_gt hc).elim⟩
theorem fit_of_least (h:LeastBounds p) (hg:0<Trident.G p):Fit p:=by
  have H:=negative h
  refine ⟨H.toIndex,h.right,H.negative_C h.right,h.pos,(large_A h.pos).mp h.low,h.shift.le,?_,h.cut,hg⟩
  have hp : p.p<1 := (div_lt_one (add_pos zero_lt_one h.pos)).mpr (by linarith)
  have he : 0<p.k-p.p := by unfold Params.k;linarith only [h.right,hp]
  have hw := h.low
  unfold Params.pStar at hw
  have hv : 1+p.k-p.p<3/2 := by unfold Params.k at hw ⊢;linarith only [hw,h.left]
  have hv : (1+p.k-p.p)^3<(3/2:ℝ)^3 := pow_lt_pow_left₀ hv (by linarith only [he]) (by decide)
  linarith only [mul_lt_mul_of_pos_left hv h.back,h.index]

structure Shore (v:Site):Prop where
  fit:Fit (decode v)
  here:∃m,Trident.Sound (decode v) m ∧ (decode v).field.trace m≤0
structure Initial (v:Site):Prop extends Shore v where
  active:0<(decode v).α
theorem Shore.peak (k:Shore v):∃a,Peak v a:=by
  obtain ⟨m,hm,ht⟩:=k.here
  obtain ⟨a,ha⟩:=existence hm.toArea.toIndex hm.up hm.mark hm.det
  have he:a v=m:=ha.point
  subst m;exact ⟨a,hm,ha,ht,k.fit.sun.le⟩
abbrev edge:=Sct.Jump.Reed.edge
theorem Initial.pos (k:Initial v):0<edge v:=(div_pos_iff_of_pos_right (add_pos zero_lt_one k.fit.pos)).mp k.active
theorem Fit.stays (k:Fit (decode v)):∀ᶠ w in 𝓝 v,0≤(decode w).α→Fit (decode w):=by
  let h:=k.toIndex
  obtain ⟨hα,hβ,hf⟩:=params_cont h k.pos
  have hs:ContinuousAt (fun w:Site=>Focused.strength (decode w)) v:=by
    unfold Focused.strength decode;fun_prop
  have hc:=theta_cont h
  have hC:ContinuousAt (fun w:Site=>2*(1+(decode w).A)*(decode w).θ) v:=
    (continuousAt_const.mul (continuousAt_const.add continuousAt_snd.fst)).mul hc
  have hg:ContinuousAt (fun w:Site=>Trident.G (decode w)) v:=(Trident.cont_data k.area k.dn 0).1
  filter_upwards [h.stays,continuousAt_fst.fst.eventually_lt_const k.dn,continuousAt_fst.snd.eventually_const_lt k.cc,
    continuousAt_snd.fst.eventually_const_lt k.pos,hs.eventually_const_lt k.strength,
    hC.eventually_lt hβ k.back,((hβ.add hα).mul hf).eventually_lt hc k.cut,hg.eventually_const_lt k.sun]
    with w hw hq hC ha hs hb hc hg hα
  exact ⟨hw,hq,hC,ha,hs,hα,hb,hc,hg⟩
theorem Peak.place (k:Peak v a):∀ᶠ w in 𝓝 v,Shore w→Peak w a:=by
  filter_upwards [sole k,Jetty.repin k.pin] with w hw hr hk
  obtain ⟨m,hm,ht⟩:=hk.here
  have he:m=a w:=hw.unique (Quay.room hm).zero (Quay.room hm).det.le
  subst m;exact ⟨hm,hr,ht,hk.fit.sun.le⟩
theorem Initial.near (h:Initial v):∀ᶠ w in 𝓝 v,Initial w:=by
  obtain ⟨a,k⟩:=h.toShore.peak
  have he:tr (F v) (a v)<0:=(Ascend.trace ..).symm.trans_lt (k.tr_neg h.active)
  have ht:=Zeros.tr_continuous.continuousAt.comp (k.works.prodMk k.smooth.continuousAt)
  filter_upwards [h.fit.stays,(params_cont h.fit.toIndex h.fit.pos).1.eventually_const_lt h.active,sole k,
    k.smooth.continuousAt.snd.eventually_const_lt k.height,ht.eventually_lt_const he] with w hw ha hh hy ht
  have hh':=hw ha.le
  refine ⟨⟨hh',a w,⟨hh'.area,hh'.dn,(Ascend.evalu ..).trans hh.zero,hh.det.trans_eq (Ascend.determinant ..).symm,hy⟩,
      (Ascend.trace ..).trans_le ht.le⟩,ha⟩
end Chambers.Quay
