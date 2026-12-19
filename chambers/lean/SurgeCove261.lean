import SurgeTrack261
import FoldDescent261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
variable {L:ℝ}
def land (L:ℝ) (v:Key):=L*passage v
def Divided (v:Key):=∃l u,Rock.Switch (field v.1.1) v.1.2 l v.2 ∧ Rock.Switch (field v.1.1) v.1.2 v.2 u
theorem cross {a b:ℝ} (ha:L*a<0) (hb:0<L*b):a*b<0:=by
  exact neg_of_mul_neg_right (show L^2*(a*b)<0 by nlinarith only [mul_neg_of_neg_of_pos ha hb]) (sq_nonneg L)
theorem coast (he:(field f).eval m=0) (hx:x∈hits (field f) m)
    (hn:deriv (Confinement.delta (field f) m) x=0)
    (hc:L*iteratedDeriv 2 (Confinement.delta (field f) m) x<0):
    ∀ᶠv in 𝓝 ((f,m),x),0<land L v→Divided v:=by
  let D:=fun y=>L*Confinement.delta (field f) m y
  have ha:AnalyticAt ℝ (Confinement.delta (field f) m) x:=(hx.1.regular he).1.sub analyticAt_id
  have hb:AnalyticAt ℝ D x:=analyticAt_const.mul ha
  have hd:deriv D x=0:=by unfold D;rw [deriv_const_mul_field,hn,mul_zero]
  have hv:deriv (deriv D) x<0:=by
    rw [iteratedDeriv_succ,iteratedDeriv_one] at hc
    rw [show deriv D=fun y=>L*deriv (Confinement.delta (field f) m) y from
      funext fun _=>deriv_const_mul_field ..,deriv_const_mul_field]
    exact hc
  have hs:D x=0:=by unfold D;rw [hx.2,mul_zero]
  have hl:=DoubleParams.Moving.left_negative hb hs hd.ge (fun _=>hv)
  have hr:=DoubleParams.Deformation.right_negative hb hs hd.le (fun _=>hv)
  obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp (passes he hx.1).2
  obtain ⟨a,b,hab,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨l,hl,hL⟩:=(hl.and (Ioo_mem_nhdsLT hab.1)).exists
  obtain ⟨r,hr,hR⟩:=(hr.and (Ioo_mem_nhdsGT hab.2)).exists
  have ray (w:Coeff×Plane) (hw:w∈U) (t:ℝ) (ht:t∈Icc l r):HasRay (field w.1) w.2 t:=
    hUV (a:=(w,t)) ⟨hw,hv ⟨hL.1.trans_le ht.1,ht.2.trans_lt hR.2⟩⟩
  have hne (t:ℝ) (ht:t∈Icc l r) (hs:D t<0):∀ᶠw in 𝓝 ((f,m),x),land L (w.1,t)<0:=by
    have hk:=ray (f,m) (mem_of_mem_nhds hU) t ht
    have hz:ContinuousAt (fun w:Key=>land L (w.1,t)) ((f,m),x):=
      continuousAt_const.mul ((passes he hk).1.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl)
    exact hz.eventually_lt_const hs
  have ht:=hL.2.trans hR.1
  filter_upwards [prod_mem_nhds hU (Ioo_mem_nhds hL.2 hR.1),hne l (left_mem_Icc.mpr ht.le) hl,
    hne r (right_mem_Icc.mpr ht.le) hr] with w h j k hm
  exact ⟨l,r,⟨h.2.1,fun y hy=>ray _ h.1 y ⟨hy.1,hy.2.trans h.2.2.le⟩,cross j hm⟩,
    h.2.2,fun y hy=>ray _ h.1 y ⟨h.2.1.le.trans hy.1,hy.2⟩,by rw [mul_comm];exact cross k hm⟩
end Fold
end Chambers.Rock.Surge