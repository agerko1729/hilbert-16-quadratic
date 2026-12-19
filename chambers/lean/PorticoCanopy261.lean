import PorticoSeed261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
lemma advance {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p:E} {F:E×ℝ→ℝ}
    (hc:ContDiffAt ℝ 1 F (p,0)) (hd:0<deriv (fun t=>F (p,t)) 0):
    ∀ᶠz in 𝓝 (p,0),0<z.2→F (z.1,0)<F z:=by
  have he:HasDerivAt (fun t=>F (p,t)) (fderiv ℝ F (p,0) (0,1)) 0:=
    (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ p).prodMk (hasDerivAt_id' _))
  have hi:=local_increase (hc.hasStrictFDerivAt one_ne_zero) (he.deriv ▸ hd)
  have ht:Continuous (fun z:E×ℝ=>((z.1,(0:ℝ)),z.2)):=by fun_prop
  filter_upwards [(ht.tendsto (p,0)).eventually hi] with z hz hp
  have eq:(z.1,(0:ℝ))+z.2 • ((0,1):E×ℝ)=z:=by ext <;>simp
  exact (hz hp).trans_eq (congrArg F eq)
def lower (v:Leaf):=shift (v.1,-v.2)
lemma lower_start (g:Coeff):lower (g,0)=g:=by simp [lower,shift,Hopf.drift_start]
lemma smooth_lower:ContDiff ℝ ω lower:=smooth_shift.comp (contDiff_fst.prodMk contDiff_snd.neg)
lemma lower_ruddy (he:vel g 0=0) (ht:tr g 0≤0) (hx:0<x):Ruddy (lower (g,x)):=by
  refine ⟨(Hopf.drift_zero _ _ _).trans he,?_⟩
  unfold lower shift;rw [Hopf.drift_tr];linarith only [ht,hx]
lemma decline (H:Signed (field f) 0) (h:ZeroTrace (field f) 0) (he:vel f 0=0):
    ∃r>0,∀ᶠv in 𝓝 ((f,0):Leaf),0<v.2→∀x∈Ioo 0 r,front H (lower v,x)<front H (v.1,x):=by
  let F:=fun z:Leaf×ℝ=> -front H (feather (z.1,-z.2))
  have ht:AnalyticAt ℝ F ((f,0),0):=by
    have hi:AnalyticAt ℝ (fun z:Leaf×ℝ=>feather (z.1,-z.2)) ((f,0),0):=
      (smooth_feather.comp (contDiff_fst.prodMk contDiff_snd.neg)).contDiffAt.analyticAt
    exact ((an_front H).comp_of_eq hi (by simp)).neg
  have hd:HasDerivAt (fun t=>F ((f,0),t)) (FourCycles.Confinement.turnTime (field f) 0) 0:=by
    apply (((shift_rate H h he).comp_of_eq 0 (hasDerivAt_neg' (0:ℝ)) (by simp)).neg).congr_deriv
    ring
  have hi:=advance ht.contDiffAt (hd.deriv.symm ▸ h.Tpos)
  have hc:Continuous (fun z:Leaf×ℝ=>((z.1.1,z.2),z.1.2)):=by fun_prop
  obtain ⟨r,hr,hh⟩:=FourCycles.Confinement.prod_radius ((hc.tendsto ((f,0),0)).eventually hi)
  refine ⟨r,hr,hh.mono (fun _ h ht x hx=>?_)⟩
  have hv:=h x (by rw [abs_of_pos hx.1];exact hx.2) ht
  simp only [F,neg_zero,feather_start,neg_lt_neg_iff] at hv
  exact hv
def Dusk (H:Signed (field f) 0) (r:ℝ) (g:Coeff):=vel g 0=0 ∧ tr g 0≤0 ∧ ∀x∈Ioo 0 r,front H (g,x)≤0
lemma Alone.dusk (h:Alone g) (hr:0<r) (he:front H (g,r)<0)
    (hk:∀x∈Ioc 0 r,HasRay (field g) 0 x ∧ gap g x=x*front H (g,x)):Dusk H r g:=by
  refine ⟨h.room.zero,h.red.le,fun x hx=>?_⟩
  by_contra! hn
  have hp:0<gap g x:=(mul_pos hx.1 hn).trans_eq (hk _ ⟨hx.1,hx.2.le⟩).2.symm
  have hq:gap g r<0:=(hk _ ⟨hr,le_rfl⟩).2.trans_lt (mul_neg_of_pos_of_neg hr he)
  obtain ⟨v,hv,hh,hd⟩:=FourCycles.One.Stable.find_cross false (f:=gap g) hx.2
    (fun _ ht=>((hk _ ⟨hx.1.trans_le ht.1,ht.2⟩).1.regular h.good.1).1.sub analyticAt_id) ⟨hp.le,hq.le⟩
  exact hd.not_gt (h.slope ⟨(hk _ ⟨hx.1.trans_le hv.1,hv.2⟩).1,hh⟩)
end Local
end Chambers.Portico
