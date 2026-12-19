import CorkFloat261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.CoveS
variable {a b:Sheet}
def V:Set Sheet:=(Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo 0 1 ×ˢ Ioo 0 1
def R (a:Sheet):=1+a.q*(1-a.w)
def T (a:Sheet):Sheet:=((a.q,-R a*a.u-(1-a.u)*R a*a.v/(1+a.q)),(-R a*a.u,a.w))
theorem connected:IsPreconnected (T '' V):=by
  have hc:ContinuousOn T V:=by
    intro a ha
    have he:1+a.1.1≠0:=(add_pos one_pos ha.1.1.1).ne'
    unfold T R q u v w
    exact (by fun_prop : ContinuousAt _ a).continuousWithinAt
  exact ((isPreconnected_Ioo.prod isPreconnected_Ioo).prod (isPreconnected_Ioo.prod isPreconnected_Ioo)).image _ hc
theorem convert (a:Sheet):a.P*a.u+a.B=R a+a.v-(1+a.q)*(a.v-a.u):=by unfold P B R;ring
theorem good (h:a∈V):CoveS (T a):=by
  obtain ⟨⟨hq,hu⟩,hv,hw⟩:=h
  change a.q∈Ioo 0 1 at hq;change a.u∈Ioo 0 1 at hu
  change a.v∈Ioo 0 1 at hv;change a.w∈Ioo 0 1 at hw
  have hr:0<R a:=add_pos one_pos (mul_pos hq.1 (sub_pos.mpr hw.2))
  have ht:0<1+a.q:=add_pos one_pos hq.1
  have hi:0<(1-a.u)*R a:=mul_pos (sub_pos.mpr hu.2) hr
  have hh:(T a).Stair:=⟨sub_lt_self _ (div_pos (mul_pos hi hv.1) ht),mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hu.1,hw⟩
  have hz:(T a).Side:=⟨hh.valid hq,hh.2⟩
  refine ⟨hz,?_⟩
  change 0<(1-(T a).u)*((T a).P*(T a).u+(T a).B)+0
  rw [add_zero,convert]
  apply mul_pos (sub_pos.mpr (hz.un.trans one_pos))
  change 0<R a+ -R a*a.u-(1+a.q)*(-R a*a.u-(-R a*a.u-(1-a.u)*R a*a.v/(1+a.q)))
  rw [sub_sub_cancel,mul_div_cancel₀ _ ht.ne']
  linarith only [mul_pos hi (sub_pos.mpr hv.2)]
theorem inside (h:a.CoveS):a∈T '' V:=by
  have hv:=h.1.split.1
  have hq:=h.1.good.1
  have hp:=h.2
  change 0<(1-a.u)*(a.P*a.u+a.B)+0 at hp
  rw [add_zero,convert] at hp
  have hu:=pos_of_mul_pos_right hp (sub_pos.mpr (h.1.un.trans one_pos)).le
  have ht:=add_pos one_pos hq.1
  have he:=mul_pos ht (sub_pos.mpr h.1.good.sorted.1)
  have hk:0<R a+a.v:=by linarith only [he,hu]
  have hl:0<R a:=by linarith only [hk,hv]
  let x:= -a.v/R a
  let y:=(1+a.q)*(a.v-a.u)/(R a+a.v)
  let b:Sheet:=((a.q,x),(y,a.w))
  refine ⟨b,⟨⟨hq,div_pos (neg_pos.mpr hv) hl,(div_lt_one hl).mpr (by linarith only [hk])⟩,
    ⟨div_pos he hk,(div_lt_one hk).mpr (sub_pos.mp hu)⟩,h.1.split.2⟩,?_⟩
  have hx: -R a*x=a.v:=by unfold x;field_simp
  have hy:(1-x)*R a*y/(1+a.q)=a.v-a.u:=by unfold x y;field_simp;ring
  change ((a.q,-R a*x-(1-x)*R a*y/(1+a.q)),(-R a*x,a.w))=a
  rw [hx,hy,sub_sub_cancel];rfl
end Sheet.CoveS
theorem Sheet.BayS.join (h:Sheet.BayS f) (k:Sheet.BayS g):JoinedIn U f g:=by
  obtain ⟨a,ha,hh⟩:=h
  obtain ⟨b,hb,hk⟩:=k
  refine Sheet.bears.join (Sheet.bears.travel hh Sheet.CoveS.connected ?_ ha.inside hb.inside) hk hb.warm.ashore
  rintro _ ⟨c,hc,rfl⟩;exact (Sheet.CoveS.good hc).warm.ashore
end Chambers.Sct.Inlet
