import StrandFan261

/-! At a positive-trace saddle, one gap
    grows faster than the other contracts. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
namespace Fan
open March (Strip go)
variable {u v:Site} {x:Plane} {κ N y:ℝ} (b:Fan u)
abbrev Spot:=Site×Plane
def d (z:Spot):=z.2.1-b.left (z.1,z.2.2)
def e (z:Spot):=b.right (z.1,z.2.2)-z.2.1
def a (z:Spot):=March.rate z.2*b.r.scale z
def g (z:Spot):= -(March.rate z.2*b.l.scale (flip z.1,z.2))
def Limits (κ N:ℝ) (z:Spot):=κ≤ -b.a z ∧ κ≤b.a z+b.g z ∧
    -N≤b.a z ∧ b.g z≤N ∧ b.d z≤N ∧ b.e z≤N

theorem bounds:∃ κ N,0<κ ∧ ∀ᶠ z in 𝓝 (u,u.2),b.Limits κ N z:=by
  have hf:ContinuousAt (fun z:Spot=>(flip z.1,z.2)) (u,u.2):=
    (flip_smooth.continuous.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  have hp:ContinuousAt (fun z:Spot=>March.rate z.2) (u,u.2):=Lift.continuous_up.snd.continuousAt.comp continuousAt_snd
  have ha:ContinuousAt b.a (u,u.2):=hp.mul b.r.regular.2
  have hg:ContinuousAt b.g (u,u.2):=(hp.mul (b.l.regular.2.comp (f:=fun z:Spot=>(flip z.1,z.2)) (x:=(u,u.2)) hf)).neg
  have hd:ContinuousAt b.d (u,u.2):=b.r.regular.1
  have he:ContinuousAt b.e (u,u.2):=by
    have hv:=b.l.regular.1.comp (f:=fun z:Spot=>(flip z.1,z.2)) (x:=(u,u.2)) hf
    have hh:b.e= -(b.l.gap ∘ fun z:Spot=>(flip z.1,z.2)):=by
      funext z;change _-_= -(_-_);rw [neg_sub];rfl
    rw [hh];exact hv.neg
  have h₁:b.a (u,u.2)<0:=by
    unfold a
    rw [b.r.scale_zero]
    exact mul_neg_of_pos_of_neg (Wheel.up_pos _) b.out.good.below
  have h₂:0<b.a (u,u.2)+b.g (u,u.2):=by
    change 0<March.rate u.2*b.r.scale (u,u.2)-March.rate u.2*b.l.scale (flip u,(flip u).2)
    rw [b.r.scale_zero,b.l.scale_zero,←mul_sub,loss_reverse]
    exact mul_pos (Wheel.up_pos _) b.expands
  obtain ⟨κ,hκ,h⟩:=exists_between (lt_min (neg_pos.mpr h₁) h₂)
  have ha' := h.trans_le (min_le_left ..)
  have hg' := h.trans_le (min_le_right ..)
  obtain ⟨N,h₁,h₂,h₃,h₄⟩:=((eventually_gt_atTop (-b.a (u,u.2))).and
    ((eventually_gt_atTop (b.g (u,u.2))).and
    ((eventually_gt_atTop (b.d (u,u.2))).and (eventually_gt_atTop (b.e (u,u.2)))))).exists
  refine ⟨κ,N,hκ,?_⟩
  filter_upwards [ha.neg.eventually_const_lt ha',(ha.add hg).eventually_const_lt hg',
    ha.eventually_const_lt (neg_lt.mp h₁),hg.eventually_lt_const h₂,hd.eventually_lt_const h₃,he.eventually_lt_const h₄]
      with z h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le,h₅.le,h₆.le⟩

theorem chord {V:Spot→Prop} (h:∀ᶠ z in 𝓝 (u,u.2),V z):
    ∀ᶠ w in 𝓝 (u,u.2.2),∀ x∈Icc (b.left w) (b.right w),V (w.1,x,w.2):=by
  have hc:ContinuousAt (fun z:Trace×ℝ=>(z.1.1,z.2,z.1.2)) ((u,u.2.2),u.2.1):=by fun_prop
  obtain ⟨S,hS,T,hT,h⟩:=mem_nhds_prod_iff.mp (hc.eventually h)
  obtain ⟨l,r,hr,hl⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨ha,hb⟩:=b.center.self_of_nhds
  filter_upwards [hS,b.analytic.1.continuousAt.eventually_const_lt (hr.1.trans_eq ha.symm),
    b.analytic.2.continuousAt.eventually_lt_const (hb.trans_lt hr.2)] with w hw ha hb x hx
  exact h (show (w,x)∈S ×ˢ T from ⟨hw,hl ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩⟩)

structure Values (κ N:ℝ) (w:Trace):Prop where
  left:AnalyticAt ℝ b.left w
  right:AnalyticAt ℝ b.right w
  apart:w.2<w.1.2.2 → b.left w<b.right w
  forward:b.r.Across w
  backward:b.l.Across (flip w.1,w.2)
  bounds:∀ x∈Icc (b.left w) (b.right w),b.Limits κ N (w.1,x,w.2)

structure Band (κ N:ℝ) (v:Site) (l:ℝ):Prop where
  pos:0<κ
  high:l<v.2.2
  eq:vel v.1 v.2=0
  center:b.left (v,v.2.2)=v.2.1 ∧ b.right (v,v.2.2)=v.2.1
  all:∀ y∈Icc l v.2.2,b.Values κ N (v,y)

theorem dress {z:ℝ} (hz:z<u.2.2):∃ κ N l,z<l ∧ l<u.2.2 ∧
    ∀ᶠ v in 𝓝 u,vel v.1 v.2=0 → b.Band κ N v l:=by
  obtain ⟨κ,N,hκ,h⟩:=b.bounds
  have hw:∀ᶠ w in 𝓝 (u,u.2.2),vel w.1.1 w.1.2=0 → b.Values κ N w:=by
    have ht:ContinuousAt (fun w:Trace=>(flip w.1,w.2)) (u,u.2.2):=
      (flip_smooth.continuous.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [b.analytic.1.eventually_analyticAt,b.analytic.2.eventually_analyticAt,
      b.width,b.r.wide,ht.eventually b.l.wide,b.chord h] with w h₁ h₂ h₃ h₄ h₅ h₆ he
    exact ⟨h₁,h₂,h₃,h₄ he,h₅ (by simp [flip,Node.neg_vel,he]),h₆⟩
  obtain ⟨S,hS,T,hT,h⟩:=mem_nhds_prod_iff.mp hw
  obtain ⟨j,r,hr,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨l,hl,hh⟩:=exists_between (max_lt hz hr.1)
  refine ⟨κ,N,l,(le_max_left ..).trans_lt hl,hh,?_⟩
  filter_upwards [hS,b.center,continuousAt_snd.snd.eventually_mem (Ioo_mem_nhds hh hr.2)] with v hv hc ha he
  refine ⟨hκ,ha.1,he,hc,fun y hy=>?_⟩
  exact h (show (v,y)∈S ×ˢ T from ⟨hv,ht ⟨((le_max_right ..).trans_lt hl).trans_le hy.1,hy.2.trans_lt ha.2⟩⟩) he
end Fan
end Chambers.Strand