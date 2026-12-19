import SpringImpulse261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
def Family (p:Raw) (M N:ℝ):= (∃b:Params,LeastSide b ∧ M=b.A ∧ N= -1 ∧ p=Rock.neg b) ∨
    ∃b:DoubleParams,b.SmallRegion ∧ sides b M N ∧ p=Rock.pos b
namespace Family
variable (h:Family p M N)
include h
theorem law:Law p M N:=by
  rcases h with ⟨b,h,rfl,rfl,rfl⟩|⟨b,h,hk,rfl⟩
  · have ht:1+2*b.q≠0:=by linarith only [h.left]
    refine ⟨h.pos,one_ne_zero,?_,?_⟩ <;> dsimp [Rock.neg] <;> field_simp <;> ring
  have ht:1+2*b.q≠0:=by linarith only [h.hq]
  have hu:1<b.K:=h.hp.1
  rcases hk with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  all_goals
    refine ⟨by linarith only [hu],by change (-1:ℝ)≠0;norm_num,?_,?_⟩ <;>
    dsimp [Rock.pos,Ascend.rawOf,DoubleParams.chart] <;> field_simp <;> ring
theorem leading:p.q<0 ∧ 0<p.C ∧ 0<p.g:=by
  rcases h with ⟨b,h,rfl,rfl,rfl⟩|⟨b,h,hk,rfl⟩
  · have hv:=h.theta
    rw [Jetty.Dock.theta_eq] at hv
    exact ⟨h.right,(Jetty.Dock.lower_pos (by linarith only [h.left]) h.right).trans (sub_pos.mp hv),
      div_pos h.pos (by change 0<1+2*b.q;linarith only [h.left])⟩
  exact ⟨h.hQ,Rock.cpos h,div_pos (zero_lt_one.trans h.hp.1) (by change 0<1+2*b.q;linarith only [h.hq])⟩
theorem degree:leadingTag p.make= -2:=Corners.ChamberTag h.leading.1 h.leading.2.1 rfl rfl rfl
theorem apart:M≠N:=by
  rcases h with ⟨b,h,rfl,rfl,rfl⟩|⟨b,h,hk,rfl⟩
  · linarith only [h.pos]
  rcases hk with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact h.hp.1.ne
  exact h.hp.1.ne'
theorem middle {b:DoubleParams} (hb:b.SmallRegion) (hk:p=Rock.pos b) (he:vel p.make m=0)
    (hy:0<m.2) (ht:0<tr p.make m):m.2∈Ioo 1 b.K:=by
  subst p
  have hv:=weight hb.hp ((field_eval (Rock.pos b).make m).trans he) hy.ne'
  have hd:0< -b.A m.2/m.2:=ht.trans_eq ((field_trace ..).symm.trans hv)
  have ha:=neg_pos.mp ((div_pos_iff_of_pos_right hy).mp hd)
  rcases mul_neg_iff.mp ha with ha|ha
  · exact ⟨sub_pos.mp ha.1,sub_neg.mp ha.2⟩
  exact (hb.hp.1.not_gt ((sub_pos.mp ha.2).trans (sub_neg.mp ha.1))).elim
theorem safe (hm:Corners.Room p.make m) (hy:0<m.2) (ht:0<tr p.make m):Clear p M N:=by
  intro G hg z hz
  have he:=(field_eval ..).trans hm.zero
  have hs:=hm.surround hg
  have hh:=h
  rcases hh with ⟨b,ha,rfl,rfl,rfl⟩|⟨b,ha,hk,rfl⟩
  · have hv:=positive hg hs he hy hz
    exact ⟨hv,mul_pos (by linarith only [hv]) (by linarith only [ha.pos])⟩
  exact limits ha.hp hk (h.middle ha rfl hm.zero hy ht) hg hs he hz
end Family
end Chambers.Rock.Spring