import CorkRock261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
variable {a b:Sheet}
def Box:Set Sheet:=(Ioo 0 1 ×ˢ Ioi 0) ×ˢ Ioi 0 ×ˢ Ioo (3/4) 1
def z (a:Sheet):= -1-a.q*(1-a.w)-a.q*a.v-a.u
def deck (a:Sheet):Sheet:=((a.q,z a-a.v),(z a,a.w))
theorem connected:IsPreconnected (deck '' Box):=by
  have hc:Continuous deck:=by unfold deck z q u v w;fun_prop
  exact ((isPreconnected_Ioo.prod isPreconnected_Ioi).prod (isPreconnected_Ioi.prod isPreconnected_Ioo)).image _ hc.continuousOn
theorem key (h:a.Side):(A a+a.v)*a.P=1+a.q*(1-a.w)+a.q*(a.v-a.u)+a.v:=by
  have he:=equal h
  unfold P B at *
  linear_combination he
theorem good (h:a∈Box):highWater (deck a):=by
  obtain ⟨⟨hq,hu⟩,hv,hw⟩:=h
  change a.q∈Ioo 0 1 at hq;change 0<a.u at hu
  change 0<a.v at hv;change a.w∈Ioo (3/4) 1 at hw
  have hz:z a<0:=by unfold z;linarith only [hu,mul_pos hq.1 hv,mul_pos hq.1 (sub_pos.mpr hw.2)]
  have hh:(deck a).Stair:=⟨sub_lt_self _ hv,hz,lt_trans (by norm_num : (0:ℝ)<3/4) hw.1,hw.2⟩
  have hk:(deck a).Side:=⟨hh.valid hq,hh.2⟩
  refine ⟨hk,neg_of_mul_neg_left ?_ hk.good.leading.le,hw.1⟩
  rw [key hk]
  change 1+a.q*(1-a.w)+a.q*(z a-(z a-a.v))+z a<0
  unfold z;linarith only [hu]
theorem inside (h:highWater a):a∈deck '' Box:=by
  let b:Sheet:=((a.q,-1-a.q*(1-a.w)-a.q*(a.v-a.u)-a.v),(a.v-a.u,a.w))
  have hb:0<b.u:=by
    have he:=mul_neg_of_neg_of_pos h.2.1 h.1.good.leading
    rw [key h.1] at he
    change 0< -1-a.q*(1-a.w)-a.q*(a.v-a.u)-a.v
    linarith only [he]
  refine ⟨b,⟨⟨h.1.good.1,hb⟩,sub_pos.mpr h.1.good.sorted.1,h.2.2,h.1.split.2.2⟩,?_⟩
  have hz:z b=a.v:=by unfold z b u v w q;dsimp;ring
  change ((a.q,z b-(a.v-a.u)),(z b,a.w))=a
  rw [hz,sub_sub_cancel];rfl
theorem aboard.up (h:aboard a) (hw:a.w≤x) (hx:x<1):aboard (a.level x):=by
  rcases hw.eq_or_lt with rfl|hw
  · exact h
  have hh:(a.level x).Stair:=⟨h.1.good.sorted.1,h.1.split.1,h.1.split.2.1.trans hw,hx⟩
  exact (show Rise a (a.level x) from ⟨h.1,⟨hh.valid h.1.good.1,hh.2⟩,rfl,rfl,rfl,hw⟩).stays h
theorem reached.high (h:reached f):∃a:Sheet,highWater a ∧ a.bears f:=by
  obtain ⟨a,ha,hk⟩:=h
  let y:ℝ:=max (7/8) a.w
  have hy:y<1:=max_lt (by norm_num) ha.1.split.2.2
  have hw:a.w≤y:=le_max_right _ _
  have hh:=ha.up hw hy
  have hc:Continuous a.level:=by unfold level;fun_prop
  refine ⟨a.level y,⟨hh.1,hh.2.1,lt_of_lt_of_le (by norm_num:(3/4:ℝ)<7/8) (le_max_left _ _)⟩,?_⟩
  apply bears.travel hk ((isPreconnected_Icc (a:=a.w) (b:=y)).image _ hc.continuousOn) _ ⟨_,left_mem_Icc.mpr hw,rfl⟩ ⟨_,right_mem_Icc.mpr hw,rfl⟩
  rintro _ ⟨c,hc,rfl⟩;exact (ha.up hc.1 (hc.2.trans_lt hy)).warm.ashore
theorem reached.join (h:reached f) (k:reached g):JoinedIn U f g:=by
  obtain ⟨a,ha,hh⟩:=h.high
  obtain ⟨b,hb,hk⟩:=k.high
  refine bears.join (bears.travel hh connected ?_ (inside ha) (inside hb)) hk hb.enter.warm.ashore
  rintro _ ⟨c,hc,rfl⟩;exact (good hc).enter.warm.ashore
end Sheet.Bow
end Chambers.Sct.Inlet
