import StrandTower261

/-! The coefficient surface and its equilibrium
    inequalities, including possible opposite contact. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
theorem proper (hw:Well (decode v)) (he:Excess v) (hk:Quint v):Proper v:=by
  obtain ⟨a,h⟩:=peak hw he
  have ht:=(focus h hk.1).2
  have hf:=(div_eq_iff ht.beta.ne').mp (sub_eq_zero.mp hk.2.1)
  have hh:=hw.bound.1.2.2.2
  rw [hf] at hh
  have hm:=pos_of_mul_pos_left hh ht.beta.le
  unfold Params.f at hm
  have ha:0<1-(decode v).p:=by
    rw [sub_pos,Params.p,div_lt_one (by linarith only [ht.pos])];linarith only []
  have hl:=sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right ht.kp).mp hm) ha.le)
  exact ⟨⟨ht.pos,hw.mode.2.2.1.ne',by linarith only [ht.lo],hw.bound.1.2.1,hw.mode.2.1,ht.beta,
    hk.1,hf.trans (mul_comm ..),hk.2.2,hl⟩,h.q,hw.opposite⟩

theorem ranges (h:Wall p) (hq:0<p.q):p.indefinite:=⟨h.apos,h.cp,hq,by linarith only [h.hi]⟩
theorem excess (h:Wall p):(1+p.A)*p.θ<p.β:=by
  have ha:=h.apos
  have hp:0<p.p:=by unfold Params.p;positivity
  have he:(1+p.A)*p.f p.p=(p.k-p.p)/p.k:=by
    unfold Params.f Params.p;field_simp;ring
  have ht:(1+p.A)*p.f p.p<1:=by rw [he,div_lt_one h.kpos];linarith only [hp]
  rw [h.cubic,mul_left_comm];exact mul_lt_of_lt_one_right h.bp ht
theorem bounds (h:Wall p) (hq:0<p.q):Bounds p:=
  ⟨⟨hq,h.hi,h.cp.ne',Saddle.theta_pos _ (ranges h hq)⟩,h.large,h.zero.ge,(excess h).le⟩
theorem Proper.well (h:Proper v):Well (decode v):=⟨ranges h.1 h.2.1,bounds h.1 h.2.1,h.2.2⟩
theorem Proper.excess (h:Proper v):Excess v:=Fade.excess h.1
theorem Proper.quint (h:Proper v):Quint v:=by
  refine ⟨h.1.zero,?_,h.1.star⟩
  unfold score;rw [h.1.cubic,mul_div_cancel_left₀ _ h.1.bp.ne',sub_self]
theorem Proper.peak (h:Proper v):∃a,Peak v a:=Jump.peak h.well h.excess
theorem Proper.domain (h:Proper v):Domain (axis v):=Fade.domain h.1 h.2.1
theorem Proper.general (h:Proper v):ChamberLoopMass.General (decode v):=by
  have hw:=h.well
  have he:=h.excess
  have ha:2<(decode v).A:=(above h.2.1 h.1.hi).trans h.domain.2.2.2.1
  exact ⟨hw.bound.1.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1,
    (mul_le_mul_of_nonneg_right (by linarith only [ha]) hw.bound.1.2.2.2.le).trans_lt he,he⟩
def Clean (v:Site):=Proper v ∧ Dry v ∧ ¬circuit (F v)
theorem Domain.proper (h:Domain z) (hd:Dry (tower z)):Proper (tower z):=
  ⟨h.wall,h.1,fun _ hy=>(other_positive (bounds h.wall h.1) hy
    (fun _ hy he=>(hy.not_gt (hd.high (ranges h.wall h.1) ((Ascend.evalu ..).symm.trans he))).elim)).le⟩
theorem dry_near (hw:(decode v).indefinite) (hd:Dry v):∀ᶠ w in 𝓝 v,Dry w:=by
  obtain ⟨r,_,hr⟩:=Zeros.uniform_bound (leading_of_good_infinity (infinite_good hw))
  have hc:Continuous (fun w:Coeff×Plane=>vel w.1 w.2):=by unfold vel hom;fun_prop
  have hb:∀ᶠ g in 𝓝 (F v),∀ x∈Metric.closedBall (0:Plane) r,vel g x=0 → 0<x.2:=by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    by_cases he:vel (F v) x=0
    · exact ((continuousAt_snd (p:=(F v,x))).snd.eventually_const_lt (hd.high hw he)).mono fun _ hh _=>hh
    exact (hc.continuousAt.eventually_ne he).mono fun _ hh hi=>(hh hi).elim
  filter_upwards [(works hw.2.2.1).eventually (hr.and hb)] with w hg y hy he
  have hm:vel (F w) ((decode w).xNull y,y)=0:=by
    change vel (Bautin.model (decode w)) _=0
    rw [←Ascend.evalu,Params.field_nullcline _ hy.ne,he];rfl
  exact hy.not_gt (hg.2 _ (hg.1 hm) hm)
theorem Clean.near (h:Clean v):∀ᶠ w in 𝓝 v,Dry w ∧ ¬circuit (F w):=by
  filter_upwards [dry_near h.1.well.mode h.2.1,h.1.well.no_circuit h.2.2] with w hh hf using ⟨hh,hf hh⟩
theorem clean_near (h:Clean (tower z)):∀ᶠ w in 𝓝 z,Clean (tower w):=by
  have hk:Domain z:=h.1.domain
  filter_upwards [hk.near,hk.smooth.continuousAt.eventually h.near] with w hw hh using ⟨hw.proper hh.1,hh⟩
end Chambers.Sct.Jump.Fade
