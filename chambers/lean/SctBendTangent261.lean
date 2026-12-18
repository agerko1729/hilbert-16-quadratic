import SctBendScale261

/-! An inward tangent to the simultaneous
    collision surface decreases both coordinates
    and the absolute bend-to-drift ratio. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Knob
variable (x : Knob)

def dt:= -(x.m.dv+2*x.t*x.m.dd)/(6*x.t+2*x.D)
def line (s : ℝ) : Knob := (x.t+s*x.dt,x.V+s*x.m.dv)

theorem origin : x.line 0=x := by simp [line,t,V]
theorem cont_line : ContDiff ℝ 1 x.line := by unfold line;fun_prop
theorem ct : Continuous t:=continuous_fst
theorem cV : Continuous V:=continuous_snd
theorem cA : Continuous A:=by unfold A t V;fun_prop
theorem cD (h : x.t≠0) : ContinuousAt D x:=by unfold D t V at *;fun_prop (disch:=positivity)
theorem cτ (h : x.t≠0) : ContinuousAt (fun u:Knob=>u.m.τ) x:=by
  have :=x.cD h; have:=cV;have:=cA
  unfold m Data.τ;fun_prop

variable {x}

theorem inside (h : x.interior) : x.area:= ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
theorem interior.near (h : x.interior) : ∀ᶠ u in 𝓝 x,u.interior := by
  have hc : Continuous (fun x:Knob=>x.t^2-1-x.V):=by unfold t V;fun_prop
  have hd : Continuous (fun x:Knob=>2*x.V):=by unfold V;fun_prop
  filter_upwards [ct.continuousAt.eventually_const_lt h.1,hd.continuousAt.eventually_const_lt h.2.1,
    hc.continuousAt.eventually_const_lt (show 0<x.t^2-1-x.V by linarith only [h.2.2.1]),
    (x.cτ (zero_lt_one.trans h.1).ne').eventually_const_lt h.2.2.2] with u ha hb hc hd
  exact ⟨ha,hb,by linarith only [hc],hd⟩

theorem area.positive (h : x.area) : 0<6*x.t+2*x.D:=by
  have ht:=zero_lt_one.trans h.common.1
  have hs:=(x.pair ht.ne').2
  change 3*x.t^2+2*x.D*x.t+(1+x.V)=0 at hs
  apply pos_of_mul_pos_left _ ht.le
  linarith only [hs,h.2.2.1,pow_pos ht 2]

set_option maxHeartbeats 900000 in
theorem area.tangent (h : x.area) : x.m.dv*x.t=x.m.da-x.t^2*x.m.dd := by
  have he:=zero_lt_one.trans h.common.1
  have hg : x.D<0:=h.common.2.2.2.trans (neg_neg_of_pos he)
  unfold Data.dv Data.da Data.dd Data.amp Data.τ Data.M m η
  dsimp only
  field_simp [he.ne',hg.ne]
  unfold A D
  field_simp [he.ne']
  ring

theorem area.direction (h : x.area) : x.dt*(6*x.t+2*x.D)=-(x.m.dv+2*x.t*x.m.dd) :=
  div_mul_cancel₀ _ h.positive.ne'

theorem interior.signs (h : x.interior) (ha : 0<x.m.amp) :
    x.dt<0 ∧ x.m.dv<0 ∧ (x.m.da*x.D-x.A*x.m.dd)/x.D^2<0 := by
  have hv:=inside h
  have he:=zero_lt_one.trans h.1
  have hs : x.m.Fit x.z:=⟨hv.factors.2.1,hv.far h.2.2.1,ha,hv.weight⟩
  have hd:=hs.Dneg
  have hb:=hs.Aneg
  have hM : 0<x.m.M:=add_pos zero_lt_one hs.Vpos
  have hA : 0<x.m.da:=mul_pos (neg_pos.mpr hb)
    (by linarith only [hM,mul_pos_of_neg_of_neg hb hd,sq_nonneg x.m.A])
  have hD : 0<x.m.dd:=mul_pos (neg_pos.mpr hd) (add_pos_of_pos_of_nonneg hM (sq_nonneg _))
  have hU : 0<x.m.dv+2*x.t*x.m.dd:=by
    apply pos_of_mul_pos_left _ he.le
    linarith only [hv.tangent,hA,mul_pos (pow_pos he 2) hD]
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hU) hv.positive,
    add_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv.weight.1 hd) ha)
      (mul_neg_of_neg_of_pos hb h.2.2.2),?_⟩
  have he : x.m.da*x.D-x.A*x.m.dd= -2*x.m.A^2*x.m.D*(x.m.A+x.m.D) := by unfold Data.da Data.dd m;ring
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hb.ne)) hd) hs.1.1) (sq_pos_of_ne_zero hd.ne)

theorem area.smooth (h : x.area) : ContDiffAt ℝ 1 P x := by
  have ht : ContDiff ℝ 1 t:=contDiff_fst
  have hv : ContDiff ℝ 1 V:=contDiff_snd
  have ha : ContDiff ℝ 1 A:=by unfold A;fun_prop
  have hh:=zero_lt_one.trans h.common.1
  have hd : ContDiffAt ℝ 1 D x:=by unfold D;fun_prop (disch:=positivity)
  have hs:=h.factors.2.1
  have hr : ContDiffAt ℝ 1 (fun u:Knob=>u.m.r) x :=
    hv.contDiffAt.neg.div (ha.contDiffAt.add hd) hs.1.ne
  have hc : ContDiffAt ℝ 1 (fun u:Knob=>u.m.c) x := (hr.sub ha.contDiffAt).inv (sub_pos.mpr hs.2).ne'
  have hz : ContDiffAt ℝ 1 z x:=
    (contDiffAt_const.add (hr.mul ht.contDiffAt)).div (ht.contDiffAt.sub hr) (sub_pos.mpr h.factors.2.2).ne'
  have hp : ContDiffAt ℝ 1 (fun u:Knob=>u.m.a) x:=(ha.contDiffAt.add hd).neg.mul hc
  have hq : ContDiffAt ℝ 1 (fun u:Knob=>u.m.d) x:=hc.mul ((hv.contDiffAt.sub contDiffAt_const).sub (ha.contDiffAt.mul hr))
  exact (((hp.prodMk (hp.mul (hr.pow 2))).prodMk (((contDiffAt_const.mul hp).mul hr).prodMk hq)).prodMk hz)
end Chambers.Sct.Bend.Knob