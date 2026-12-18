import SctBendTangent261

/-! Tracking the secant coefficients through
    the inward angular tangent. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Knob
variable (x : Knob)
theorem t_diff : HasDerivAt (fun s=>(x.line s).t) x.dt 0 := by
  change HasDerivAt (fun s=>x.t+s*x.dt) _ _
  simpa using ((hasDerivAt_id' 0).mul_const x.dt).const_add x.t
theorem V_diff : HasDerivAt (fun s=>(x.line s).V) x.m.dv 0 := by
  change HasDerivAt (fun s=>x.V+s*x.m.dv) _ _
  simpa using ((hasDerivAt_id' 0).mul_const x.m.dv).const_add x.V

variable {x}
theorem area.A_diff (h : x.area) : HasDerivAt (fun s=>(x.line s).A) x.m.da 0 := by
  have ht:=(x.pair (zero_lt_one.trans h.common.1).ne').2
  change 3*x.t^2+2*x.D*x.t+(1+x.V)=0 at ht
  have he:=((x.t_diff.neg.mul (((x.t_diff.pow 2).sub_const 1).sub x.V_diff)).div_const 2)
  apply he.congr_deriv
  simp [origin]
  linear_combination x.dt*ht/2-x.t*h.direction/2+h.tangent

theorem area.D_diff (h : x.area) : HasDerivAt (fun s=>(x.line s).D) x.m.dd 0 := by
  have hh:=zero_lt_one.trans h.common.1
  have ht:=(x.pair hh.ne').2
  change 3*x.t^2+2*x.D*x.t+(1+x.V)=0 at ht
  have he:=((((((x.t_diff.pow 2).const_mul 3).add_const 1).add x.V_diff).neg).div
    (x.t_diff.const_mul 2) (by simp [origin,hh.ne']))
  apply he.congr_deriv
  simp only [origin,Pi.neg_apply,Pi.add_apply,Pi.pow_apply]
  apply (div_eq_iff (by positivity)).mpr
  linear_combination 2*x.dt*ht-2*x.t*h.direction

theorem area.r_diff (h : x.area) : HasDerivAt (fun s=>(x.line s).m.r) x.m.dr 0 := by
  have ht:=h.factors.2.1
  have hn : x.A+x.D≠0:=ht.1.ne
  have hd:=x.V_diff.neg.div (h.A_diff.add h.D_diff) (by simpa [origin] using hn)
  apply hd.congr_deriv
  simp only [origin,Pi.neg_apply,Pi.add_apply]
  change (-x.m.dv*(x.A+x.D)-(-x.V)*(x.m.da+x.m.dd))/(x.A+x.D)^2=x.m.dr
  have hv : x.V= -x.m.r*(x.A+x.D):=ht.v
  have he : x.m.dv= -x.m.dr*(x.A+x.D)-x.m.r*(x.m.da+x.m.dd):=ht.der
  rw [hv,he];field_simp;ring

theorem area.c_diff (h : x.area) : HasDerivAt (fun s=>(x.line s).m.c) x.m.dc 0 := by
  have hn : x.m.r-x.A≠0:=(sub_pos.mpr h.factors.2.1.2).ne'
  apply ((h.r_diff.sub h.A_diff).inv (by simpa [origin] using hn)).congr_deriv
  simp only [Pi.sub_apply,origin,Data.dc,Data.c,show x.m.A=x.A from rfl];field_simp;ring

theorem area.a_diff (h : x.area) : HasDerivAt (fun s=>(x.line s).m.a) x.m.d₁ 0 := by
  apply ((h.A_diff.add h.D_diff).neg.mul h.c_diff).congr_deriv
  simp [origin,Data.d₁,m];ring

theorem area.d_diff (h : x.area) : HasDerivAt (fun s=>(x.line s).m.d) x.m.d₄ 0 := by
  apply (h.c_diff.mul ((x.V_diff.sub_const 1).sub (h.A_diff.mul h.r_diff))).congr_deriv
  simp only [origin,Pi.sub_apply,Pi.mul_apply,Data.d₄,show x.m.A=x.A from rfl,show x.m.V=x.V from rfl]
  ring

theorem area.road (h : x.area) : ∃ y,HasDerivAt (fun s=>(x.line (-s)).P) (x.m.back y) 0 := by
  have hc : ContDiffAt ℝ 1 (fun s=>(x.line s).P) 0 :=
    (show ContDiffAt ℝ 1 P (x.line 0) by rw [origin];exact h.smooth).comp 0 x.cont_line.contDiffAt
  have hz : DifferentiableAt ℝ (fun s=>(x.line s).z) 0 := (hc.differentiableAt one_ne_zero).snd
  have hb : HasDerivAt (fun s=>(x.line s).m.a*(x.line s).m.r^2) x.m.d₂ 0 := by
    apply (h.a_diff.mul (h.r_diff.pow 2)).congr_deriv
    simp [origin,Data.d₂];ring
  have hh : HasDerivAt (fun s=>2*(x.line s).m.a*(x.line s).m.r) x.m.d₃ 0 := by
    apply ((h.a_diff.const_mul 2).mul h.r_diff).congr_deriv
    simp [origin,Data.d₃];ring
  let y:=deriv (fun s=>(x.line s).z) 0
  have ht : HasDerivAt (fun s=>(x.line s).P) (((x.m.d₁,x.m.d₂),(x.m.d₃,x.m.d₄)),y) 0 :=
    (((h.a_diff.prodMk hb).prodMk (hh.prodMk h.d_diff)).prodMk hz.hasDerivAt)
  refine ⟨-y,?_⟩
  apply (ht.scomp_of_eq 0 (hasDerivAt_neg 0) (by simp)).congr_deriv
  simp [Data.back]

theorem interior.ratio_drop (h : x.interior) (hf : 0<x.m.amp) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (x.line t).m.ratio<x.m.ratio := by
  have ha:=inside h
  have hn : x.D<0 := ha.common.2.2.2.trans (neg_neg_of_pos (zero_lt_one.trans h.1))
  have hd : HasDerivAt (fun t=>(x.line t).m.ratio) ((x.m.da*x.D-x.A*x.m.dd)/x.D^2) 0 := by
    apply (ha.A_diff.div ha.D_diff (by simpa [origin] using hn.ne)).congr_deriv
    rw [origin]
  filter_upwards [self_mem_nhdsWithin,hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds (h.signs hf).2.2)] with s hs he
  simp only [zero_add,smul_eq_mul,origin] at he
  exact sub_neg.mp (neg_of_mul_neg_right he (inv_pos.mpr hs).le)
end Chambers.Sct.Bend.Knob