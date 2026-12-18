import AscendBasinExcursion261

/-! The line through a passive zero bounds every
periodic orbit above the pole. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles
variable {p : Params} {v d : ℝ}

def W (p : Params) (v : ℝ) := p.xNull (-v)
def intercept (p : Params) (v d : ℝ) :=
  p.q*v*d^2+((2*p.q-1)*W p v+1-p.A)*d + W p v+p.e-p.C*v
def bearing (p : Params) (d : ℝ) := p.C+d-p.k*d^2

theorem W_val : W p v=p.A*p.t/v := by rw [W,p.xNull_eq];ring

theorem Area.pivot_pos (h : Area p) (hv : 0<v) : 0<W p v :=
  W_val.symm ▸ div_pos (mul_pos h.pos h.t_pos) hv

theorem motion_tip (hv : 0<v) (hz : p.R (-v)=0) {z : Plane}
    (he : z.1=W p v+d*(z.2+v)) :
    (p.field.eval z).1-d*(p.field.eval z).2=(z.2+v)*(bearing p d*z.2+intercept p v d) := by
  have h₀ := p.field_nullcline (neg_ne_zero.mpr hv.ne')
  rw [hz] at h₀
  change p.field.eval (W p v,-v)=_ at h₀
  rw [p.field_eval] at h₀ ⊢
  have hr := congrArg Prod.fst h₀
  have ht := congrArg Prod.snd h₀
  dsimp only [bearing,intercept,Params.k] at hr ht ⊢
  rw [he]
  linear_combination hr-d*ht

theorem Area.slant (h : Area p) (hv : 0<v) (hj : v<1) : p.e-p.C*v<0 := by
  have he := p.interpolate_e h.pos h.bank.ne'
  have hb := h.theta.trans h.back
  rcases le_or_gt 0 p.C with hc|hc
  · linarith only [h.force_end,mul_nonneg hc h.pos.le,mul_nonneg hc hv.le]
  have hm : 0<2*p.C+(1+p.q)*p.t^2 := by
    have hh : 2*p.C+(1+p.q)*p.t^2=2*p.θ+(1+p.q)*(1-3*p.q)*p.t^2/p.k := by
      have := h.bank.ne'
      have := h.k_pos.ne'
      unfold Params.θ Params.t
      field_simp
      unfold Params.k
      ring
    rw [hh]
    have := h.theta
    have := h.k_pos
    have hq : 0<1+p.q := by linarith only [h.low]
    have hr : 0<1-3*p.q := by linarith only [h.high]
    positivity
  linarith only [he,h.alpha,hb,mul_neg_of_pos_of_neg hm (show 1-p.A<0 by linarith only [h.large]),
    mul_neg_of_neg_of_pos hc (show 0<p.A-1-v by linarith only [h.large,hj])]

theorem Area.line (h : Area p) (hv : 0<v) (hj : v<1) : intercept p v (W p v)<0 := by
  have hq : p.q*(v+2)<1 := by
    linarith only [mul_lt_mul_of_pos_right h.high (show 0<v+2 by linarith),hj]
  unfold intercept
  linarith only [h.slant hv hj,mul_pos (sub_pos.mpr h.large) (h.pivot_pos hv),
    mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (W p v))]

theorem Area.limit_tip (h : Area p) (hv : 0<v) (hz : p.R (-v)=0) (hd : 0≤d)
    (hb : intercept p v d<0) (L : Loop p.field) (hy : ∀ t,0<(L.z t).2) (t : ℝ) :
    (L.z t).1≤W p v+d*((L.z t).2+v) := by
  let y := fun s => (L.z s).2
  let X := fun s => (L.z s).1-(W p v+d*(y s+v))
  have hu (s : ℝ) : HasDerivAt y (p.field.eval (L.z s)).2 s := (L.ode s).snd
  have ha (s : ℝ) : HasDerivAt (fun t => (L.z t).1) (p.field.eval (L.z s)).1 s := (L.ode s).fst
  have hr (s : ℝ) : HasDerivAt X ((p.field.eval (L.z s)).1-d*(p.field.eval (L.z s)).2) s :=
    (ha s).fun_sub ((((hu s).add_const v).const_mul d).const_add (W p v))
  apply sub_nonpos.mp
  apply tip_bound (X:=X) (y:=y) (a:=bearing p d) (fun s => (hr s).differentiableAt)
    (fun s => (hu s).differentiableAt) L.pos (fun s => congrArg Prod.snd (L.per s)) hb hy
  · intro s hs
    have hh : 0<(L.z s).1 := by
      dsimp only [X,y] at hs
      linarith only [hs,h.pivot_pos hv,mul_nonneg hd (add_pos (hy s) hv).le]
    rw [(hu s).deriv,p.field_eval]
    exact add_pos (mul_pos hh (hy s)) h.g_pos
  intro s hs
  refine ⟨_,add_pos (hy s) hv,?_⟩
  exact (hr s).deriv.trans (motion_tip hv hz (sub_eq_zero.mp hs))

end Chambers.Ascend.Basin
