import CrowdCount261
import DuplexDirection261

/-! If a weak crowded mark had a neutral exterior orbit,
the calibrated columns give positive first variation along
a parabola tangent to the Hopf sheet on its sink side. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open FourCycles (Params)
open FourCycles.Variation (b₀ lam)
open Two (model Bay σ spec)
open Ascend (Focused vertex ceiling base gapD fit score Y bias)
open Ascend.Motion (col)
variable {p : Params} {x : ℝ}

theorem focus_neutral (h : Bay p) (u : Two.Neutral p) (ht : p.field.trace u.m=0)
    (hd : 0<p.field.det u.m) : Focused p := by
  open FourCycles in
  obtain ⟨hv,hα⟩ := Ascend.vertex_eq h.ascend u.zero u.high ht
  have hg := (Tests.sides h.range u.zero u.high u.back.1 u.holds).1
  obtain ⟨b,hb,hs⟩ := ChamberInputs.positive_one_profile h.range h.q h.k h.gap hg u.back u.slope.ge
  have hu : 1<b.cutoff := by
    unfold Positive.Profile.cutoff
    linarith only [div_pos (show 0<b.k from sub_pos.mpr b.q_lt) b.q_pos]
  have hS : 1<b.S := by nlinarith only [hs,hu]
  have hr : 0<p.R (-1) := by
    rw [(Two.levels hb).2]
    exact mul_pos (mul_pos b.u_pos (add_pos b.ρ_pos zero_lt_one)) (sub_pos.mpr hS)
  exact ⟨⟨h.range,h.q,h.k,hα,neg_pos.mp (hb.u_eq ▸ b.u_pos),div_pos hr (add_pos zero_lt_one h.A)⟩,hv ▸ hd⟩

theorem identity (h : Bay p) (hf : Focused p) : b₀ p+Port.residual p= -score p/(1+p.A) := by
  have ha := h.A.ne'
  have hb := (add_pos zero_lt_one h.A).ne'
  have hk : 1-p.q≠0 := h.k.ne'
  have ht := h.range.2.2.2
  unfold b₀ lam Port.residual Params.direction
  rw [←hf.ceiling_eq]
  unfold ceiling
  rw [p.interpolate_e h.A ht,hf.pole]
  dsimp [score,Params.θ,Params.k,Params.t]
  generalize hx : 1+2*p.q=t at ht ⊢
  field_simp
  rw [←hx]
  ring

def arc (p : Params) (u : ℝ) : Ascend.Base :=
  (p.A+u*p.direction.A,p.e+u*p.direction.e,
    ceiling p (p.A+u*p.direction.A) (p.e+u*p.direction.e)-u^2)
theorem start (hf : Focused p) : arc p 0=base p := by simp [arc,base,hf.ceiling_eq]

theorem speed (hr : p.R p.A=0) (x : ℝ) :
    HasDerivAt (fun u => (x,arc p u)) (Y p+Port.residual p • bias) 0 := by
  have da := ((hasDerivAt_id' (0:ℝ)).mul_const p.direction.A).const_add p.A
  have de := ((hasDerivAt_id' (0:ℝ)).mul_const p.direction.e).const_add p.e
  have dj := ((da.fun_mul ((da.const_mul p.C).fun_add de)).const_sub ((1+p.q)*p.t^2)).fun_sub
    ((hasDerivAt_id' (0:ℝ)).fun_pow 2)
  refine ((hasDerivAt_const 0 x).prodMk (da.prodMk (de.prodMk dj))).congr_deriv ?_
  ext <;> simp [Y,bias,Port.residual,hr] <;> ring

theorem push (h : Bay p) (hf : Focused p) (hn : Hopf.first (model p) (vertex p)<0)
    (hx : Two.Touch p (vertex p) x) {a : Ascend.Base → Plane} (he : a (base p)=vertex p)
    (hs : AnalyticAt ℝ a (base p)) :
    0<deriv (fun u => gapD p a (x,arc p u)) 0 := by
  have hD : AnalyticAt ℝ (gapD p a) (x,base p) :=
    (Ascend.regular_ray (Ascend.fit_reg p).contDiffAt.analyticAt hs
      (by simpa [he] using hx.1.ray) (by simpa [he] using hx.1.zero)).1
  have hr : p.R p.A=0 := by rw [Ascend.height_eq h.range,Ascend.height,base,hf.ceiling_eq,sub_self]
  have hh := (hD.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (speed hr x) (by rw [start hf])).deriv
  have ht : score p<0 := neg_of_mul_neg_right (hf.first ▸ mul_neg_of_pos_of_neg (pow_pos hf.pos 3) hn) h.A.le
  change 0<deriv (gapD p a ∘ (fun u => (x,arc p u))) 0
  rw [hh,map_add,map_smul,smul_eq_mul]
  change 0<col _ _ _ + Port.residual p*col _ _ _
  rw [Port.Ratio.effect h hr he hs hx,←add_mul,identity h hf]
  exact mul_pos (div_pos (neg_pos.mpr ht) (add_pos zero_lt_one h.A)) (Port.Ratio.bias h he hs hx)
end Chambers.Fence.Crowd
