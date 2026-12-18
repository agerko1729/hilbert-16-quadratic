import AscendPressNorth261

/-! Tangent data on the trace sheet. The margin
response is exactly the first focal numerator, and
at its zero the numerator response is governed by
the remaining distance to the septic endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky.Press (V)
variable {p : Params}

def room (p : Params) (a : ℝ) := 1+p.q-p.k*a
def offset (p : Params) := (2*p.q-1)*p.C/p.q
def red (p : Params) (a e : ℝ) := (p.C+(1+p.q)*p.t^2)*(1-a)-e
def power (p : Params) (a e : ℝ) := (p.q*a-p.k)*red p a e+p.k*(1+a)^2*p.θ
def grade (p : Params) := power p p.A p.e
def rise (p : Params) := p.q*p.direction.A*p.β+(p.q*p.A-p.k)*(-p.k*p.θ-p.β/(1+p.A))+
  2*p.k*(1+p.A)*p.direction.A*p.θ
def rate (p : Params) := (V p).2.2-grade p/(1+p.A)

theorem step (p : Params) : p.direction.A=room p p.A/(1+p.A) := by unfold room Params.direction;ring

theorem red_eq (h : Focused p) : red p p.A p.e=p.β := by
  unfold red
  rw [p.interpolate_e h.range.1 h.range.2.2.2,h.pole]
  ring
theorem grade_eq (h : Focused p) : grade p=score p := by rw [grade,power,red_eq h];rfl

theorem grade_neg (h : Focused p) : grade p<0 ↔ Hopf.first (model p) (vertex p)<0 := by
  rw [grade_eq h,←mul_lt_mul_iff_right₀ h.range.1,mul_zero,←h.first]
  exact ⟨fun hh => neg_of_mul_neg_right hh (pow_pos h.pos 3).le, mul_neg_of_pos_of_neg (pow_pos h.pos 3)⟩

theorem grade_zero (h : Focused p) : grade p=0 ↔ Hopf.first (model p) (vertex p)=0 := by
  rw [grade_eq h,←mul_eq_zero_iff_left h.range.1.ne',←h.first,mul_eq_zero_iff_left (pow_ne_zero _ h.pos.ne')]

theorem advance (h : LargerSide p) (hr : 0<room p p.A) : 0<p.direction.A := by
  rw [step]
  exact div_pos hr (add_pos zero_lt_one h.pos)

theorem slope_eq (h : LargerSide p) (hr : 0<room p p.A) :
    p.direction.e=p.direction.A*(-offset p-(p.e-offset p*(1-p.A))/room p p.A) := by
  have := h.pos
  have := h.left
  rw [step]
  unfold offset Params.direction
  field_simp
  unfold room Params.k;ring

theorem rate_eq (h : LargerSide p) (w : Focused p) :
    rate p= -(2*p.C*p.A+p.e)*p.direction.A-p.A*p.direction.e := by
  have := h.pos
  have := h.left
  have hk := sub_pos.mpr h.right
  simp only [rate,grade,power,red,V,Params.direction,FourCycles.Variation.b₀,FourCycles.Variation.lam,
    ←w.ceiling_eq,ceiling,Params.t,Params.θ,Params.k]
  field_simp;ring

theorem red_rate (h : LargerSide p) (w : Focused p) :
    -(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e= -p.k*p.θ-p.β/(1+p.A) := by
  have := h.pos
  have := h.left
  have hk := sub_pos.mpr h.right
  rw [←red_eq w]
  unfold red Params.direction Params.θ Params.k Params.t
  field_simp;ring

theorem rise_pos (h : LargerSide p) (w : Focused p) (he : grade p=0)
    (hs : Focused.strength p<5) : 0<rise p := by
  have hk : 0<p.k := sub_pos.mpr h.right
  have hz := w.low ((grade_zero w).mp he)
  unfold Focused.u at hz
  rw [div_lt_iff₀ (add_pos zero_lt_one h.pos)] at hz
  have hv : 0<p.q*p.A-p.k := by unfold Params.k;linarith only [hz]
  have hb : p.β= -p.k*(1+p.A)^2*p.θ/(p.q*p.A-p.k) := by
    rw [grade_eq w,score] at he
    apply (eq_div_iff hv.ne').mpr
    linarith only [he]
  have hh : rise p= (-p.k*p.θ)*(5-Focused.strength p)/(p.q*p.A-p.k) := by
    unfold rise
    rw [hb,step]
    have := h.pos
    field_simp
    unfold Focused.strength room Params.k
    ring
  rw [hh]
  exact div_pos (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hk) h.theta) (sub_pos.mpr hs)) hv

theorem Approach.room_pos {x : U} {v : Site} (h : Approach x v) : 0<room h.chart h.chart.A := by
  obtain ⟨_,hb⟩ := h.box
  unfold room Params.k
  linarith only [hb.right_bound]

end Chambers.Ascend.Shelf