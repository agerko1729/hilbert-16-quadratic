import StrandEdgeFlow261

/-! Inward pointing on the graph. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
namespace Stock
variable (h:Stock p B d u r N T Y) {y:ℝ}
include h
variable {w:Plane}
theorem down (hy:Y≤w.2) (hh:w.2≤T) (he:border p B r T w=0):flow p B r T w<0:=by
  have hz:=h.rules.low.trans_le hy
  have hb:=h.factor
  have hp:=h.Dpos
  have hw:w.1=fence p B r T w.2:=sub_eq_zero.mp he
  have ho:B*w.2*(D p/w.2)≤B*N:=by
    rw [mul_assoc,mul_div_cancel₀ _ hz.ne']
    gcongr;linarith only [h.high,h.top,hp]
  have hlo:=mul_le_mul_of_nonneg_left (mono h.Tp h.rules.index h.rules.low hy) hb.le
  have hhi:=mul_le_mul_of_nonneg_left ((mono h.Tp h.rules.index hz hh).trans_eq (roof h.Tp)) hb.le
  rw [←mul_div_assoc] at hhi
  have hf:=h.pressure hz hh (div_pos hp hz) ho rfl hlo hhi
  unfold flow
  rw [vertical hz.ne',div_mul_eq_mul_div,←mul_assoc,mul_right_comm _ w.2,mul_div_cancel_right₀ _ hz.ne',
    Params.field_eval]
  unfold speed
  dsimp only
  rw [hw,fence,mul_div_assoc 2]
  linarith only [hf]

theorem begin (hy:w.2=T) (hs:0≤speed p w):0<border p B r T w:=by
  rw [speed,hy] at hs
  have hb:2*D p/T≤1:=(div_le_one h.Tp).mpr (by linarith only [h.high,h.top,h.np,h.rules.high])
  have ht:=le_mul_of_one_le_left h.Tp.le h.Bbig.le
  rw [border,hy,fence,roof h.Tp]
  linarith only [ht,h.rules.high,h.rules.big,div_pos h.Dpos h.Tp,hb,hs]

theorem lead (hy:Y≤w.2) (hs:0≤border p B r T w):B*(K r T Y-w.2)≤speed p w:=by
  have hz:=h.rules.low.trans_le hy
  have hh:=mul_le_mul_of_nonneg_left (mono h.Tp h.rules.index h.rules.low hy) h.factor.le
  unfold border fence at hs
  unfold speed
  rw [mul_div_assoc]
  linarith only [hh,hs,div_pos h.Dpos hz]
end Stock
end Edge
end Chambers.Sct.Jump.Fade
