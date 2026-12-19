import CorkTools261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
def rad (a:Sheet):=r₀ a 0
def heightX (a:Sheet) (z:ℝ):=1+2*z+z^2*(1+a.Δ)
def sep (a:Sheet) (z:ℝ):=1+z*(1+a.Δ)
def rN (a:Sheet) (z:ℝ):=1+z*rad a
def front (a:Sheet) (z:ℝ):=(1+z*a.u)*(1+z*m a)
def gap (a:Sheet) (z:ℝ):=1-z^2*a.u*m a
def turnS (a:Sheet) (z:ℝ):=z/front a z-z*a.q/rN a z
def run (a:Sheet) (z:ℝ):=rN a z*gap a z/front a z
def tiltS (a:Sheet) (z:ℝ):=z*a.u*m a/gap a z
def kit (a:Sheet) (z:ℝ):Tool:=⟨z,(sep a z+heightX a z*tiltS a z)/run a z,heightX a z/run a z,tiltS a z,run a z⟩
def step (a:Sheet) (z:ℝ):=(kit a z).view a (rad a)
def duration (a:Sheet):=1/(-a.u)
def Ok (a:Sheet) (z:ℝ):=a.Side ∧ z∈Ico 0 (duration a)
variable {a:Sheet} {z:ℝ}
theorem proto (h:a.Side):1<rad a:=by unfold rad r₀;linarith only [mul_pos h.good.1.1 (bound h).2.2]
theorem dur (h:a.Side):0<duration a:=one_div_pos.mpr (neg_pos.mpr h.un)
theorem first (h:a.Side):step a 0=a:=by
  simp [step,kit,Tool.view,Tool.Q,Tool.N,Tool.shell,Tool.L,run,rN,front,gap,tiltS,sep,heightX]
  exact equal_make h
namespace Ok
variable (h:Ok a z)
include h
theorem west:0<1+z*a.u:=by
  have he: z*(-a.u)<1:=(lt_div_iff₀ (neg_pos.mpr h.1.un)).mp h.2.2
  linarith only [he]
theorem transfer:0<1+z*m a:=lt_of_lt_of_le h.west (by linarith only [mul_nonneg h.2.1 (sub_nonneg.mpr (bound h.1).1.le)])
theorem fp:0<front a z:=mul_pos h.west h.transfer
theorem fs:front a z≤1:=by
  unfold front
  linarith only [mul_nonpos_of_nonneg_of_nonpos h.2.1 (bound h.1).2.1.le,mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h.2.1 h.1.un.le) h.transfer.le]
theorem lift:front a z≤gap a z:=by
  unfold front gap
  linarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h.2.1 h.1.un.le) h.transfer.le,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h.2.1 (bound h.1).2.1.le) h.west.le]
theorem gp:0<gap a z:=h.fp.trans_le h.lift
theorem strength:1≤rN a z:=le_add_of_nonneg_right (mul_nonneg h.2.1 (one_pos.trans (proto h.1)).le)
theorem rp:0<rN a z:=one_pos.trans_le h.strength
theorem sprint:1≤run a z:=(le_div_iff₀ h.fp).mpr (mul_le_mul h.strength h.lift h.fp.le h.rp.le)
theorem jp:0<run a z:=one_pos.trans_le h.sprint
theorem tp:0≤tiltS a z:=div_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.2.1 h.1.un.le) (bound h.1).2.1.le) h.gp.le
theorem hp:0<heightX a z:=by unfold heightX;have hh:=h.2.1;have hd:=h.1.good.pos;positivity
theorem sp:0<sep a z:=by unfold sep;have hh:=h.2.1;have hd:=h.1.good.pos;positivity
theorem bp:0<(kit a z).B:=div_pos (add_pos_of_pos_of_nonneg h.sp (mul_nonneg h.hp.le h.tp)) h.jp
theorem cp:0<(kit a z).C:=div_pos h.hp h.jp
theorem liftQ:(kit a z).Q a (rad a)<1:=by
  apply (div_lt_one (mul_pos h.jp h.rp)).mpr
  have hp:=mul_lt_mul_of_pos_right h.1.good.1.2 h.fp
  change a.q*(1+z*a.u)*(1+z*m a)<_
  rw [mul_assoc]
  exact hp.trans_le (mul_le_mul h.sprint (h.fs.trans h.strength) h.fp.le h.jp.le)
theorem low (u v:ℝ) (hu:u<0) (hv:0<1+z*u) (hw:0<1+z*v) (he:u*v=a.u*m a):
    (kit a z).shell u<0:=by
  apply div_neg_of_neg_of_pos _ h.bp
  apply mul_neg_of_neg_of_pos _ h.cp
  change tiltS a z+u/(1+z*u)<0
  have hh:(tiltS a z+u/(1+z*u))*(gap a z*(1+z*u))=u*(1+z*v):=by
    unfold tiltS;field_simp [h.gp.ne']
    unfold gap;linear_combination -z*he
  exact neg_of_mul_neg_left (hh.trans_lt (mul_neg_of_neg_of_pos hu hw)) (mul_pos h.gp hv).le
end Ok
end Sheet.Bowing
end Chambers.Sct.Inlet
