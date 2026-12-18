import ReedRotor261
import AscendBasinCenter261

/-! Focal formula for the indefinite chart,
    adapted from AscendFocal261. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
namespace Mark
open Focus.General (mode Quad D4_formula)
open Bautin (model)
open Ascend (form omega vertex ratio₀)
variable {p:Params} (h:Focus.Weak p)
include h
theorem q2:1+2*p.q≠0:=by linarith only [h.lo]
theorem one:(1+2*p.q)*p.t=1:=mul_inv_cancel₀ (q2 h)
theorem rate : 0<omega p := Real.sqrt_pos.mpr h.det
theorem sq : (omega p)^2=(p.t-2*p.C*p.A-p.e)*p.A-p.t^2 := by
  rw [omega,FourCycles.Confinement.freq,Real.sq_sqrt (show 0≤p.field.det (vertex p) from h.det.le)]
  simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex]
  linear_combination p.t*(one h)

theorem oscillator : mode p.field (vertex p)=form p := by
  have ha := h.pos.ne'
  have hw := (rate h).ne'
  have he := one h
  have hr : FourCycles.Focus.General.R p.field (vertex p)= -p.t/p.A := by
    simp [FourCycles.Focus.General.R,FourCycles.Poly.dx,Params.field,vertex]
    congr 1
    linarith only [he]
  have hk : FourCycles.Focus.General.K p.field (vertex p)=omega p/p.A := by
    unfold FourCycles.Focus.General.K omega
    simp [FourCycles.Poly.dx,Params.field,vertex]
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hr,hk]
  simp [FourCycles.Focus.General.original,Params.field,form,ratio₀,Params.k]
  repeat' constructor
  all_goals field_simp
  all_goals ring

theorem value : omega p*Hopf.first (model p) (vertex p)=(1+p.A)*(p.q+ratio₀ p)-1 := by
  rw [Hopf.first,Ascend.model_field,oscillator h,D4_formula]
  have hw := (rate h).ne'
  have ht := (q2 h)
  dsimp [form,Params.t]
  field_simp
  ring

theorem first : (omega p)^3*Hopf.first (model p) (vertex p) = p.A*Ascend.score p := by
  have hw := (rate h).ne'
  have hk : 1-p.q≠0 := h.kp.ne'
  have ht := (q2 h)
  rw [show omega p ^ 3=omega p ^ 2*omega p by ring,mul_assoc,value h]
  have he : omega p^2*((1+p.A)*(p.q+ratio₀ p)-1)=
    omega p^2*((1+p.A)*p.q-1)+(1+p.A)*(-p.k*p.t^2+p.t*p.A+p.C*p.A^2) := by
    unfold ratio₀;field_simp;ring
  rw [he,sq h,p.interpolate_e h.pos ht,h.zero]
  dsimp [Ascend.score,Params.θ,Params.k,Params.t]
  generalize hx : 1+2*p.q=t at ht ⊢
  field_simp
  rw [←hx]
  ring


theorem label: (omega p)^3*Hopf.first (model p) (vertex p)=
    p.A*(p.k*(1+p.A)^2*p.β)*Fade.score p:=by
  rw [first h]
  have hb:=h.beta.ne'
  have hk:=h.kp.ne'
  have ha:1+p.A≠0:=by linarith only [h.pos]
  unfold Fade.score Params.f Params.p Ascend.score
  field_simp
  unfold Params.k
  ring
end Mark

open Ascend.Basin.Turn (central)
theorem centered_first (p:Params) (m:Plane):Hopf.first (central p m) 0=Hopf.first (Bautin.model p) m:=by
  have hx:(field (central p m)).X.dx 0=p.field.X.dx m:=by simp [central,field,Params.field,Poly.dx];ring
  have hy:(field (central p m)).Y.dx 0=p.field.Y.dx m:=by simp [central,field,Params.field,Poly.dx]
  have hd:(field (central p m)).det 0=p.field.det m:=by
    rw [Field.det,Field.det,hx,hy];simp [central,field,Params.field,Poly.dx,Poly.dy]
  have he:Focus.General.original (field (central p m))=Focus.General.original p.field:=by rfl
  simp only [Hopf.first,Ascend.model_field,Focus.General.mode,Focus.General.poly,Focus.General.frame,
    Focus.General.back,Focus.General.R,Focus.General.K,freq,hx,hy,hd,he]
end Chambers.Sct.Jump.Reed
