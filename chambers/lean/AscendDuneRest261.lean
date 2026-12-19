import AscendDuneHalf261
import AscendBasinMark261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open FourCycles.Focus.General (mode D4_formula)
open Bautin (model)
variable {p : Params}

structure Rest (p : Params) : Prop extends Sun p where
  pole : p.α=0
  away : 0<p.β
  positive : 0<p.field.det (vertex p)

theorem Sun.k_pos (h : Sun p) : 0<p.k := sub_pos.mpr h.right
theorem Sun.bank (h : Sun p) : 0<1+2*p.q := by linarith only [h.left]
namespace Rest
variable (h : Rest p)
include h
theorem flat : p.R p.A=0 := by
  have he := h.pole
  unfold Params.α at he
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (add_pos zero_lt_one h.toSun.pos).ne')

theorem anchor : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.toSun.pos.ne']
theorem zero : p.field.eval (vertex p)=0 := by
  rw [vertex,←h.anchor,p.field_nullcline h.toSun.pos.ne',h.flat];rfl
theorem weak : p.field.trace (vertex p)=0 := by
  rw [(station h.toSun h.zero).2.2.2.2];simp [vertex,Params.h]
theorem ceiling : Ascend.ceiling p p.A p.e=p.j := by
  have he := (height_eq h.range).symm.trans h.flat
  exact (sub_eq_zero.mp he).symm

theorem freq_pos : 0<omega p := Real.sqrt_pos.mpr h.positive
theorem sq : (omega p)^2=(p.t-2*p.C*p.A-p.e)*p.A-p.t^2 := by
  rw [omega,FourCycles.Confinement.freq,Real.sq_sqrt h.positive.le]
  simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex]
  linear_combination p.t*(id_t h.range)

theorem oscillator : mode p.field (vertex p)=form p := by
  have ha := h.range.1.ne'
  have hw := h.freq_pos.ne'
  have he := id_t h.range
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
  rw [Hopf.first,model_field,h.oscillator,D4_formula]
  have hw := h.freq_pos.ne'
  have ht := h.range.2.2.2
  dsimp [form,Params.t]
  field_simp
  ring

theorem first : (omega p)^3*Hopf.first (model p) (vertex p) = p.A*score p := by
  have hw := h.freq_pos.ne'
  have hk : 1-p.q≠0 := h.k_pos.ne'
  have ht := h.range.2.2.2
  rw [show omega p ^ 3=omega p ^ 2*omega p by ring,mul_assoc,h.value]
  have he : omega p^2*((1+p.A)*(p.q+ratio₀ p)-1)=
    omega p^2*((1+p.A)*p.q-1)+(1+p.A)*(-p.k*p.t^2+p.t*p.A+p.C*p.A^2) := by
    unfold ratio₀;field_simp;ring
  rw [he,h.sq,p.interpolate_e h.range.1 ht,h.pole]
  dsimp [score,Params.θ,Params.k,Params.t]
  generalize hx : 1+2*p.q=t at ht ⊢
  field_simp
  rw [←hx]
  ring


theorem grade : Shelf.grade p=score p := by
  unfold Shelf.grade Shelf.power Shelf.red
  rw [p.interpolate_e h.range.1 h.bank.ne',h.pole]
  unfold score;ring

end Rest
end Chambers.Ascend.Dune
