import AscendBasinBorder261

/-! Oscillator normal form at a limiting sink
mark, including negative index. -/
open Set
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open FourCycles.Focus.General (mode D4_formula)
open Bautin (model)
variable {p : Params}
structure Mark (p : Params) : Prop extends Area p where
  pole : p.α=0

namespace Mark
variable (h : Mark p)
include h

theorem flat : p.R p.A=0 := by
  have he := h.pole
  unfold Params.α at he
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (add_pos zero_lt_one h.toArea.pos).ne')

theorem anchor : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.toArea.pos.ne']
theorem zero : p.field.eval (vertex p)=0 := by
  rw [vertex,←h.anchor,p.field_nullcline h.toArea.pos.ne',h.flat];rfl
theorem weak : p.field.trace (vertex p)=0 := by
  rw [(axis_zero h.toArea h.zero).2.2.2.2];simp [vertex,Params.h]
theorem positive : 0<p.field.det (vertex p) := by
  rw [(axis_zero h.toArea h.zero).2.2.2.1]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.toArea.pos) h.toArea.end_slope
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

theorem nonneg : 0≤Hopf.first (model p) (vertex p) := by
  have hh := h.cut
  have ht : 0<1+p.A := add_pos zero_lt_one h.range.1
  have hk := h.k_pos
  have hv : p.f p.p=(p.k-p.q*p.A)/(p.k*(1+p.A)^2) := by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  rw [hv,←mul_div_assoc,div_le_iff₀ (mul_pos hk (sq_pos_of_pos ht))] at hh
  have hu : 0≤score p := by unfold score;linarith only [hh]
  exact nonneg_of_mul_nonneg_right (h.first.symm ▸ mul_nonneg h.range.1.le hu) (pow_pos h.freq_pos _)

end Mark
end Chambers.Ascend.Basin