import AscendZeros261
import Hopf261
import FocusSeptic261
import FourCycles.StableEndpoint

/-! Focal quantities on the zero-trace sheet of the one-direction
chart, in the normalization used in the ambient unfolding. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Focus.General (mode Quad D4_formula)
open Bautin (model)

def vertex (p : Params) : Plane := (-p.t,p.A)
def omega (p : Params) := FourCycles.Confinement.freq p.field (vertex p)
def ratio₀ (p : Params) := ( -p.k*p.t^2+p.t*p.A+p.C*p.A^2) / (omega p)^2
def form (p : Params) : Quad :=
  ⟨p.q,(p.A+(2*p.q-1)*p.t)/(omega p),ratio₀ p,0,1,p.t/(omega p)⟩
def score (p : Params) := (p.q*p.A-p.k)*p.β+p.k*(1+p.A)^2*p.θ
variable {p : Params}

theorem id_t (h : p.saddleRange) : (1+2*p.q)*p.t=1 := mul_inv_cancel₀ h.2.2.2
theorem vertex_eq (h : OneSide p) {m : Plane} (he : p.field.eval m=0) (hy : 0<m.2)
    (ht : p.field.trace m=0) : m=vertex p ∧ p.α=0 := by
  obtain ⟨_,hx,hr,_,he'⟩ := zero_form h he
  rw [he',Params.h,div_eq_zero_iff] at ht
  have hu : m.2=p.A := sub_eq_zero.mp ((mul_eq_zero.mp (ht.resolve_right hy.ne')).resolve_right (by linarith))
  rw [hu] at hr hx
  refine ⟨Prod.ext ?_ hu,by simp [Params.α,hr]⟩
  rw [hx,p.xNull_eq]
  change _= -p.t
  field_simp [h.pos.ne']

structure Focused (p : Params) : Prop extends FourCycles.One.RegularEnd p where
  positive : 0<p.field.det (vertex p)

namespace Focused
variable (h : Focused p)
include h

theorem pos : 0<omega p := Real.sqrt_pos.mpr h.positive
theorem sq : (omega p)^2=(p.t-2*p.C*p.A-p.e)*p.A-p.t^2 := by
  rw [omega,FourCycles.Confinement.freq,Real.sq_sqrt h.positive.le]
  simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex]
  linear_combination p.t*(id_t h.range)

theorem oscillator : mode p.field (vertex p)=form p := by
  have ha := h.range.1.ne'
  have hw := h.pos.ne'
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
  have hw := h.pos.ne'
  have ht := h.range.2.2.2
  dsimp [form,Params.t]
  field_simp
  ring

theorem first : (omega p)^3*Hopf.first (model p) (vertex p) = p.A*score p := by
  have hw := h.pos.ne'
  have hk : 1-p.q≠0 := h.k.ne'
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

end Focused
end Chambers.Ascend
