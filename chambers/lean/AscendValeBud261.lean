import AscendValeFactor261
import AscendValePivotZero261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

open FourCycles.Focus.General (D4_formula)
structure Bud (p : Params) : Prop extends Index p where
  pos : 0<p.A
  pole : p.α=0
  positive : 0<p.field.det (vertex p)

namespace Bud
variable (h : Bud p)
include h

theorem range : p.saddleRange := h.toIndex.range h.pos
theorem flat : p.R p.A=0 := by
  have he := h.pole
  unfold Params.α at he
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (add_pos zero_lt_one h.pos).ne')

theorem anchor : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.pos.ne']
theorem zero : p.field.eval (vertex p)=0 := by
  rw [vertex,←h.anchor,p.field_nullcline h.pos.ne',h.flat];rfl

theorem weak : p.field.trace (vertex p)=0 := by
  rw [Params.mark_trace h.range (show 0<(vertex p).2 from h.pos) h.zero]
  simp [vertex,Params.h]
theorem trace' : ZeroTrace (field (model p)) (vertex p) := by
  apply Hopf.zeroTrace ((trace ..).symm.trans h.weak)
  rw [←field_det,model_field];exact h.positive
theorem freq_pos : 0<omega p := Real.sqrt_pos.mpr h.positive
theorem sq : (omega p)^2=(p.t-2*p.C*p.A-p.e)*p.A-p.t^2 := by
  rw [omega,FourCycles.Confinement.freq,Real.sq_sqrt h.positive.le]
  simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex]
  linear_combination p.t*(id_t h.range)

theorem oscillator : mode p.field (vertex p)=Ascend.form p := by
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
  simp [FourCycles.Focus.General.original,Params.field,Ascend.form,ratio₀,Params.k]
  repeat' constructor
  all_goals field_simp
  all_goals ring

theorem value : omega p*Hopf.first (model p) (vertex p)=(1+p.A)*(p.q+ratio₀ p)-1 := by
  rw [Hopf.first,model_field,h.oscillator,D4_formula]
  have hw := h.freq_pos.ne'
  have ht := h.range.2.2.2
  dsimp [Ascend.form,Params.t]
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


theorem base_jet (hz : D4 (mode (field (model p)) (vertex p))=0) : Shelf.grade p=0 := by
  have he := h.first
  rw [Hopf.first,hz,mul_zero,mul_zero,←h.grade] at he
  exact (mul_eq_zero.mp he.symm).resolve_left h.pos.ne'
end Bud

theorem bud_near (h : Mark p) (ha : Pin p (vertex p) a) :
    ∀ᶠ z in 𝓝 (code p),depth z=0 → Bud (form z) ∧ a z=vertex (form z) := by
  have hi := h.toArea.toIndex
  have ht := (vertex_good (v:=code p) h.bank).continuousAt
  have hv : ContinuousAt (fun z=>anchor (form z)) (code p) := (model_cont (v:=code p) hi).prodMk ht
  have hh := Zeros.det_continuous.continuousAt.comp hv
  filter_upwards [Index.stays (v:=code p) hi,continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds h.range.1),
    hh.eventually_mem (Ioi_mem_nhds (point_det h)),(continuousAt_id.prodMk ht).eventually ha.only] with z hi hp ht he hd
  have hw : Bud (form z) := by
    refine ⟨hi,hp,?_,?_⟩
    · rw [Params.α,height_eq (hi.range hp),←depth,hd];simp
    simpa [anchor,←field_det,model_field] using ht
  exact ⟨hw,he hw.zero⟩

end Chambers.Ascend.Basin.Vale
