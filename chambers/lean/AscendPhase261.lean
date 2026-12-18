import AscendFocal261

/-! On the Lyapunov-zero locus the second coefficient vanishes
at the endpoint radius only. The third coefficient there is negative. -/
open Set
noncomputable section
namespace Chambers.Ascend.Focused
open FourCycles (Params)
open FourCycles.Focus.General (slice phase multiplier D6_slice D8_slice)
open Bautin (model)
variable {p : Params}
def u (p : Params) := 1/(1+p.A)
def v (p : Params) := p.t/omega p
def strength (p : Params) := (1+2*p.q)*(1+p.A)
def a (p : Params) := 2*p.q-1-u p
def b (p : Params) := (strength p-3)*v p
variable (h : Focused p)
include h

theorem ub : 0<u p ∧ u p<1 := by
  have hp := h.range.1
  unfold u
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
theorem vb : 0<v p := by
  have hp := h.q
  unfold v Params.t
  exact div_pos (by positivity) h.pos
theorem strengthU : strength p*u p=1+2*p.q := by
  have hp := h.range.1
  unfold strength u
  field_simp

variable (hz : Hopf.first (model p) (vertex p)=0)
include hz

theorem low : u p<p.q := by
  have he := h.first
  rw [hz,mul_zero,eq_comm,mul_eq_zero] at he
  have hx := he.resolve_left h.range.1.ne'
  have hk := h.k
  have hA := h.range.1
  have hv := mul_neg_of_pos_of_neg (show 0<p.k*(1+p.A)^2 by positivity) h.scale
  have ht : 0<p.q*p.A-p.k := by
    unfold score at hx
    exact pos_of_mul_pos_left (by linarith only [hv,hx]) h.amplitude.le
  unfold u
  rw [div_lt_iff₀ (by positivity)]
  unfold Params.k at ht
  linarith only [ht]

theorem coeff : ratio₀ p=u p-p.q := by
  have hv := h.value
  rw [hz,mul_zero] at hv
  have ha := h.range.1
  unfold u
  field_simp
  linarith only [hv]

theorem sliced : form p=slice (a p) (b p) (u p) (v p) (strength p) := by
  have ht := h.range.2.2.2
  have hw := h.pos.ne'
  have ha := h.range.1
  simp only [form,h.coeff hz,slice,a,b,u,v,strength,Params.t]
  congr 1 <;> field_simp <;> ring

theorem phase_pos : 0<phase (a p) (b p) (u p) (v p) := by
  have ht := h.range.2.2.2
  have hw := h.pos.ne'
  have ha := h.range.1
  have hk : 1-p.q≠0 := h.k.ne'
  have he : phase (a p) (b p) (u p) (v p) =
      4*v p*(p.k*(u p)^2 - (1+p.q-2*u p)*(v p)^2) := by
    unfold phase a b strength u Params.k
    field_simp
    ring
  have hh := h.coeff hz
  unfold ratio₀ at hh
  have hd : (p.q-u p)*omega p^2=p.k*p.t^2-p.t*p.A-p.C*p.A^2 := by
    rw [div_eq_iff (pow_ne_zero _ hw)] at hh
    linarith only [hh]
  have hv : ((p.q-u p)*omega p^2)*(p.k*(u p)^2-(1+p.q-2*u p)*(v p)^2)=
      -p.θ*p.k*(1-u p)^2 := by
    rw [mul_sub]
    nth_rewrite 1 [hd]
    dsimp [v,u,Params.θ,Params.k,Params.t]
    generalize hx : 1+2*p.q=t at ht ⊢
    field_simp
    rw [←hx]
    ring
  rw [he]
  refine mul_pos (mul_pos (by norm_num) h.vb) (pos_of_mul_pos_right ?_
    (mul_nonneg (sub_nonneg.mpr (h.low hz).le) (sq_nonneg (omega p))))
  rw [hv]
  exact mul_pos (mul_pos (neg_pos.mpr h.scale) h.k) (sq_pos_of_pos (sub_pos.mpr h.ub.2))

theorem second (hs : strength p<5) : 0<Hopf.second (model p) (vertex p) := by
  rw [Hopf.second,model_field,h.oscillator,h.sliced hz,D6_slice]
  have hq := h.q
  have ha := h.range.1
  have hc : 0<strength p := by unfold strength;positivity
  have hu := h.phase_pos hz
  positivity

theorem third (hs : strength p=5) :
    Hopf.second (model p) (vertex p)=0 ∧ Hopf.third (model p) (vertex p)<0 := by
  have he : multiplier (a p) (b p) (u p) (v p) 5=45*((a p)^2-4*(u p)^2) := by
    unfold multiplier b
    rw [hs]
    ring
  have hu := h.strengthU
  rw [hs] at hu
  have hv : a p<2*u p ∧ -2*u p<a p := by
    have hq : p.q<1 := sub_pos.mp h.k
    unfold a
    constructor <;> linarith only [hu,hq,h.low hz]
  have hn : (a p)^2-4*(u p)^2<0 := by
    nlinarith only [mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)]
  constructor
  · rw [Hopf.second,model_field,h.oscillator,h.sliced hz,D6_slice,hs]
    ring
  rw [Hopf.third,model_field,h.oscillator,h.sliced hz,D8_slice,hs,he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (h.phase_pos hz))
    (mul_neg_of_pos_of_neg (by norm_num) hn)) (by norm_num)

end Chambers.Ascend.Focused
