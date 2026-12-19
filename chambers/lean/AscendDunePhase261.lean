import AscendDuneRest261
import AscendPhase261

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
open FourCycles.Focus.General (slice phase D6_slice)
open Bautin (model)
open Focused (u v strength a b)
namespace Rest
variable {p : Params} (h : Rest p)
include h
theorem ub : 0<u p ∧ u p<1 := by
  have hp := h.range.1
  unfold u
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
theorem vb : 0<v p := by
  have hp := h.left
  unfold v Params.t
  exact div_pos (by positivity) h.freq_pos
theorem strengthU : strength p*u p=1+2*p.q := by
  have hp := h.range.1
  unfold strength u
  field_simp

variable (hz : Hopf.first (model p) (vertex p)=0)
include hz

theorem coeff : ratio₀ p=u p-p.q := by
  have hv := h.value
  rw [hz,mul_zero] at hv
  have ha := h.range.1
  unfold u
  field_simp
  linarith only [hv]

theorem sliced : Ascend.form p=slice (a p) (b p) (u p) (v p) (strength p) := by
  have ht := h.range.2.2.2
  have hw := h.freq_pos.ne'
  have ha := h.range.1
  simp only [form,h.coeff hz,FourCycles.Focus.General.slice,a,b,u,v,strength,Params.t]
  congr 1 <;> field_simp <;> ring

theorem phase_pos : 0<phase (a p) (b p) (u p) (v p) := by
  have ht := h.range.2.2.2
  have hw := h.freq_pos.ne'
  have ha := h.range.1
  have hk : 1-p.q≠0 := h.k_pos.ne'
  have he : phase (a p) (b p) (u p) (v p) =
      4*v p*(p.k*(u p)^2 - (1+p.q-2*u p)*(v p)^2) := by
    unfold phase a b strength u Params.k
    field_simp
    ring

  have hb := h.first
  rw [hz,mul_zero,eq_comm,mul_eq_zero] at hb
  have hb := hb.resolve_left ha.ne'
  have hi : 0<p.k*(p.β-(1+p.A)*p.θ)*p.A := by
    have hv : (1+p.A)*(p.k*(p.β-(1+p.A)*p.θ))=p.A*p.β := by
      unfold score Params.k at hb
      unfold Params.k;linear_combination -hb
    exact mul_pos (pos_of_mul_pos_right (hv.trans_gt (mul_pos ha h.away)) (by positivity)) ha
  have hv : (1+p.A)^2*omega p^2*(p.k*(u p)^2-(1+p.q-2*u p)*(v p)^2)=
      p.k*omega p^2-((1+p.q)*(1+p.A)^2-2*(1+p.A))*p.t^2 := by
    unfold u v;field_simp
  have hh : p.k*omega p^2-((1+p.q)*(1+p.A)^2-2*(1+p.A))*p.t^2 =
      p.k*(p.β-(1+p.A)*p.θ)*p.A := by
    rw [h.sq,p.interpolate_e ha ht,h.pole]
    dsimp [Params.k,Params.θ,Params.t]
    generalize hx : 1+2*p.q=t at ht ⊢
    field_simp
    rw [←hx];ring
  rw [he]
  exact mul_pos (mul_pos (by norm_num) h.vb)
    (pos_of_mul_pos_right ((hv.trans hh).trans_gt hi) (by positivity))

theorem second {s : ℝ} (hs : 0<(5-strength p)*s) : 0<Hopf.second (model p) (vertex p)*s := by
  rw [Hopf.second,model_field,h.oscillator,h.sliced hz,D6_slice]
  have hp : 0<strength p := mul_pos h.bank (add_pos zero_lt_one h.pos)
  linarith only [mul_pos (mul_pos hp hs) (h.phase_pos hz)]
end Rest
end Chambers.Ascend.Dune
