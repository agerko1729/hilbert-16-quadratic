import AscendBasinMark261

/-! On the Lyapunov-zero locus the second coefficient vanishes
at the endpoint radius only. The third coefficient is positive in all sink charts. -/
open Set
noncomputable section
namespace Chambers.Ascend.Basin.Mark
open FourCycles (Params)
open FourCycles.Focus.General (slice phase multiplier D6_slice D8_slice)
open Bautin (model)
variable {p : Params}
open Focused (u v a b strength)
variable (h : Mark p)
include h

theorem ub : 0<u p ∧ u p<1 := by
  have hp := h.range.1
  unfold u
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
theorem vb : 0<v p := by
  exact div_pos h.t_pos h.freq_pos
theorem strengthU : strength p*u p=1+2*p.q := by
  have hp := h.range.1
  unfold strength u
  field_simp

variable (hz : Hopf.first (model p) (vertex p)=0)
include hz

theorem below : p.q<u p := by
  have he := h.first
  rw [hz,mul_zero,eq_comm,mul_eq_zero] at he
  have hx := he.resolve_left h.range.1.ne'
  have hk := h.k_pos
  have hA := h.range.1
  have hv := mul_pos (show 0<p.k*(1+p.A)^2 by positivity) h.theta
  have ht : p.q*p.A-p.k<0 := by
    unfold score at hx
    exact neg_of_mul_neg_left (by linarith only [hv,hx]) (h.theta.trans h.back).le
  unfold u
  rw [lt_div_iff₀ (by positivity)]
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
  have hw := h.freq_pos.ne'
  have ha := h.range.1
  simp only [form,h.coeff hz,slice,a,b,u,v,strength,Params.t]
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
  refine mul_pos (mul_pos (by norm_num) h.vb) (pos_of_mul_neg_right ?_
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.below hz).le) (sq_nonneg (omega p))))
  rw [hv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.theta) h.k_pos) (sq_pos_of_pos (sub_pos.mpr h.ub.2))

theorem second (hs : 5<strength p) : Hopf.second (model p) (vertex p)<0 := by
  rw [Hopf.second,model_field,h.oscillator,h.sliced hz,D6_slice]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith only [hs]) (sub_neg.mpr hs)) (h.phase_pos hz)) (by norm_num)

theorem third (hs : strength p=5) :
    Hopf.second (model p) (vertex p)=0 ∧ 0<Hopf.third (model p) (vertex p) := by
  have he : multiplier (a p) (b p) (u p) (v p) 5=45*((a p)^2-4*(u p)^2) := by
    unfold multiplier b
    rw [hs]
    ring
  have hu := h.strengthU
  rw [hs] at hu
  have hv : a p< -(2*u p) := by unfold a;linarith only [hu,h.below hz]
  have hn : 0<(a p)^2-4*(u p)^2 := by
    nlinarith only [mul_neg_of_pos_of_neg h.ub.1 (sub_neg.mpr hv),sq_nonneg (a p+2*u p)]
  constructor
  · rw [Hopf.second,model_field,h.oscillator,h.sliced hz,D6_slice,hs]
    ring
  rw [Hopf.third,model_field,h.oscillator,h.sliced hz,D8_slice,hs,he]
  have := h.phase_pos hz
  positivity

end Chambers.Ascend.Basin.Mark