import AscendValePace261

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

open ChamberWeakBound (label X)
def curve (p : Params) (x : ℝ) := (x-p.q)^2*(p.k-2*x)^3
def brink (p : Params) := p.θ/((-p.q)*Real.sqrt p.k)

theorem curve_D (p : Params) (x : ℝ) :
    HasDerivAt (curve p) (2*(x-p.q)*(p.k-2*x)^2*(1+2*p.q-5*x)) x := by
  have hi := hasDerivAt_id' x
  apply (((hi.sub_const p.q).pow 2).fun_mul (((hi.const_mul 2).const_sub p.k).pow 3)).congr_deriv
  simp only [Pi.pow_apply,Params.k]
  ring

theorem curve_up (h : Mark p) (hq : p.q<0) : curve p 0<curve p (1+p.A)⁻¹ := by
  have hb := h.bank
  have ha := add_pos zero_lt_one h.toArea.pos
  have hu : (1+p.A)⁻¹≤(1+2*p.q)/5 := by
    rw [←one_div,div_le_div_iff₀ ha (by norm_num)]
    simpa only [one_mul,Focused.strength] using h.strength
  have hm : StrictMonoOn (curve p) (Icc 0 ((1+2*p.q)/5)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x _ => (curve_D p x).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rw [(curve_D p x).deriv]
    have h₁ := hq.trans hx.1
    have h₂ : 0<p.k-2*x := by unfold Params.k;linarith only [hq,hx.2]
    have h₃ : 0<1+2*p.q-5*x := by linarith only [hx.2]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h₁)) (sq_pos_of_pos h₂)) h₃
  exact hm ⟨le_rfl,by positivity⟩ ⟨(inv_pos.mpr ha).le,hu⟩ (inv_pos.mpr ha)

theorem label_pos (h : Mark p) : 0<label p := by
  have ha := h.toArea.pos
  have hb := h.theta.trans h.toArea.back
  have hx := X_pos h.toArea
  unfold label;positivity

theorem strict_brink (h : Mark p) (hq : p.q<0) : label p<brink p := by
  have hb := h.theta.trans h.toArea.back
  have hk := h.k_pos
  have ha := add_pos zero_lt_one h.toArea.pos
  have hx := X_pos h.toArea
  have ht := h.theta
  have hi := neg_pos.mpr hq
  have hq' := hq.ne
  have h₀ : 0<curve p 0 := by simp [curve];positivity
  have he : brink p^2*curve p 0=(p.k*p.θ)^2 := by
    unfold brink curve
    rw [div_pow,mul_pow,Real.sq_sqrt hk.le]
    field_simp;ring
  have hu : label p^2*curve p (1+p.A)⁻¹=(p.k*(p.β*p.f p.p))^2 := by
    rw [←value h]
    unfold tag curve Params.f Params.p
    rw [exchange h]
    field_simp
    unfold X Params.k;ring
  have hw : 0≤p.f p.p := by
    have : p.f p.p=(p.k-p.q*p.A)/(p.k*(1+p.A)^2) := by
      unfold Params.f Params.p;field_simp;unfold Params.k;ring
    rw [this]
    exact (div_pos (sub_pos.mpr ((mul_neg_of_neg_of_pos hq h.toArea.pos).trans hk))
      (mul_pos hk (sq_pos_of_pos ha))).le
  apply (sq_lt_sq₀ (label_pos h).le (show 0≤brink p by unfold brink;positivity)).mp
  apply lt_of_mul_lt_mul_right _ h₀.le
  calc
    _ < label p^2*curve p (1+p.A)⁻¹ := mul_lt_mul_of_pos_left (curve_up h hq) (sq_pos_of_pos (label_pos h))
    _ ≤ brink p^2*curve p 0 := by rw [he,hu];gcongr;exact h.cut

end Chambers.Ascend.Basin.Vale
