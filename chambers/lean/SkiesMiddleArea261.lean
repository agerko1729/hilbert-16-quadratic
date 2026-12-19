import SkiesMiddleOffset261
import AscendBasinUnique261

/-! The two prescribed nullcline values of a secondary sink
chart exclude a line in the nodal direction. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Ascend
open Ascend.Basin (Area)
open Bautin (model)
open FourCycles (Params)
variable {p : Params} {z a : ℝ}

theorem unruled (h : Area p) (hq : 0<p.q) (hc : p.C<0)
    (r : Ruled (model p) z a) : False := by
  have hs : 1<2*p.k*z := by simpa [model,Params.k] using r.large
  have hz : 0<z := pos_of_mul_pos_right (zero_lt_one.trans hs) (by linarith only [h.k_pos])
  have hr : p.k*z^2=z+p.C := by simpa [model,Params.k] using r.root
  let l := 1-p.k*z
  have hl : 0<l := by
    apply pos_of_mul_pos_left _ hz.le
    unfold l
    linarith only [hr,hc]
  have he : (1+2*p.q)*p.t=1 := mul_inv_cancel₀ h.bank.ne'
  have hb : p.q*p.t<1/5 := by
    linarith only [he,mul_lt_mul_of_pos_right h.high h.t_pos]
  have hj : l<p.q*p.t := by
    have ht : 1+4*p.k*p.C=4*p.k*p.θ+p.t^2 := by
      have := h.k_pos
      have := h.bank
      unfold Params.θ Params.t
      generalize hx : 1+2*p.q=v at this ⊢
      field_simp;rw [←hx];ring
    have hh : p.t<2*p.k*z-1 := by
      by_contra! hn
      nlinarith only [mul_self_le_mul_self (sub_nonneg.mpr hs.le) hn,ht,
        congrArg (p.k * ·) hr,mul_pos h.k_pos h.theta]
    unfold l;linarith only [hh,he]
  have ratio (y : ℝ) (hy : y≠0) :
      p.R y=(p.xNull y-z*y-a)*(p.q*p.xNull y+l*y+(1-p.A)+p.q*a) := by
    have ht := r.velocity (p.xNull y) y
    rw [←evalu,p.field_nullcline hy] at ht
    simpa [model,l,Params.k] using ht
  let g := p.A*p.t
  let u := -p.q*p.t+l*p.A+1-p.A+p.q*a
  let v := p.q*g-l+1-p.A+p.q*a
  have hA : (-p.t-z*p.A-a)*u≤0 := by
    have ht := h.R_A
    have han : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.pos.ne']
    rw [ratio p.A h.pos.ne',han] at ht
    unfold u;linarith only [ht]
  have h₁ : 0<(g+z-a)*v := by
    have ht := h.R_one
    have han : p.xNull (-1)=g := by rw [p.xNull_eq];unfold g;ring
    rw [ratio (-1) (by norm_num),han] at ht
    unfold v;linarith only [ht]
  have hg : 0<g := mul_pos h.pos h.t_pos
  have ha : 0<a := by
    by_contra! hn
    have hv := pos_of_mul_pos_right h₁ (show 0≤g+z-a by linarith only [hg,hz,hn])
    unfold v g at hv
    linarith only [hv,hl,mul_nonpos_of_nonneg_of_nonpos hq.le hn,
      mul_lt_mul_of_pos_right hb h.pos,h.large]
  have hu : 0≤u := le_of_not_gt fun hh=>not_lt_of_ge hA
    (mul_pos_of_neg_of_neg (by linarith only [h.t_pos,mul_pos hz h.pos,ha]) hh)
  have hv : 0<v := by
    unfold u at hu;unfold v g
    linarith only [hu,mul_lt_mul_of_pos_left hj (add_pos zero_lt_one h.pos)]
  have hm := pos_of_mul_pos_left h₁ hv.le
  have hL : 1+p.q<p.A*p.k := by
    have := mul_lt_mul_of_pos_right h.large h.k_pos
    unfold Params.k at this ⊢
    linarith only [this,h.high]
  have hN : 0<p.A*p.k-p.q := by linarith only [hL]
  have ht := mul_lt_mul_of_pos_left hj hN
  have hd := mul_lt_mul_of_pos_left hL h.t_pos
  have hr₁ := mul_pos (mul_pos hq h.k_pos) hm
  have hr₂ := mul_nonneg h.k_pos.le hu
  have hi := congrArg (p.k*p.A * ·) he
  unfold g at hr₁
  unfold u l at hr₂
  unfold l at ht
  unfold Params.k at hr₂ ht hd hr₁ hi
  linarith only [hr₁,hr₂,ht,hd,he,hi]

theorem area_offset (h : Area p) (hq : 0<p.q) (hc : p.C<0)
    {f : Coeff} {M : Matrix2} {u : Plane} (ha : Pushes M u f (model p))
    (hr : Rect f) (hk : 1<f 3) : f 6≠0 := by
  intro hh
  obtain ⟨z,a,r⟩ := ruled (f:=model p) (by simp [model,Rect])
    h.g_pos (show p.q<1/2 by linarith only [h.high]) rfl ha hr hk hh
  exact unruled h hq hc r
end Chambers.Skies.Median