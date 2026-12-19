import SkiesBirchCool261
/-! The ruled-line obstruction of SkiesMiddleArea261 on the weaker
height range of the opened opposite well. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Chart Wheel
variable {p : Params} {z a : ℝ}

theorem unruled (h : Cool p) (hq : 0<p.q) (hc : p.C<0)
    (r : Ruled (model p) z a) : False := by
  have hL:=h.lift
  have hs : 1<2*p.k*z := by simpa [model,Params.k] using r.large
  have hz : 0<z := pos_of_mul_pos_right (zero_lt_one.trans hs) (by linarith only [h.k_pos])
  have hr : p.k*z^2=z+p.C := by simpa [model,Params.k] using r.root
  let l := 1-p.k*z
  have hl : 0<l := by
    apply pos_of_mul_pos_left _ hz.le
    unfold l
    linarith only [hr,hc]
  have he : (1+2*p.q)*p.t=1 := mul_inv_cancel₀ h.bank.ne'
  have hb:p.q*p.t<p.q:=mul_lt_of_lt_one_right hq (by linarith only [he,mul_pos hq h.index.t_pos])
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
        congrArg (p.k * ·) hr,mul_pos h.k_pos h.angle]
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
    have ht := h.toRest.flat.le
    have han : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.pos.ne']
    rw [ratio p.A h.pos.ne',han] at ht
    unfold u;linarith only [ht]
  have h₁ : 0<(g+z-a)*v := by
    have ht := (div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
    have han : p.xNull (-1)=g := by rw [p.xNull_eq];unfold g;ring
    rw [ratio (-1) (by norm_num),han] at ht
    unfold v;linarith only [ht]
  have hg : 0<g := mul_pos h.pos h.index.t_pos
  have ha : 0<a := by
    by_contra! hn
    have hv := pos_of_mul_pos_right h₁ (show 0≤g+z-a by linarith only [hg,hz,hn])
    unfold v g at hv
    unfold Params.k at hL
    linarith only [hv,hl,mul_nonpos_of_nonneg_of_nonpos hq.le hn,
      mul_lt_mul_of_pos_right hb h.pos,hL,hq]
  have hu : 0≤u := le_of_not_gt fun hh=>not_lt_of_ge hA
    (mul_pos_of_neg_of_neg (by linarith only [h.index.t_pos,mul_pos hz h.pos,ha]) hh)
  have hv : 0<v := by
    unfold u at hu;unfold v g
    linarith only [hu,mul_lt_mul_of_pos_left hj (add_pos zero_lt_one h.pos)]
  have hm := pos_of_mul_pos_left h₁ hv.le
  have hN : 0<p.A*p.k-p.q := by linarith only [hL]
  have ht := mul_lt_mul_of_pos_left hj hN
  have hd := mul_lt_mul_of_pos_left hL h.index.t_pos
  have hr₁ := mul_pos (mul_pos hq h.k_pos) hm
  have hr₂ := mul_nonneg h.k_pos.le hu
  have hi := congrArg (p.k*p.A * ·) he
  unfold g at hr₁
  unfold u l at hr₂
  unfold l at ht
  unfold Params.k at hr₂ ht hd hr₁ hi
  linarith only [hr₁,hr₂,ht,hd,he,hi]

theorem area_offset (h : Cool p) (hq : 0<p.q) (hc : p.C<0)
    {f : Coeff} {M : Matrix2} {u : Plane} (ha : Pushes M u f (model p))
    (hr : Rect f) (hk : 1<f 3) : f 6≠0 := by
  intro hh
  obtain ⟨z,a,r⟩ := ruled (f:=model p) (by simp [model,Rect])
    h.toRest.toSun.g_pos (show p.q<1/2 by linarith only [h.low]) rfl ha hr hk hh
  exact unruled h hq hc r


theorem intact (v:Deck) (p:Params) (hf:v.fit p) (ha:Cool p):v.L p≠0:=by
  intro he
  have hc:p.C<0:=by
    rw [←hf.2];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans v.k) (sub_neg.mpr v.narrow)) (sq_pos_of_ne_zero v.negative.ne)
  apply unruled ha (hf.1 ▸ v.tilt) hc (z:=v.largePole) (a:=v.J p/v.T)
  let a:=v.J p/v.T
  let z:=v.largePole
  have hr:(1-p.q)*z^2=z+p.C:=by rw [←hf.1,←hf.2];exact v.pole_exact
  refine ⟨?_,hr,?_⟩
  · change 1<2*(1-p.q)*z;rw [←hf.1];exact v.pole_high
  have hg:=v.pole_c p
  rw [he,zero_div,hf.1] at hg
  change 0=p.j-z*(p.A/(1+2*p.q))+a*(1-p.A+p.q*a) at hg
  have ht:p.e+z*(1-p.A+p.q*a)+(1-(1-p.q)*z)*a=0:=by
    unfold z a
    rw [←hf.1,v.pole_a]
    unfold Deck.largePole
    field_simp [v.negative.ne]
    unfold Deck.B;ring
  intro x y
  change (vel (Chart.rect _ _ _ _ _ _ _) _).1-z*(vel (Chart.rect _ _ _ _ _ _ _) _).2=
    (x-z*y-a)*(p.q*x+(1-(1-p.q)*z)*y+(1-p.A)+p.q*a)
  rw [Chart.rect_vel]
  dsimp
  linear_combination -y^2*hr + y*ht - hg

end Chambers.Skies.Median.Haven.Birch