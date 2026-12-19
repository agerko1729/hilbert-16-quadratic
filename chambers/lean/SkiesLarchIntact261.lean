import SkiesLarchBank261
/-! The ruled-line obstruction of SkiesMiddleArea261 on the weaker
height range of the opened opposite well. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

theorem unruled (h : Bank p) (hq : 0<p.q) (hc : p.C<0)
    (heθ:p.θ<0) (hg₀:0≤grade p) (r : Ruled (model p) z a) : False := by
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
  have hb:p.q*p.t<p.q:=mul_lt_of_lt_one_right hq (by linarith only [he,mul_pos hq h.tpos])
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
  have hg : 0<g := mul_pos h.pos h.tpos
  have ha : 0<a := by
    by_contra! hn
    have hv := pos_of_mul_pos_right h₁ (show 0≤g+z-a by linarith only [hg,hz,hn])
    unfold v g at hv
    unfold Params.k at hL
    linarith only [hv,hl,mul_nonpos_of_nonneg_of_nonpos hq.le hn,
      mul_lt_mul_of_pos_right hb h.pos,hL,hq]
  have hu:u=0:=by
    have hx:=h.toRest.flat
    rw [ratio p.A h.pos.ne',h.toRest.anchor] at hx
    have hy: -p.t-z*p.A-a<0:=by linarith only [h.tpos,mul_pos hz h.pos,ha]
    unfold u;linarith only [(mul_eq_zero.mp hx).resolve_left hy.ne]
  let w:=1-l-p.q*p.t
  have hw:0<w:=by unfold w l;linarith only [hs,he,h.tpos]
  have hi:p.k*p.θ=(p.q*p.t-l)*w:=by
    rw [show p.k*p.θ=p.k*p.C+p.q*(1+p.q)*p.t^2 by
      unfold Params.θ Params.t;have hk:=h.k_pos;have ht:=h.bank;field_simp]
    unfold w l
    unfold Params.k at *
    linear_combination - (1-p.q)*hr+p.q*p.t*he
  have hf:p.q*p.t-l<0:=neg_of_mul_neg_left (hi.symm.trans_lt (mul_neg_of_pos_of_neg h.k_pos heθ)) hw.le
  have hb:p.β=(p.q*p.t-l)*(g+z-a):=by
    unfold Params.β
    rw [div_eq_iff (add_pos zero_lt_one h.pos).ne',ratio (-1) (by norm_num),show p.xNull (-1)=g by rw [p.xNull_eq];unfold g;ring]
    unfold u at hu
    unfold g
    linear_combination (p.A*p.t+z-a)*hu
  have hv:0<(p.q*p.A-p.k)*(p.q*z+1-p.q*p.t)+(p.q+2*p.A*p.q+p.k*p.A)*w:=by
    have hd:=sub_pos.mpr (h.height heθ hg₀)
    have hn:0<p.q*z+1-p.q*p.t:=by linarith only [he,h.tpos,mul_pos hq hz]
    have hk:=h.k_pos
    have hh:=h.pos
    positivity
  rw [h.grade,score,hb] at hg₀
  have ho: (p.q*p.A-p.k)*(p.q*z+1-p.q*p.t)+(p.q+2*p.A*p.q+p.k*p.A)*w=
    p.q*((p.q*p.A-p.k)*(g+z-a)+(1+p.A)^2*w):=by
    unfold u at hu
    unfold w g
    linear_combination (p.q*p.A-p.k)*hu
  rw [ho] at hv
  linarith only [hg₀,mul_neg_of_neg_of_pos hf (pos_of_mul_pos_right hv hq.le),congrArg ((1+p.A)^2*·) hi]

theorem intact (v:Deck) (p:Params) (hf:v.fit p) (ha:Bank p) (hlt:p.θ<0) (hg:0≤grade p):v.L p≠0:=by
  intro he
  have hc:p.C<0:=by
    rw [←hf.2];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (zero_lt_one.trans v.k) (sub_neg.mpr v.narrow)) (sq_pos_of_ne_zero v.negative.ne)
  apply unruled ha (hf.1 ▸ v.tilt) hc hlt hg (z:=v.largePole) (a:=v.J p/v.T)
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

end Chambers.Skies.Median.Haven.Larch