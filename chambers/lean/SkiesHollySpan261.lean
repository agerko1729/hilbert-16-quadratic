import SkiesPoplarDoubles261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

open Chambers.Affine Chart Wheel
variable {z:ℝ}
structure Span (p:Params):Prop extends Index p where
  q:0<p.q
  C:p.C<0
  large:2<p.A
  alpha:0≤p.α
  gap:p.α<p.A*p.β
  opens:side p false
namespace Span
variable (h:Span p)
include h
theorem pos:0<p.A:=two_pos.trans h.large
theorem back:0<p.β:=pos_of_mul_pos_right (h.alpha.trans_lt h.gap) h.pos.le
theorem R_A:p.R p.A≤0:=by
  have hh:0*(1+p.A)≤ -p.R p.A:=(le_div_iff₀ (add_pos zero_lt_one h.pos)).mp h.alpha
  linarith only [hh]
theorem R_one:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.back
theorem range:p.saddleRange:=h.toIndex.range h.pos
theorem small:Definite.Small p:=⟨h.pos,h.q,h.k_pos,h.C,h.theta⟩
theorem contrast : 0<1+4*p.k*p.C := by
  have hv : 1+4*p.k*p.C=4*p.k*p.θ+p.t^2 := by
    have := h.k_pos
    have := h.bank
    unfold Params.θ Params.t
    generalize hx : 1+2*p.q=z at this ⊢
    field_simp
    rw [←hx]
    ring
  rw [hv]
  have := h.theta
  have := h.k_pos
  positivity
theorem sun:Sun p:=⟨h.pos,h.q,h.right,h.C,h.contrast⟩
omit h in
theorem build (h:Plot p m):Span p:=⟨h.a.toIndex,h.q,h.C,h.a.large,h.a.alpha,
  (h.a.top h.C).trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _ h.a.theta) h.a.pos),h.opens⟩
end Span
theorem unruled (h : Span p) (hq : 0<p.q) (hc : p.C<0)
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

theorem unbroken (v:Deck) (p:Params) (hf:v.fit p) (ha:Span p):v.L p≠0:=by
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

end Chambers.Skies.Median.Haven.Holly