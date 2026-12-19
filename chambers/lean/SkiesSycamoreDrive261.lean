import SkiesSycamoreBill261
import SkiesCypressThrust261
import SkiesSycamoreTip261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open ChamberWeakBound (X)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

open Birch (slide damping)
open FourCycles.Confinement (c₁ c₂)
open Yew (pull)
theorem depth_D {a:ℝ→Base} {r:ℝ→ℝ} {j:Base} {b:ℝ} (hd:HasDerivAt a j 0) (hr:HasDerivAt r b 0)
    (ha:a 0=base p) (hx:r 0=y):
    HasDerivAt (fun t=>well (fit p (a t)) (r t)) (Basin.speed p y j+velocity p y*b) 0:=by
  have A:HasDerivAt (fun t=>(a t).1) j.1 0:=hd.fst
  have E:HasDerivAt (fun t=>(a t).2.1) j.2.1 0:=hd.snd.fst
  have J:HasDerivAt (fun t=>(a t).2.2) j.2.2 0:=hd.snd.snd
  have hh:=((((hr.fun_pow 4).const_mul p.C).fun_sub (E.fun_mul (hr.fun_pow 3))).fun_add
    ((J.fun_sub (A.mul_const p.t)).fun_mul (hr.fun_pow 2)))
  apply ((hh.fun_sub ((((A.sub_const 1).fun_mul A).mul_const p.t).fun_mul hr)).fun_add
    (((A.fun_pow 2).const_mul p.q).mul_const (p.t^2))).congr_deriv
  simp [Basin.speed,velocity,c₁,ha,hx,base];ring
theorem V₁ (p:Params):(V p).1= -X p/(1+p.A):=by
  have he:=Vale.wind_A p 0
  change -(V p).1=_ at he
  rw [neg_div,neg_eq_iff_eq_neg.mp he]
theorem inward (h:Area p) (hq:0<p.q) (hy:y∈Ioo (0:ℝ) 1):0<bend p y+6*p.k/(1+p.A):=by
  have ha:=h.pos
  have hY:=hy.1
  have hs:0<slide p y:=div_pos (mul_pos hy.1 (sub_pos.mpr hy.2)) (mul_pos (add_pos zero_lt_one ha) (add_pos ha hy.1))
  have he:0<damping p y+(V p).1/(p.A+y)+6*p.k/(1+p.A):=by
    rw [V₁];unfold damping;field_simp
    have hv:=Vale.X_pos h
    unfold X Params.k at hv ⊢
    linarith only [hv,hq,hy.2,mul_pos (show 0<1-p.q from h.k_pos) hY]
  unfold bend;rw [add_div]
  linarith only [he,div_pos hs (add_pos ha hY),div_pos (mul_pos two_pos hs) hY]
theorem drive (h:Area p) (hy:0<y) {a:ℝ→Base} {r:ℝ→ℝ}
    (hd:HasDerivAt a (pull p d e).2 0) (hr:HasDerivAt r (slide p y) 0) (ha:a 0=base p) (hx:r 0=y):
    HasDerivAt (fun t=>bill (fit p (a t)) (r t))
      (((bend p y+6*p.k/(1+p.A))*well p y+y^2*κ p*(part p y+e*y-d))/X p^6) 0:=by
  have A:HasDerivAt (fun t=>(a t).1) (V p).1 0:=by rw [Yew.pull_eq] at hd;exact hd.fst
  have H:HasDerivAt (fun t=>X (fit p (a t))) (p.k*(V p).1) 0:=((A.const_mul p.k).sub_const 1).sub_const p.q
  have he:Basin.speed p y (pull p d e).2+velocity p y*slide p y=
      bend p y*well p y+y^2*κ p*(part p y+e*y-d):=by
    rw [Yew.pull_eq]
    have hh:=combine h hy
    unfold Basin.speed at hh ⊢;dsimp only
    linarith only [hh]
  have hk:=Vale.X_pos h
  have hp:=h.pos
  apply ((depth_D hd hr ha hx).fun_div (H.fun_pow 6) (by rw [ha,original];positivity)).congr_deriv
  rw [he,ha,hx,original,V₁]
  field_simp;ring
end Chambers.Skies.Median.Haven.Sycamore