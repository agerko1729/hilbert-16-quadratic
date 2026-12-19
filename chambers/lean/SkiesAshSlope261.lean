import SkiesAshWalk261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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

namespace March
variable {a:ℝ}

open Birch (moss slide damping cap)
def scale (p:Params) (a:ℝ):=(1+a)/span p a
theorem scale_pos (h:Bank p) (ha:p.A≤a):0<scale p a:=div_pos (add_pos zero_lt_one (h.pos.trans_le ha)) (room h ha)
def shift (p:Params) (a y t:ℝ):=y-(t-a)*(scale p a*Birch.slide (walk p a) y)
@[simp] theorem shift0 (p:Params) (a y:ℝ):shift p a y a=y:=by simp [shift]
theorem shift_D (p:Params) (a y:ℝ):HasDerivAt (shift p a y) (-(scale p a*Birch.slide (walk p a) y)) a:=by
  apply ((((hasDerivAt_id a).sub_const a).mul_const _).const_sub y).congr_deriv;ring
theorem moss_val (p:Params) (a y:ℝ):
    moss (walk p a) y=B p a-(1-y)*(D p a+p.t^2*cap (walk p a) y/(p.k*y^2)):=by
  rw [moss,ignite]
  change (C p a+(1+p.q)*p.t^2)*(1-a)-E p (C p a) a (B p a)-
    (1-y)*(D p a+p.t^2*cap (walk p a) y/(p.k*y^2))=_
  unfold E;ring
set_option maxHeartbeats 2200000 in
theorem moss_D (h:Bank p) (ha:p.A≤a) (hy:0<y):
    HasDerivAt (fun t=>moss (walk p t) (shift p a y t))
    (-scale p a*damping (walk p a) y*moss (walk p a) y-(a+y)*loss p a) a:=by
  have hg:=shift_D p a y
  have hh:=(((((hasDerivAt_id a).const_mul p.k).fun_mul ((hg.const_mul (1+p.q)).sub_const p.q)).fun_sub
    ((hg.const_mul (1+p.q)).fun_mul ((hg.const_mul p.q).const_add p.k))).const_mul (p.t^2))
  have hk:=h.k_pos
  have hc:=h.pos.trans_le ha
  have hd:=room h ha
  have hn:p.k*shift p a y a^2≠0:=by rw [shift0];positivity
  have hu:=(rate h ha).fun_add (hh.fun_div ((hg.pow 2).const_mul p.k) hn)
  simp only [moss_val]
  apply ((speed h ha).fun_sub ((hg.const_sub 1).fun_mul hu)).congr_deriv
  simp only [Pi.pow_apply,id_eq,shift0,scale,Birch.slide,cap,damping,F,loss,D,show (walk p a).k=p.k from rfl,show (walk p a).q=p.q from rfl,show (walk p a).A=a from rfl]
  field_simp
  unfold span boost Params.k;ring
theorem strict (h:Clear v p) (ha:p.A≤a) (hy:0<y) (hm:moss (walk p a) y<0):
    deriv (fun t=>moss (walk p t) (shift p a y t)) a<0:=by
  rw [(moss_D h.tree ha hy).deriv]
  have ht:=h.tree.pos.trans_le ha
  have hg:damping (walk p a) y<0:=div_neg_of_neg_of_pos
    (neg_neg_of_pos (add_pos h.tree.k_pos (div_pos hy (add_pos zero_lt_one ht)))) (add_pos ht hy)
  linarith only [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos (scale_pos h.tree ha)) hg) hm,
    mul_pos (add_pos ht hy) (paid h.tree h.power ha)]
end March
end Chambers.Skies.Median.Haven.Ash