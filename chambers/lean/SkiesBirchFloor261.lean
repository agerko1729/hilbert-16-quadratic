import SkiesBirchCost261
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

variable {a:Price} {P:Params→Prop}
theorem rest (h:Sun p) (ha:1≤p.A) (he:p.α=0) (hb:0<p.β): Rest p:=by
  refine ⟨h,he,hb,?_⟩
  have hv:p.field.det (vertex p)=(p.t-2*p.C*p.A-p.e)*p.A-p.t^2:=by
    simp [FourCycles.Field.det,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex]
    linear_combination p.t*(id_t h.range)
  have hi:0<p.t:=inv_pos.mpr h.bank
  have hu:p.t≤1:=inv_le_one_of_one_le₀ (by linarith only [h.left])
  have hk:0< -2*p.C*p.A-p.e:=by
    rw [p.interpolate_e h.pos h.bank.ne',he]
    linarith only [hb,mul_neg_of_neg_of_pos h.down (add_pos zero_lt_one h.pos),
      mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg (add_pos zero_lt_one h.left).le (sq_nonneg p.t))]
  rw [hv]
  linarith only [mul_pos hk h.pos,mul_nonneg hi.le (sub_nonneg.mpr (hu.trans ha))]
theorem moss_reg (h:Sun p) (hy:0<y):ContDiffAt ℝ 1 (fun z:Zone=>moss (form z.1) z.2) (code p,y):=by
  have ht:1+2*(code p,y).1.1.1≠0:=h.bank.ne'
  have hk:1-(code p,y).1.1.1≠0:=h.k_pos.ne'
  have hz:(code p,y).2≠0:=hy.ne'
  simp only [moss,Shelf.red,cap,Params.k,Params.t,Params.θ,Basin.form]
  fun_prop (disch:=positivity)
theorem width_reg (z:Patch):ContDiffAt ℝ 1 (fun z:Patch=>X (form z)) z:=by
  unfold X Params.k Basin.form;fun_prop
structure Floor (P:Params→Prop) (a:Price) (v:Deck) (p:Params) (y:ℝ):Prop where
  cost:Cost a p y
  cool:Cool p
  act:v.Active p
  neg:grade p≤0
  least:∀u x,Stop P a v u x→p.A≤u.A
  near:(code p,y)∈closure {z:Zone|Stop P a v (form z.1) z.2}
theorem Cost.dark (h:Cost a p y) (hv:0<X p):moss p y<0:=
  (div_neg_iff.mp (h.rain.trans_lt a.wet)).resolve_left (fun u=>(pow_pos hv _).not_gt u.2) |>.1
theorem Cost.frost (h:Cost a p y) (hv:0<X p) (he:5≤Focused.strength p):grade p<0:=by
  have hh:grade p≤a.snow*(X p)^6:=(div_le_iff₀ (pow_pos hv _)).mp (h.snow he)
  exact hh.trans_lt (mul_neg_of_neg_of_pos a.cold (pow_pos hv _))
theorem Cost.opens (h:Cost a p y) (he:Cool p):side p false:=by
  have hy:=a.pos.trans_le h.above
  refine ⟨y,⟨hy.le,h.low.le⟩,?_⟩
  rw [moss_eq he.toRest hy]
  exact mul_neg_of_pos_of_neg (mul_pos (add_pos he.pos hy) (sq_pos_of_pos hy)) (h.dark he.broad)
end Chambers.Skies.Median.Haven.Birch