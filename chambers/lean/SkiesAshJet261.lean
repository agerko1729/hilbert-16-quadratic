import SkiesAshSlope261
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

open Bautin.Sky.Press (V)
def jet (p:Params) (a:ℝ):Base:=(-1,scale p a*(V (walk p a)).2.1-2*a*loss p a,scale p a*(V (walk p a)).2.2+a^2*loss p a)
theorem jet_A (h:Clear v p) (ha:a∈Icc p.A (top p)):
    scale p a*(V (walk p a)).1= -1:=by
  have he:=Vale.wind_A (walk p a) 0
  have hn:=room h.tree ha.1
  have ht:=h.tree.pos.trans_le ha.1
  change -(V (walk p a)).1=span p a/(1+a) at he
  rw [neg_eq_iff_eq_neg.mp he,scale]
  field_simp
theorem jet_e (h:Clear v p) (ha:a∈Icc p.A (top p)):
    HasDerivAt (fun t=>(walk p t).e) (-(jet p a).2.1) a:=by
  let r:=walk p a
  have hg:=tree h ha
  have he:=Vale.Larch.drift_eq hg (i:=0) le_rfl
  simp only [Vale.drift,Vale.wind,Vale.press,flat h ha,zero_div,mul_zero,sub_zero,add_zero] at he
  rw [show (walk p a).β=B p a from (measure hg.toRest.toSun).2] at he
  change -(C p a+(1+p.q)*p.t^2)*(-(V r).1)-(-(V r).2.1)=(1+p.k+p.k*a)*B p a/(1+a)^2 at he
  have ha':=h.tree.pos.trans_le ha.1
  have hk:=room h.tree ha.1
  have hf:B p a*F p a=scale p a*((1+p.k+p.k*a)*B p a/(1+a)^2)-(1+a)*loss p a:=by
    unfold F scale loss;field_simp
  apply ((((C_D h.tree ha.1).add_const ((1+p.q)*p.t^2)).fun_mul
    ((hasDerivAt_id a).const_sub 1)).fun_sub (speed h.tree ha.1)).congr_deriv
  rw [hf,←he]
  simp only [id_eq,jet]
  unfold r
  linear_combination -(C p a+(1+p.q)*p.t^2)*(jet_A h ha)
theorem jet_j (h:Clear v p) (ha:a∈Icc p.A (top p)):
    HasDerivAt (fun t=>(walk p t).j) (-(jet p a).2.2) a:=by
  let r:=walk p a
  have he:=Vale.Larch.rate_eq (tree h ha)
  simp only [Shelf.rate,flat h ha,zero_div,sub_zero] at he
  change (V r).2.2= -(2*C p a*a+r.e)*(V r).1-a*(V r).2.1 at he
  apply (((hasDerivAt_id a).fun_mul (((C_D h.tree ha.1).fun_mul (hasDerivAt_id a)).fun_add
    (jet_e h ha))).const_sub ((1+p.q)*p.t^2)).congr_deriv
  simp only [id_eq,jet]
  unfold r at he
  rw [he]
  linear_combination -(2*C p a*a+(walk p a).e)*(jet_A h ha)
end March
end Chambers.Skies.Median.Haven.Ash