import SkiesHazelNear261
import SkiesHazelOpen261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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
open FourCycles
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Bautin.Sky (Flight off dip res)
open Dune.Course (Lift)
open FourCycles.Variation (κ)
open Bautin.Sky.Press (stroke V levy)
variable {c:Params} {z:Data} {a:ℝ}

open Vale (depth)
def roof (p:Params) (A C e:ℝ):=(1+p.q)*p.t^2-A*(C*A+e)
def axis (p:Params) (k:Data) (t:ℝ):Data:=
  let A:=p.A+t*k.1
  let C:=p.C+t*k.2.1
  let e:=p.e+t*k.2.2.1
  (A,C,e,roof p A C e)
theorem axis_start (h:Mark p) (k:Data):axis p k 0=loadP p:=by
  have he:roof p p.A p.C p.e=p.j:=h.ceiling
  simp [axis,loadP,he]
theorem axis_depth (p:Params) (k:Data) (t:ℝ):depth (pack p (axis p k t))=0:=sub_self _
theorem lin (a b:ℝ):HasDerivAt (fun t:ℝ=>a+t*b) b 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
theorem velocity (h:Mark p) (he:grade p=0) (s:ℝ):HasDerivAt (axis p (sweep p s)) (sweep p s) 0:=by
  let k:=sweep p s
  have ha:=lin p.A k.1
  have hc:=lin p.C k.2.1
  have he':=lin p.e k.2.2.1
  have hj:HasDerivAt (fun t:ℝ=>roof p (p.A+t*k.1) (p.C+t*k.2.1) (p.e+t*k.2.2.1)) k.2.2.2 0:=by
    apply ((ha.fun_mul ((hc.fun_mul ha).fun_add he')).const_sub _).congr_deriv
    have hp:=Vale.rate_eq h
    rw [Shelf.rate,he,zero_div,sub_zero] at hp
    simp only [k,sweep,V,zero_mul,add_zero] at hp ⊢
    linarith only [hp]
  exact ha.prodMk (hc.prodMk (he'.prodMk hj))
def paceG (p:Params) (k:Data):=
  (p.q*p.β+2*p.k*(1+p.A)*p.θ)*k.1+(p.q*p.A-p.k)*(k.2.1*(1-p.A)-(p.C+(1+p.q)*p.t^2)*k.1-k.2.2.1)+p.k*(1+p.A)^2*k.2.1
theorem slopeG (h:Mark p) (k:Data):HasDerivAt (fun t=>grade (fitP p (axis p k t))) (paceG p k) 0:=by
  have ha:=lin p.A k.1
  have hc:=lin p.C k.2.1
  have he:=lin p.e k.2.2.1
  have hj:=(((hc.add_const ((1+p.q)*p.t^2)).fun_mul (ha.const_sub 1)).fun_sub he)
  have hl:=hc.add_const (p.q*(1+p.q)/(p.k*(1+2*p.q)^2))
  apply ((((ha.const_mul p.q).sub_const p.k).fun_mul hj).fun_add
    ((((ha.const_add 1).pow 2).const_mul p.k).fun_mul hl)).congr_deriv
  simp only [Pi.pow_apply,zero_mul,add_zero,paceG,←Vale.exchange h,Params.θ,Shelf.red]
  ring
theorem growth (h:Mark p) (he:grade p=0) (hs:0<s):0<paceG p (sweep p s):=by
  have hh:0≤Vale.surge p 0:=by
    unfold Vale.surge;rw [he];simp only [mul_zero,zero_mul,zero_add,zero_div,sub_zero]
    exact div_nonneg (mul_nonneg (h.theta.trans h.back).le (sub_nonneg.mpr h.strength)) (sq_nonneg _)
  have hv:paceG p (sweep p s)=Vale.surge p 0+s*p.A*(1+p.A):=by
    rw [←Vale.surge_eq h le_rfl,←Vale.drift_eq h le_rfl]
    simp only [paceG,sweep,V,Vale.wind,Vale.press,Vale.qsign,he,zero_div,add_zero,Params.k];ring
  rw [hv];exact add_pos_of_nonneg_of_pos hh (mul_pos (mul_pos hs h.range.1) (add_pos zero_lt_one h.range.1))
end Chambers.Skies.Median.Haven.Hazel