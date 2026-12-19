import SkiesBirchGradient261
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

open Shelf (red)
open Vale (move wind press)
variable {i:ℝ}
def moss (p:Params) (y:ℝ):=red p p.A p.e-(1-y)*(p.θ+p.t^2*cap p y/(p.k*y^2))
theorem moss_eq (h:Rest p) (hy:0<y):well p y=(p.A+y)*y^2*moss p y:=by
  have ha:=shadow h hy.ne'
  have hb:red p p.A p.e=p.β:=by unfold red;rw [p.interpolate_e h.pos h.bank.ne',h.pole];ring
  have hk:=h.k_pos
  unfold moss;rw [hb]
  field_simp
  linarith only [ha]
def slide (p:Params) (y:ℝ):=y*(1-y)/((1+p.A)*(p.A+y))
def step (p:Params) (y t:ℝ):=y+t*slide p y
def damping (p:Params) (y:ℝ):= -(p.k+y/(1+p.A))/(p.A+y)
theorem step_zero (p:Params) (y:ℝ):step p y 0=y:=by simp [step]
theorem step_D (p:Params) (y:ℝ):HasDerivAt (step p y) (slide p y) 0:=by
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (slide p y)).const_add y).congr_deriv
  ring
theorem height_D (i:ℝ):HasDerivAt (fun t=>(Vale.move p (-wind p i) t).A) (-X p/(1+p.A)) 0:=by
  simpa only [Prod.fst_neg,Vale.wind_A,neg_div] using Vale.travel_A p (-wind p i)
theorem red_D (h:Cool p) (i:ℝ):HasDerivAt
    (fun t=>let u:=Vale.move p (-wind p i) t;red u u.A u.e) (-p.k*p.θ-p.β/(1+p.A)+press p i) 0:=by
  apply (Vale.red_D p (-wind p i)).congr_deriv
  simp only [Prod.fst_neg,Prod.snd_neg,wind]
  linarith only [Vale.Birch.red_rate h]
set_option maxHeartbeats 1100000 in
theorem moss_D (h:Cool p) (hi:0 ≤ i) (hy:0<y):HasDerivAt
    (fun t=>moss (Vale.move p (-wind p i) t) (step p y t))
    (damping p y*moss p y+press p i*(y-i)/(p.A+y)) 0:=by
  have ha:=height_D (p:=p) i
  have hv:=step_D p y
  have hd:=((ha.const_mul p.k).fun_mul ((hv.const_mul (1+p.q)).sub_const p.q)).fun_sub
    ((hv.const_mul (1+p.q)).fun_mul ((hv.const_mul p.q).const_add p.k))
  have hk:=h.k_pos
  have hc:=h.pos
  have hs:p.k*step p y 0^2≠0:=by rw [step_zero];positivity
  have he:=((hd.const_mul (p.t^2)).fun_div ((hv.pow 2).const_mul p.k) hs).const_add p.θ
  apply ((red_D h i).fun_sub ((hv.const_sub 1).fun_mul he)).congr_deriv
  simp only [Pi.pow_apply,step_zero,Vale.stay,damping,moss,cap,slide,press,Vale.Birch.exchange h,Vale.Birch.grade_eq h]
  field_simp
  unfold X Vale.qsign Params.k;ring
end Chambers.Skies.Median.Haven.Birch