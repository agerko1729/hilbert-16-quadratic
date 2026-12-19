import SkiesHollyFlight261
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

variable {d:ℝ}

open Ascend.Motion (col)
open Ascend.Joint
structure Touch (p:Params) (m:Plane) (x:ℝ):Prop extends Vessel p m where
  hit:Cross p m x
  slope:deriv (δ p.field m) x=0
theorem Beacon.touch (h:Beacon v p m) (he:neutral (model p)):∃x,Touch p m x:=by
  by_contra hn
  exact h.free (fun x hx hd=>hn ⟨x,h.toVessel,hx,hd⟩) he
theorem Vessel.pole (h:Vessel p m) (ht:p.field.trace m=0):p.α=0∧m=vertex p:=by
  have he:p.R p.A=0:=h.span.R_A.eq_of_not_lt (fun e=>(h.strong e).ne ht)
  exact ⟨by rw [Params.α,he,neg_zero,zero_div],h.center he⟩
def Below (p:Params) (m:Plane) (x:ℝ):=∀a∈Ioo 0 x,δ p.field m a≤0
namespace Touch
variable (h:Touch p m x)
include h
theorem soft (ht:p.field.trace m=0):Mark p∧m=vertex p∧0<grade p:=by
  obtain ⟨hp,rfl⟩:=h.toVessel.pole ht
  have hn:¬Sct.Expels p.field (vertex p):=fun e=>(Birch.up e h.hit).ne' h.slope
  have ha:Mark p:=⟨Haven.necessary h.span.small hp h.span.back h.zero h.pos hn,hp⟩
  exact ⟨ha,rfl,Vale.Contact.grows ⟨x,h.hit,h.slope.le⟩ ha⟩
theorem trace_le:p.field.trace m≤0:=by
  rcases h.span.R_A.eq_or_lt with he|he
  · exact (h.toVessel.flat he).le
  exact (h.toVessel.strong he).le
theorem strong (hh:Below p m x):p.field.trace m<0:=by
  apply h.trace_le.lt_of_ne
  intro he
  obtain ⟨ha,rfl,hg⟩:=h.soft he
  obtain ⟨b,hb,hv⟩:=Vale.up_test ha hg h.hit.ray.pos
  exact hv.not_ge (hh _ hb)
theorem region:Area p:=by
  rcases h.trace_le.eq_or_lt with he|he
  · exact (h.soft he).1.toArea
  exact Sycamore.emerge h.span.small h.span.back.le h.hit he h.slope.le
theorem up {a:Base→Plane} (hs:AnalyticAt ℝ a (base p)) (he:a (base p)=m) (hd:0<d):
    0<col (gapD p a) (shear+d • bias) (loc p x):=by
  subst m
  have hD:AnalyticAt ℝ (gapD p a) (loc p x):=(regular_ray (fit_reg p).contDiffAt.analyticAt hs h.hit.ray h.zero).1
  have hr:col (gapD p a) rad (loc p x)=0:=(Ascend.radial hD.differentiableAt).symm.trans h.slope
  have hp:=h.region
  have hB:0<col (gapD p a) bias (loc p x):=by
    rcases h.trace_le.eq_or_lt with ht|ht
    · exact Basin.push (h.soft ht).1 hs h.hit hr
    exact (action (hp.mode h.hit ht h.slope.le) rfl hs h.hit ht h.slope).2.2.1
  have hE:=pushE hp h.span.q hs h.hit hr
  rw [col,map_add,map_smul,smul_eq_mul]
  exact add_pos hE (mul_pos hd hB)
end Touch
end Chambers.Skies.Median.Haven.Holly