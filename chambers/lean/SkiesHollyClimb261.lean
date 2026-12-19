import SkiesHollyWalk261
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
def climb (p:Params) (d t:ℝ):Params:={p with e:=p.e+t,j:=p.j+d*t}
def peak (p:Params) (d:ℝ):ℝ:= -p.R p.A/(p.A+d)
theorem climb_zero (p:Params) (d:ℝ):climb p d 0=p:=by simp [climb]
theorem climb_R (p:Params) (d t x:ℝ):(climb p d t).R x=p.R x+t*(x+d):=by
  unfold Params.R Params.xNull climb;dsimp;ring
theorem climb_well (hy:0<y):well (climb p d t) y=well p y+t*y^2*(d-y):=by
  rw [well_val _ hy,well_val _ hy,climb_R];ring
theorem grade_change (p:Params) (d t:ℝ):grade (climb p d t)=grade p-t*(p.q*p.A-p.k):=by
  simp only [grade,Shelf.power,Shelf.red,Params.θ,Params.k,Params.t,climb];ring
namespace Vessel
variable (h:Vessel p m)
include h
theorem center (he:p.R p.A=0):m=vertex p:=by
  rw [←apex p h.span.pos]
  exact (h.bay.unique _ h.span.pos (equilibrium h.span.pos.ne' he)).symm
theorem flat (he:p.R p.A=0):p.field.trace m=0:=by
  rw [h.center he,←apex p h.span.pos,root,p.trace_nullcline h.span.pos.ne' h.span.range.2.2.2]
  unfold Params.h;field_simp [h.span.pos.ne'];ring
theorem strong (he:p.R p.A<0):p.field.trace m<0:=by
  obtain ⟨r,hr,_⟩:=h.span.supply
  have hj:r.d<p.A:=hr.lt_of_ne (fun e=>he.ne (e ▸ r.rd))
  rw [h.span.upper r h.pos h.zero,root,p.trace_nullcline r.top.ne' h.span.range.2.2.2]
  have hh:=mul_neg_of_pos_of_neg (add_pos r.top zero_lt_one) (sub_neg.mpr hj)
  apply neg_of_mul_neg_left _ r.top.le
  unfold Params.h
  field_simp [r.top.ne']
  linarith only [hh]
end Vessel
namespace Alone
variable (h:Alone p m)
include h
theorem R_A:p.R p.A<0:=h.span.R_A.lt_of_ne (fun e=>h.sink.ne (h.toVessel.flat e))
theorem height (hd:0<d):0<peak p d:=div_pos (neg_pos.mpr h.R_A) (add_pos h.span.pos hd)
theorem choose_dir (hy:0<y):∃d∈Ioo 0 y,grade (climb p d (peak p d))≠0:=by
  by_contra! hh
  obtain ⟨d,hd,hj⟩:=exists_between hy
  obtain ⟨e,he,hk⟩:=exists_between hd
  have h₁:=hh d ⟨hd,hj⟩
  have h₂:=hh e ⟨he,hk.trans hj⟩
  rw [grade_change] at h₁ h₂
  have hp:peak p d<peak p e:=div_lt_div_of_pos_left (neg_pos.mpr h.R_A) (add_pos h.span.pos he) (add_lt_add_right hk _)
  have hn:p.q*p.A-p.k=0:=(mul_eq_zero.mp (show (peak p d-peak p e)*(p.q*p.A-p.k)=0 by linarith only [h₁,h₂])).resolve_left (sub_ne_zero.mpr hp.ne)
  rw [grade,Shelf.power,hn] at h₁
  have hj:=mul_pos (mul_pos h.span.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.span.pos))) h.span.theta
  linarith only [h₁,hj]
end Alone
end Chambers.Skies.Median.Haven.Holly