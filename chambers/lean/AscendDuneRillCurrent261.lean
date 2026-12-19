import AscendDuneRillRisk261
import AscendDuneRillDebit261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open scoped ContDiff
variable {i:Plane} {d:Base}
def pitch (p:Params):=2*(p.q-p.k*p.A)/(p.A*(1+p.A))
def climb (p:Params):=tilt p (total p)/(1+p.A)+pitch p*H p
def wind (p:Params) (s t:ℝ):Base:=(swing p,drift p (total p)+s,climb p-p.A*s+t)
def line (p:Params) (d:Base) (t:ℝ):Base:=read p + t • d
def street (p:Params) (d:Base) (t:ℝ):Shelf.Site:=frame p (line p d t)
def crosswind (p:Params) (d:Base):Shelf.Site:=(0,d.1,-(p.C+(1+p.q)*p.t^2)*d.1-d.2.1,d.2.2)
def tip (p:Params) (y:ℝ):=y*((1-2*p.q)*p.A+2*p.q*y)/(p.A*(p.A-y)^2)
def responseG (p:Params) (i:Plane) (d:Base) (y:ℝ):=
  d.1*(total p-weight i y-P p y)+(p.A-y)*(d.2.1-d.1*rate p y)+d.2.2
theorem line_reg (p:Params) (d:Base):ContDiff ℝ ω (line p d):=by unfold line;fun_prop
theorem street_reg (p:Params) (d:Base):ContDiff ℝ ω (street p d):=(frame_reg p).comp (line_reg p d)
@[simp] theorem line_zero (p:Params) (d:Base):line p d 0=read p:=by simp [line]
theorem street_zero (h:Sun p) (d:Base):street p d 0=codeP p:=by simp [street,frame_read h]
theorem street_eq (h:Sun p) (d:Base) (t:ℝ):street p d t=codeP p + t • crosswind p d:=by
  rw [←frame_read h]
  ext <;> simp [street,frame,line,crosswind]
  ring
theorem weightD (i:Plane) (y:ℝ):HasDerivAt (weight i) (-2*i.2*y*weight i y) y:=by
  apply ((((hasDerivAt_id' y).fun_pow 2).const_mul (-i.2)).exp.const_mul i.1).congr_deriv
  unfold weight;ring
theorem station_rate (h:Sun p) (g:Guard p i) (hy:y∈Ioo (-1:ℝ) p.A) (hn:y≠0) (he:floor p i y=0):
    total p-P p y-weight i y= -H p/(p.A-y) ∧
    Rock.K p y= 2*i.2*y*weight i y + H p/(p.A-y)^2:=by
  let F:=fun t=>(p.A-t)*(total p-P p t-weight i t)+H p
  have hh (t:ℝ) (ht:t≠0):floor p i t=F t*t^2:=by rw [floor_value h ht,force' h ht];unfold F;ring
  rw [hh _ hn,mul_eq_zero] at he
  have hv:=he.resolve_right (pow_ne_zero _ hn)
  have hm:IsLocalMin F y:=by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2,continuousAt_id.eventually_ne hn] with t ht hs
    rw [hv]
    have he:=g _ (Ioo_subset_Icc_self ht)
    change t≠0 at hs
    rw [hh t hs] at he
    exact nonneg_of_mul_nonneg_left he (sq_pos_of_ne_zero hs)
  have hd:=(((hasDerivAt_id' y).const_sub p.A).fun_mul (((PD p hn).const_sub (total p)).fun_sub (weightD i y))).add_const (H p)
  have hu:=hd.deriv.symm.trans hm.deriv_eq_zero
  have hA:=sub_pos.mpr hy.2
  have ha:total p-P p y-weight i y= -H p/(p.A-y):=(eq_div_iff hA.ne').mpr (by unfold F at hv;linarith only [hv])
  refine ⟨ha,?_⟩
  rw [ha] at hu
  field_simp at hu ⊢
  linarith only [hu]
theorem tip_value (h:Sun p) (ha:y<p.A):
    tip p y=pitch p-(-p.k+y/(1+p.A)+swing p)/(p.A-y)+y*(1+y)/((1+p.A)*(p.A-y)^2):=by
  have hp:=h.pos
  have hv:=sub_pos.mpr ha
  unfold tip pitch swing;field_simp;unfold Params.k;ring
theorem reaction (h:Sun p) (g:Guard p i) (hy:y∈Ioo (-1:ℝ) p.A) (hn:y≠0) (he:floor p i y=0) (s t:ℝ):
    responseG p i (wind p s t) y=(2*i.2*y^2*(1+y)-p.k*(1+p.A)+y)/(1+p.A)*weight i y+
      H p*tip p y-s*y+t:=by
  obtain ⟨hu,hk⟩:=station_rate h g hy hn he
  have hr:=response h (total p) hn
  rw [hk,show total p-P p y= -H p/(p.A-y)+weight i y from sub_eq_iff_eq_add.mp hu] at hr
  unfold responseG wind climb
  rw [tip_value h hy.2,show total p-weight i y-P p y= -H p/(p.A-y) by linarith only [hu]]
  dsimp only
  have hp:=h.pos
  have hv:=sub_pos.mpr hy.2
  field_simp at hr ⊢
  linarith only [hr]

end Stream.Rill
end Chambers.Ascend.Dune
