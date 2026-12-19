import AscendDuneGully261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

def eta (c:Params) (s x:ℝ):=(A c s x-x)/(x*(1+x))
def ell (c:Params) (s x:ℝ):=eta c s x*(1+A c s x)
def PD (c:Params) (s x:ℝ) := (1+x)*CD c s x+Equal.skew c x*AD c s x
def ED (c:Params) (s x:ℝ):= CD c s x*(1-A c s x)-(C c s x+(1+c.q)*c.t^2)*AD c s x-PD c s x+eta c s x*gap c s x
def JD (c:Params) (s x:ℝ):= -(2*C c s x*A c s x+E c s x)*AD c s x-CD c s x*(A c s x)^2-A c s x*ED c s x
namespace Initial
include h
theorem derivative_gap (hx:x∈Ioc 0 s):HasDerivAt (gap c s) (-eta c s x*gap c s x) x:=by
  have hp:=hx.1
  have hk:=h.toSun.k_pos
  have hr:=h.room_pos (Ioc_subset_Icc_self hx)
  have hd:HasDerivAt (room c s) (-(c.k*AD c s x)) x:=by
    rw [show room c s =fun z=>1+c.q-c.k*A c s z from funext h.room_eq]
    exact ((h.derivative hx).const_mul c.k).const_sub (1+c.q)
  have hs:=(((hd.log hr.ne').div_const c.k).exp).const_mul ((c.β-P c s)/scale c s s)
  apply hs.congr_deriv
  unfold gap eta AD scale
  field_simp
theorem derivative_peak (hx:x∈Ioc 0 s):HasDerivAt (P₀ c s) (PD c s x) x:=by
  have hp:=hx.1
  have ha:=h.derivative hx
  have hc:=h.curveD hx
  have hz:=hasDerivAt_id' x
  have hn:= ((((ha.const_sub 1).const_mul (1+c.q)).fun_mul hz).fun_sub (ha.const_mul c.q)).const_mul (c.t^2)
  have hv:=((hz.const_add 1).fun_mul (hc.fun_add (hn.fun_div (hz.pow 2) (pow_ne_zero _ hp.ne'))))
  apply hv.congr_deriv
  simp only [PD,C,cutoff,Equal.skew,Pi.pow_apply]
  norm_num;field_simp;ring
theorem derivative_e (hx:x∈Ioc 0 s):HasDerivAt (E c s) (ED c s x) x:=by
  have he:=((h.curveD hx).add_const ((1+c.q)*c.t^2)).fun_mul ((h.derivative hx).const_sub 1)
  apply (he.fun_sub ((h.derivative_peak hx).fun_add (h.derivative_gap hx))).congr_deriv
  unfold ED;ring
theorem derivative_j (hx:x∈Ioc 0 s):HasDerivAt (fun t=>(line c s t).j) (JD c s x) x:=by
  have ha:=h.derivative hx
  have hu:=ha.fun_mul (((h.curveD hx).fun_mul ha).fun_add (h.derivative_e hx))
  apply ((hu.const_sub ((1+c.q)*c.t^2)).add_const 0).congr_deriv
  unfold JD;ring
theorem reg (hx:x∈Ioc 0 s):ContinuousAt (fun t=>codeP (line c s t)) x:=by
  simp only [line,Shelf.record]
  exact (continuousAt_const.prodMk (h.curveD hx).continuousAt).prodMk
    ((h.derivative hx).continuousAt.prodMk ((h.derivative_e hx).continuousAt.prodMk continuousAt_const))
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
