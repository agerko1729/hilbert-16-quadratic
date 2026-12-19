import AscendDuneGladeSwing261
import AscendDuneGladeWalk261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Arch.Arc.Loom (Scene Fold Road route)
open Motion (col)
open Joint (loc)
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p)) {v:Plane}
variable {u:Shelf.Site} {w:Shelf.Site×ℝ}

open Stream.Rill (swing wind ed jd speedF total)
open Arch.Arc.Loom.Wall (liftE liftJ pace)
open FourCycles.Variation (κ b₀ lam)

variable {d:Base}
theorem Opens.soft (w:Sun (param u)) (hs:Opens (param u) d):
    ∀ᶠz in 𝓝 (u,d),Opens (param z.1) z.2:=by
  have ha:=w.pos
  have hq:=w.left
  have hh:0<u.2.1:=ha
  have hQ:0<u.1.1:=hq
  have hK:0<1-u.1.1:=w.k_pos
  let P:=fun z:Shelf.Site×Base=>param z.1
  let v:Shelf.Site×Base:=(u,d)
  have hD:ContinuousAt (fun z=>(P z).direction.A) v:=by
    simp only [P,Params.direction,Shelf.form,Params.t,Params.k,v];fun_prop (disch:=positivity)
  have hk:ContinuousAt (fun z=>κ (P z)) v:=by
    simp only [κ,P,Shelf.form,Params.t,Params.R,Params.xNull,v];fun_prop (disch:=positivity)
  have hX:0<(P v).direction.A:=hs.first
  have hc:ContinuousAt (fun z=>pace (P z) z.2) v:=by unfold pace;fun_prop (disch:=positivity)
  have he:ContinuousAt (fun z=>(P z).direction.e) v:=by
    simp only [P,Params.direction,Shelf.form,Params.t,v];fun_prop (disch:=positivity)
  have hj:ContinuousAt (fun z=>(P z).direction.j-b₀ (P z)) v:=by
    simp only [P,Params.direction,b₀,lam,Shelf.form,Params.t,v];fun_prop (disch:=positivity)
  have hS:ContinuousAt (fun z=>cost (P z) z.2) v:=by
    change ContinuousAt (fun z:Shelf.Site×Base=>-|κ (P z)*pace (P z) z.2|-z.1.2.1*liftE (P z) z.2) v
    unfold liftE;fun_prop
  have hJ:ContinuousAt (fun z=>liftJ (P z) z.2) v:=by unfold liftJ;fun_prop
  filter_upwards [hD.eventually_mem (Ioi_mem_nhds hs.first),
    hS.eventually_mem (Ioi_mem_nhds hs.slope),hJ.eventually_mem (Ioi_mem_nhds hs.gain)] with z ha he hj
  exact ⟨ha,he,hj⟩


theorem sets (h:Opens p (speed r v (codeP p,0))) (hf:Facet p m x) (hr:rise p (speed r v (codeP p,0))<0):
    ∀ᶠw in 𝓝 (codeP p,0),Opens (point r v w) (speed r v w)∧rise (point r v w) (speed r v w)<0:=by
  have hs:Sun (param (codeP p)):=by simpa using hf.toSun
  have hd:=Opens.soft hs (by simpa using h)
  have hi:Continuous (fun u:Shelf.Site×Base=>rise (param u.1) u.2):=by
    change Continuous (fun u:Shelf.Site×Base=>(2*u.1.1.2*u.1.2.1+u.1.2.2.1)*u.2.1+u.1.2.1*u.2.2.1+u.2.2.2)
    fun_prop
  have hv:rise (param (codeP p)) (speed r v (codeP p,0))<0:=by simpa
  exact ((swim r hf).prodMk_nhds (speed_reg r hf)).eventually
    (hd.and (hi.continuousAt.eventually_mem (Iio_mem_nhds hv)))
theorem track (hd:DifferentiableAt ℝ (action r v) (u,t)) (hv:0<v.1):
    Course.Track (travel r v u) (speed r v (u,t)) 1 t:=by
  have he:=speedD r hd
  refine ⟨fun i=>?_,fun i=>?_,(speed_A r hd).trans_ne hv.ne',zero_lt_one,?_,?_,?_⟩
  · simp only [travel,fixed_q]
  · simp only [travel,fixed_C]
  · rw [one_mul];exact he.fst
  · rw [one_mul];exact he.snd.fst
  rw [one_mul];exact he.snd.snd
def H (p:Params):=p.j-(1+p.q)*p.t^2+p.A*(p.C*p.A+p.e)
theorem H_eq (w:Sun p):H p=p.R p.A:=by rw [H,Stream.Rill.j_value w];unfold Stream.Rill.H;ring
theorem rises {g:ℝ→Params} (h:Course.Track g d 1 t):HasDerivAt (fun u=>H (g u)) (rise (g t) d) t:=by
  have hv:= (h.j.sub_const ((1+(g t).q)*(g t).t^2)).fun_add (h.A.fun_mul ((h.A.const_mul (g t).C).fun_add h.e))
  have hh: (fun u=>H (g u))=(fun u=>(g u).j-(1+(g t).q)*(g t).t^2+(g u).A*((g t).C*(g u).A+(g u).e)):=by
    funext v;unfold H Params.t;rw [h.q v,h.C v]
  rw [hh];exact hv.congr_deriv (by unfold rise;ring)
def boundG (p:Params) (a:ℝ):=p.j-label p p.A-p.A*a
theorem yields {g:ℝ→Params} (h:Course.Track g d 1 t):
    HasDerivAt (fun u=>boundG (g u) (Gap (g t))) (yieldG (g t) d) t:=by
  have hh:=((h.A.const_sub 1).fun_add (h.A.fun_pow 2)).const_mul ((1+(g t).q)*(g t).t^2)
  have hi:=(h.j.fun_sub (hh.fun_sub (h.A.mul_const (g t).C))).fun_sub (h.A.mul_const (Gap (g t)))
  have hv:(fun u=>boundG (g u) (Gap (g t)))=(fun u=>(g u).j-label (g t) (g u).A-(g u).A*Gap (g t)):=by
    funext v;unfold boundG label Params.t;rw [h.q v,h.C v]
  rw [hv];exact hi.congr_deriv (by unfold yieldG;ring)

end Glade

end Chambers.Ascend.Dune
