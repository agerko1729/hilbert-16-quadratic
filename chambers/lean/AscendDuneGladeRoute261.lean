import AscendDuneGladeTorch261
import AscendDuneGladeWindow261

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


def path (v:Plane) (z:Shelf.Site×ℝ):Shelf.Site:=
  (z.1.1,z.1.2.1+v.1*z.2,z.1.2.2.1+v.2*z.2,0)
def deck (v:Plane) (z:Shelf.Site×ℝ):Shelf.Site:=r.inv (path v z)
def point (v:Plane) (z:Shelf.Site×ℝ):Params:=param (deck r v z)
def action (v:Plane) (z:Shelf.Site×ℝ):Base:=bp (point r v z)
def spot (v:Plane) (z:Shelf.Site×ℝ):=a.mark (deck r v z)
def size (v:Plane) (z:Shelf.Site×ℝ):=k.turn (deck r v z)
def place (v:Plane) (z:Shelf.Site×ℝ):Row:=(deck r v z,size r v z)

theorem fixed_q (w:Shelf.Site×ℝ):(point r v w).q=w.1.1.1:=congrArg (fun u=>u.1.1) (r.key_eq (path v w))
theorem fixed_C (w:Shelf.Site×ℝ):(point r v w).C=w.1.1.2:=congrArg (fun u=>u.1.2) (r.key_eq (path v w))
theorem A_line (w:Shelf.Site×ℝ):(point r v w).A=w.1.2.1+v.1*w.2:=congrArg (fun u=>u.2.1) (r.key_eq (path v w))
theorem e_line (w:Shelf.Site×ℝ):(point r v w).e=w.1.2.2.1+v.2*w.2:=congrArg (fun u=>u.2.2) (r.key_eq (path v w))
theorem path_zero (hu:k.value u=0):path v (u,0)=route k.value u:=by simp [path,route,hu];rfl
theorem start (h:Facet p m x):deck r v (codeP p,0)=codeP p:=by unfold deck;rw [path_zero (zero k h),r.origin]
theorem begin (h:Facet p m x):point r v (codeP p,0)=p:=by simp [point,start r h]
theorem paths (v:Plane):ContDiff ℝ ω (path v):=by unfold path;fun_prop
theorem clear (h:Facet p m x):AnalyticAt ℝ (deck r v) (codeP p,0):=
  r.smooth.comp_of_eq (paths v).contDiffAt.analyticAt (path_zero (zero k h))
theorem swim (h:Facet p m x):Tendsto (deck r v) (𝓝 (codeP p,0)) (𝓝 (codeP p)):=by
  simpa [start r h] using (clear r (v:=v) h).continuousAt.tendsto
theorem close (h:Facet p m x):AnalyticAt ℝ (place r v) (codeP p,0):=
  (clear r h).prod (k.smooth.comp_of_eq (clear r h) (start r h))
theorem motion (h:Facet p m x):AnalyticAt ℝ (action r v) (codeP p,0):=by
  have hq:0<(codeP p).1.1:=h.left
  have hd:ContDiffAt ℝ ω (fun u:Shelf.Site=>bp (param u)) (codeP p):=by
    unfold Ascend.base Shelf.form;fun_prop (disch:=positivity)
  exact hd.analyticAt.comp_of_eq (clear r h) (start r h)
theorem faces_near (h:Facet p m x):∀ᶠw in 𝓝 (codeP p,0),Facet (point r v w) (spot r v w) (size r v w):=by
  have hi:=r.value
  rw [←path_zero (v:=v) (zero k h)] at hi
  filter_upwards [(swim r h).eventually (nearby k h),(paths v).continuous.continuousAt.eventually hi] with u ha hb
  exact ha hb

theorem begins (h:Facet p m x):∀ᶠw in 𝓝 (pt p x),∀z,Pin f (param w.1) z w.2 →
    point r v (w.1,0)=param w.1∧spot r v (w.1,0)=z∧size r v (w.1,0)=w.2:=by
  have he:0<(a.mark (codeP p)).2:=a.point.symm ▸ h.edge.pos
  filter_upwards [root k h,continuousAt_fst.eventually r.same,k.unique,
    (a.reg h.toSun h.edge.ray h.edge.zero).1.eventually_analyticAt,
    continuousAt_fst.eventually a.solved,
    continuousAt_fst.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he))]
    with w hK hv ha hh hY hZ z j
  have eq:deck r v (w.1,0)=w.1:=by unfold deck;rw [path_zero (hK _ j.facet),hv]
  simp only [point,spot,size,eq,true_and]
  have hJ:=j.toSun.upper_eq j.pure hZ hY j.edge.pos j.edge.zero
  subst z
  exact ⟨rfl,ha ((a.slope_eq hh.differentiableAt).symm.trans j.flat)⟩

end Glade

end Chambers.Ascend.Dune
