import AscendDuneGladeRoute261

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


def speed (v:Plane) (w:Shelf.Site×ℝ):Base:=fderiv ℝ (action r v) w (0,1)
theorem speed_reg (h:Facet p m x):ContinuousAt (speed r v) (codeP p,0):=
  (((motion r h).contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
theorem speedD (hd:DifferentiableAt ℝ (action r v) w):
    HasDerivAt (fun t=>action r v (w.1,t)) (speed r v w) w.2:=
  hd.hasFDerivAt.comp_hasDerivAt_of_eq w.2 ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2)) rfl
theorem speed_A (hd:DifferentiableAt ℝ (action r v) w):(speed r v w).1=v.1:=by
  have ha:HasDerivAt (fun t=>(point r v (w.1,t)).A) (speed r v w).1 w.2:=(speedD r hd).fst
  simp only [A_line] at ha
  exact ha.unique ((((hasDerivAt_id' w.2).const_mul v.1).const_add _).congr_deriv (mul_one _))
theorem speed_e (hd:DifferentiableAt ℝ (action r v) w):(speed r v w).2.1=v.2:=by
  have ha:HasDerivAt (fun t=>(point r v (w.1,t)).e) (speed r v w).2.1 w.2:=(speedD r hd).snd.fst
  simp only [e_line] at ha
  exact ha.unique ((((hasDerivAt_id' w.2).const_mul v.2).const_add _).congr_deriv (mul_one _))

theorem realized (w:Shelf.Site×ℝ) (he:w.1.1=(p.q,p.C)):fit p (action r v w)=point r v w:=by
  have hq: (point r v w).q=p.q:=by rw [fixed_q,he]
  have hc: (point r v w).C=p.C:=by rw [fixed_C,he]
  unfold action fit Ascend.base
  rw [←hq,←hc]
theorem null (h:Facet p m x):col a.thread.val (0,speed r v (codeP p,0)) (loc p x)=0:=by
  have ht:ContinuousAt (fun t:ℝ=>(codeP p,t)) 0:=by fun_prop
  refine tangent k h (speedD r (motion r h).differentiableAt) (by simp [action,begin r h])
    ((close r (v:=v) h).continuousAt.snd.comp ht) (by simp [place,size,start r h,k.base]) ?_
  filter_upwards [ht.eventually (faces_near r (v:=v) h)] with t hT
  rw [realized r _ rfl]
  exact ⟨_,hT⟩
theorem exact_speed (h:Facet p m x) {d:Base} (hA:d.1=v.1) (he:d.2.1=v.2)
    (hd:col a.thread.val (0,d) (loc p x)=0):speed r v (codeP p,0)=d:=by
  let j:=speed r v (codeP p,0)
  have hi:=null r (v:=v) h
  have ha:j.1=d.1:=(speed_A r (motion r h).differentiableAt).trans hA.symm
  have hb:j.2.1=d.2.1:=(speed_e r (motion r h).differentiableAt).trans he.symm
  have hv:0<col a.thread.val bias (loc p x):=a.thread.push h.toSun h.edge h.flat (Load.light _ 0 1 (by simp))
  have hw:(0,j)=(0,d)+(j.2.2-d.2.2) • bias:=by ext <;> simp [bias,ha,hb]
  change col a.thread.val (0,j) (loc p x)=0 at hi
  rw [hw] at hi
  simp only [col,map_add,map_smul,smul_eq_mul] at hi hd hv
  rw [hd,zero_add] at hi
  exact Prod.ext ha (Prod.ext hb (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hv.ne')))
def ratio (a:Scene p m) (x:ℝ):=col a.thread.val shear (loc p x)/col a.thread.val bias (loc p x)
theorem ratio_pos (a:Scene p m) (h:Facet p m x):0<ratio a x:=
  div_pos (a.thread.push h.toSun h.edge h.flat (Load.light _ 1 0 (by simp)))
    (a.thread.push h.toSun h.edge h.flat (Load.light _ 0 1 (by simp)))
theorem straight (h:Facet p m x) (s:ℝ):speed r (0,s) (codeP p,0)=(0,s,-s*ratio a x):=by
  have hv:0<col a.thread.val bias (loc p x):=a.thread.push h.toSun h.edge h.flat (Load.light _ 0 1 (by simp))
  apply exact_speed r h rfl rfl
  rw [show (0,0,s,-s*ratio a x)=s • shear+(-s*ratio a x) • bias by simp [shear,bias]]
  unfold ratio col at *
  simp only [map_add,map_smul,smul_eq_mul]
  field_simp;ring

end Glade

end Chambers.Ascend.Dune
