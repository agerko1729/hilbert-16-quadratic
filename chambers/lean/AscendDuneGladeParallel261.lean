import AscendDuneGladeHeight261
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


abbrev Angle:=Plane×ℝ
def angles (p:Params):Angle:=((p.q,p.C),p.A)
structure Fixed (p c:Params):Prop where
  q:p.q=c.q
  C:p.C=c.C
  A:p.A=c.A

theorem Fixed.eq (h:Fixed p c):angles p=angles c:=by simp [angles,h.q,h.C,h.A]
theorem Fixed.warmer (h:Fixed p c) (ha:0<p.A) (he:c.e<p.e) (hj:p.j<c.j):Warmer p.flipped c.flipped:=by
  refine ⟨h.q,h.C,by simp [Params.flipped,h.A],fun hy=>?_⟩
  change -p.e/p.A*_+p.j/p.A^2< -c.e/c.A*_+c.j/c.A^2
  rw [←h.A]
  gcongr
theorem Fixed.more (h:Fixed p c) (hw:Guard b p) (he:c.e<p.e) (hj:p.j<c.j):Free b c:=by
  intro y hy
  have ht:buffer p=buffer c:=by simp only [buffer,minimum,Params.θ,Params.k,h.q,h.C,h.A]
  have hv:c.R y=p.R y+(c.e-p.e)*y+(c.j-p.j):=by
    simp only [Params.R,Params.xNull_eq,Params.t,h.q,h.C,h.A];ring
  rw [hv,←ht]
  linarith only [hw _ hy,hj,mul_pos_of_neg_of_neg (sub_neg.mpr he) hy.2]
theorem Fixed.less (h:Fixed p c) (w:Sun p) (k:Sun c) (hj:c.j<p.j):Gap c<Gap p:=by
  rw [level w,level k] at hj
  have he:label p p.A=label c c.A:=by simp only [label,Params.t,h.q,h.C,h.A]
  rw [he,h.A,add_lt_add_iff_left] at hj
  exact lt_of_mul_lt_mul_left hj k.pos.le

theorem fixed (s t:ℝ):Fixed (travel r (0,b) u s) (travel r (0,b) u t):=by
  constructor <;> simp [travel,fixed_q,fixed_C,A_line]
theorem less_e (h:s<t):(travel r (0,-1) u t).e<(travel r (0,-1) u s).e:=by
  simp only [travel,e_line];linarith only [h]
theorem increasing {T:ℝ} {g j:ℝ→ℝ} (h:∀t∈Icc 0 T,HasDerivAt g (j t) t∧0<j t):
    StrictMonoOn g (Icc 0 T):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(h _ ht).1.continuousAt.continuousWithinAt)
  intro t ht
  obtain ⟨hs,hd⟩:=h t (interior_subset ht)
  exact hs.deriv.symm ▸ hd
theorem gap_cont (w:Sun (param u)):ContinuousAt (fun u:Shelf.Site=>Gap (param u)) u:=by
  have ha:0<u.2.1:=w.pos
  have hq:0<u.1.1:=w.left
  simp only [Gap,Params.α,Params.β,Params.R,Params.xNull_eq,Params.t,Shelf.form]
  fun_prop (disch:=positivity)
theorem rise_cont (w:Sun (param u)):ContinuousAt (fun u:Shelf.Site=>(param u).R (param u).A) u:=by
  have ha:0<u.2.1:=w.pos
  have hq:0<u.1.1:=w.left
  simp only [Params.R,Params.xNull_eq,Params.t,Shelf.form]
  fun_prop (disch:=positivity)

end Glade

end Chambers.Ascend.Dune
