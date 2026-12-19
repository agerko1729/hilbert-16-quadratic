import AscendDuneGladeMobile261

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
open Stream.Rill (total)
variable {i:Angle} {w:Plane} {M:ℝ}

def axis (i:Angle):Params:=⟨i.1.1,i.1.2,i.2,0,0⟩
def frame (i:Angle) (w:Plane):Params:=
  let p:=axis i
  ⟨p.q,p.C,p.A,(p.C+(1+p.q)*p.t^2)*(1-p.A)-w.2*part p.q (-p.θ) w.1,label p p.A+p.A*w.1⟩
def width (p:Params):Plane:=(Gap p,total p / part p.q (-p.θ) (Gap p))
def area (M:ℝ):Set Plane:=Icc 0 M ×ˢ Icc 0 1
theorem aligned (p:Params):Fixed (axis (angles p)) p:=⟨rfl,rfl,rfl⟩
theorem anchor (i:Angle):angles (axis i)=i:=rfl
theorem fixed_frame (i:Angle) (w:Plane):Fixed (axis i) (frame i w):=⟨rfl,rfl,rfl⟩
theorem Fixed.sun (h:Fixed p c) (w:Sun p):Sun c:=by
  refine ⟨h.A ▸ w.pos,h.q ▸ w.left,h.q ▸ w.right,h.C ▸ w.down,?_⟩
  unfold Params.k;rw [←h.q,←h.C];exact w.gap
theorem Fixed.theta (h:Fixed p c):p.θ=c.θ:=by simp only [Params.θ,Params.k,h.q,h.C]
theorem Fixed.high (h:Fixed p c):highGap p=highGap c:=by
  simp only [highGap,minimum,limitP,Stream.D₁,Stream.E₁,Params.t,Params.k,h.q,h.A,h.theta]
theorem scale_pos (h:Pin f p m x):0<part p.q (-p.θ) (Gap p):=
  mul_pos h.toEdge.point.balanced (Real.exp_pos _)
theorem frame_in (h:Pin f p m x) (he:Gap p<M):width p∈area M:=by
  have hh:0≤total p:=add_nonneg h.toEdge.point.box.1 h.away.le
  have hp:=scale_pos h
  exact ⟨⟨h.toEdge.point.balanced.le,he.le⟩,div_nonneg hh hp.le,
    (div_le_one hp).mpr (bound h.toEdge.rail.choose_spec).le⟩
theorem frame_of (h:Pin f p m x):frame (angles p) (width p)=p:=by
  change (⟨p.q,p.C,p.A,(p.C+(1+p.q)*p.t^2)*(1-p.A)-total p/_*part p.q (-p.θ) (Gap p),
    label p p.A+p.A*Gap p⟩:Params)=p
  rw [div_mul_cancel₀ _ (scale_pos h).ne',←Stream.Rill.e_value h.toSun,←level h.toSun]

theorem framed (h:Sun (axis i)) (ht:(axis i).θ<0) (hw:0≤w.1):
    ContinuousAt (fun u:Angle×Plane=>codeP (frame u.1 u.2)) (i,w):=by
  have ha:0< i.2:=h.pos
  have hq:0< i.1.1:=h.left
  have hk:0<1-i.1.1:=h.k_pos
  have hu:=neg_pos.mpr ht
  have hg:0<1+w.1/(-(axis i).θ):=by positivity
  have hθ:ContinuousAt (fun u:Angle×Plane=>(axis u.1).θ) (i,w):=by
    simp only [axis,Params.θ,Params.k];fun_prop (disch:=positivity)
  have hu':ContinuousAt (fun u:Angle×Plane=>part u.1.1.1 (-(axis u.1).θ) u.2.1) (i,w):=by
    unfold part;fun_prop (disch:=positivity)
  simp only [Shelf.code,Ascend.height,Ascend.ceiling,Ascend.base,frame,label,Params.t,axis]
  fun_prop (disch:=positivity)

theorem high_reg (h:Sun (axis i)):ContinuousAt (fun u=>highGap (axis u)) i:=by
  have ha:0< i.2:=h.pos
  have hq:0< i.1.1:=h.left
  have hk:0<1-i.1.1:=h.k_pos
  simp only [highGap,minimum,limitP,Stream.D₁,Stream.E₁,Params.t,Params.k,Params.θ,axis]
  fun_prop (disch:=positivity)

end Glade

end Chambers.Ascend.Dune
