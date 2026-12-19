import AscendDuneLoomJoint261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

open scoped ContDiff
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p))
variable {i b:ℝ} {z:Base×ℝ}
local notation "bp"=>Ascend.base
open Shelf (forcing label scale offset)

theorem room_pos (h:Bend p m x):0<room p p.A:=by
  obtain ⟨_,hg⟩:=h.toRed.box h.side h.beta.le
  unfold Shelf.room Params.k;linarith only [hg.right_bound]
theorem source (h:Bend p m x):0<p.direction.A:=by
  obtain ⟨_,hg⟩:=h.toRed.box h.side h.beta.le
  exact Y_wide_first hg

def drift (p:Params) (i b:ℝ) (z:Base×ℝ):Shelf.Site:=
  let A:=z.1.1+i*z.2
  ((p.q,p.C),A,forcing p A (label (fit p z.1)+b*z.2),0)
def routeP (i b:ℝ) (z:Base×ℝ):=r.inv (drift p i b z)
def action (i b:ℝ) (z:Base×ℝ):Base:=bp (param (routeP r i b z))
def pointP (i b:ℝ) (z:Base×ℝ):=fit p (action r i b z)
def spot (i b:ℝ) (z:Base×ℝ):=a.mark (routeP r i b z)
def heightP (i b:ℝ) (z:Base×ℝ):=k.turn (routeP r i b z)

theorem locked (z:Base×ℝ):key (routeP r i b z)=key (drift p i b z):=r.key_eq _
theorem realize (z:Base×ℝ):pointP r i b z=param (routeP r i b z):=by
  have hh:=locked r (i:=i) (b:=b) z
  have hv:(routeP r i b z).1=(p.q,p.C):=congrArg Prod.fst hh
  let v:=routeP r i b z
  change fit p (bp (param v))=param v
  change v.1=(p.q,p.C) at hv
  unfold fit Ascend.base Shelf.form
  rw [hv]
theorem encode (z:Base×ℝ):codeP (pointP r i b z)=routeP r i b z:=by rw [realize,Shelf.record]
theorem restart (u:Base) (hu:k.value (map p u)=0):drift p i b (u,0)=route k.value (map p u):=by
  have he:forcing p u.1 (label (fit p u))=u.2.1:=Shelf.label_force (fit p u)
  simp only [drift,route,hu,he,mul_zero,add_zero]
  rfl
theorem initial (h:Bend p m x):routeP r i b (bp p,0)=codeP p:=by
  unfold routeP;rw [restart (bp p) (k.zero h),map_origin,r.origin]
theorem reg (h:Bend p m x):AnalyticAt ℝ (drift p i b) (bp p,0):=by
  have hq:=h.side.left
  have hk:0<p.k:=sub_pos.mpr h.side.right
  have hr:=room_pos h
  apply ContDiffAt.analyticAt
  have hg:0<room p ((bp p).1+i*0):=by simpa [Ascend.base]
  unfold drift
  simp only [forcing,label,Shelf.offset,Shelf.scale,Shelf.room,Params.k,fit] at *
  fun_prop (disch:=first | positivity | simpa using hr | simpa using hr.ne' | simpa using hg | simpa using hg.ne')
theorem smooth (h:Bend p m x):AnalyticAt ℝ (routeP r i b) (bp p,0):=
  r.smooth.comp_of_eq (reg h) (restart (bp p) (k.zero h))
theorem act_reg (h:Bend p m x):AnalyticAt ℝ (action r i b) (bp p,0):=by
  have hc:AnalyticAt ℝ (fun v:Shelf.Site=>bp (param v)) (codeP p):=by
    have hh:0<(codeP p).1.1:=h.side.left
    apply ContDiffAt.analyticAt
    simp only [Shelf.form,Ascend.base];fun_prop (disch:=positivity)
  exact hc.comp_of_eq (smooth r h) (initial r h)
theorem rises (z:Base×ℝ):(pointP r i b z).A=z.1.1+i*z.2:=by
  rw [realize];exact congrArg (fun x:Key=>x.2.1) (locked r z)
theorem adjusted (z:Base×ℝ):(pointP r i b z).e=forcing p (z.1.1+i*z.2) (label (fit p z.1)+b*z.2):=by
  rw [realize];exact congrArg (fun x:Key=>x.2.2) (locked r z)
theorem moved (z:Base×ℝ):label (pointP r i b z)=label (fit p z.1)+b*z.2:=by
  rw [label,rises,adjusted]
  change (forcing p _ _-Shelf.offset p*(1- (z.1.1+i*z.2)))/Shelf.scale p (z.1.1+i*z.2)=_
  simp only [forcing,add_sub_cancel_left,mul_div_cancel_right₀ _ (Shelf.scale_pos p _).ne']
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
