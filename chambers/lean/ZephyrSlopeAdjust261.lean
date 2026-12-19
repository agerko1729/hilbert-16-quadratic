import ZephyrSlopeCharge261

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
namespace Zephyr.Slope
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
variable {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point} 
def price (p:Params):=κ p*(c₁ p/d₂ p)
def first (p:Params):=κ p*(b₁ p/d₂ p)
def coord (p:Params) (t:ℝ):Plane:=((t-first p)*d₂ p/(κ p*n₁ p)-2*p.q,0)
theorem direction (w:Peak p) (t:ℝ):forceDir p (coord p t)=Braid.push p (price p) t:=by
  rw [forceDir,Braid.force_eq]
  have hk:=w.scale_pos
  have ha:=w.gain_pos
  have hb:=w.charge_pos
  rw [show κ p*(tune p (coord p t)).1=t by simp only [tune,coord,first];field_simp;ring]
  rfl
theorem start (h:Joint.Regular J p D β) (w:Peak p) (hb:β.2=base p) (hz:D β=0) (he:col D rad β=0):
    0<col D (Braid.push p (price p) (first p)) β:=by
  rw [←direction w]
  apply pressure_pos (U:=fun y=> -pad y) h w hb hz he w.scale_pos
  intro t ht
  let y:=(J.run β t).2
  have hv:0<y:=h.upper _ ht
  have hd:HasDerivAt (fun y=> -pad y) (-pad' y) y:=(padD hv).fun_neg
  refine ⟨hd.differentiableAt,?_⟩
  have hQ:cost p (coord p (first p)) (fun y=> -pad y) (J.run β t)= -(1+p.A)*y:=by
    unfold cost
    rw [hd.deriv]
    obtain ⟨hg,hf⟩:=pad_eq (p:=p) hv
    simp only [coord,sub_self,zero_mul,zero_div,zero_sub,force]
    change (- (2*p.q)+δ p y+ -pad' y-(1+2*p.q)*(-pad y)/y)*(p.field.eval (J.run β t)).2-(y*(1+y)+p.h y*(-pad y))=_
    linear_combination -(p.field.eval (J.run β t)).2*hg + hf
  rw [hQ]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos zero_lt_one w.pos)) hv
theorem direction_pos (h:Joint.Regular J p D β) (w:Peak p) (hb:β.2=base p) (hz:D β=0) (he:col D rad β=0)
    (hl:0<col D bias β) (ht:col D (Braid.push p (price p) t) β=0):
    0<(coord p t).1+2*p.q:=by
  have hu:=start h w hb hz he
  simp only [Braid.push,col,map_sub,map_smul,smul_eq_mul] at hu ht hl
  have hh:0<t-first p:=pos_of_mul_pos_left (by linarith only [hu,ht]) hl.le
  have hk:=w.scale_pos
  have ha:=w.gain_pos
  have hd:=w.charge_pos
  simp only [coord,sub_add_cancel]
  positivity
end Zephyr.Slope
end Chambers.Ascend.Dune
