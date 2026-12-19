import AscendDuneLoomRig261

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

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable {a:ℝ} {s:ℝ→Plane} {u:Flight p}
local notation "pole" => Bautin.Sky.dip
local notation "N" => Bautin.Sky.slope

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point}

variable {d:Base} {F:ℝ→Params} {r:ℝ}

theorem Opens.near (w:LargerSide p) (hs:Opens p d):
    ∀ᶠz in 𝓝 (Ascend.base p,d),Opens (fit p z.1) z.2:=by
  have ha:=w.pos
  have hq:=w.left
  have hh:0<(Ascend.base p).1:=ha
  let P:=fun z:Base×Base=>fit p z.1
  let v:Base×Base:=(Ascend.base p,d)
  have hD:ContinuousAt (fun z=>(P z).direction.A) v:=by
    simp only [P,Params.direction,fit,Params.k,v];fun_prop (disch:=positivity)
  have hk:ContinuousAt (fun z=>κ (P z)) v:=by
    simp only [κ,P,fit,Params.R,Params.xNull,v];fun_prop (disch:=positivity)
  have hX:0<(P v).direction.A:=hs.first
  have hc:ContinuousAt (fun z=>pace (P z) z.2) v:=by unfold pace;fun_prop (disch:=positivity)
  have he:ContinuousAt (fun z=>(P z).direction.e) v:=by
    simp only [P,Params.direction,fit,v];fun_prop (disch:=positivity)
  have hj:ContinuousAt (fun z=>(P z).direction.j-b₀ (P z)) v:=by
    simp only [P,Params.direction,b₀,lam,Params.t,fit,v];fun_prop (disch:=positivity)
  have hS:ContinuousAt (fun z=>cost (P z) z.2) v:=by
    change ContinuousAt (fun z:Base×Base=>min 0 (-κ (P z)*p.q^2*pace (P z) z.2)-z.1.1*liftE (P z) z.2) v
    unfold liftE;fun_prop
  have hJ:ContinuousAt (fun z=>liftJ (P z) z.2) v:=by unfold liftJ;fun_prop
  filter_upwards [hD.eventually_mem (Ioi_mem_nhds hs.first),hk.eventually_mem (Iio_mem_nhds hs.rate),
    hS.eventually_mem (Ioi_mem_nhds hs.slope),hJ.eventually_mem (Ioi_mem_nhds hs.gain)] with z ha hk he hj
  exact ⟨hs.high,ha,hk,he,hj⟩
theorem negative_rate (w:LargerSide p) (j:Red p m x):κ p<0:=
  div_neg_of_neg_of_pos (neg_neg_of_pos ((height_eq w.hp).trans_gt ((wide_alpha w).mp (alpha j w)))) w.pos

theorem choose (s:ℝ) (w:LargerSide p) (u:Flight p.flipped) (j:Red p m x) (hb:FullBox p b)
    (hd:deriv (Δ p m) x=0) (k:Thread p m):
    ∃t,Opens p (Loom.pressure p k.val x s t).2:=by
  let m:=col k.val (Joint.pure p) (loc p x)
  let e:=col k.val shear (loc p x)
  let a:=col k.val bias (loc p x)
  have he:0<e:=k.push (sky w) j.edge hd (Load.light _ 1 0 (by simp))
  have ha:0<a:=k.push (sky w) j.edge hd (Load.light _ 0 1 (by simp))
  have hA:0<p.direction.A:=Y_wide_first hb
  let t:=min ((min 0 (-κ p*p.q^2*s))/p.A) ((s*b₀ p*a-s*m)/e)-1
  let d:=(Loom.pressure p k.val x s t).2
  have hv:d=(s*p.direction.A,s*p.direction.e+t,s*p.direction.j-(s*m+t*e)/a):=by
    simp only [d,Loom.pressure,m,e,a,col,map_add,map_smul,smul_eq_mul]
    simp [Joint.pure,bias,shear]
  have hs:pace p d=s:=by rw [pace,hv];exact mul_div_cancel_right₀ _ hA.ne'
  refine ⟨t,(force w hb u j).1.qpos,hA,negative_rate w j,?_,?_⟩
  · have hi:t<(min 0 (-κ p*p.q^2*s))/p.A:=(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
    change 0<cost p d
    rw [cost,liftE,hs,hv]
    linarith only [(lt_div_iff₀ w.pos).mp hi]
  have hi:t<(s*b₀ p*a-s*m)/e:=(sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hi:(s*m+t*e)/a<s*b₀ p:=(div_lt_iff₀ ha).mpr (by linarith only [(lt_div_iff₀ he).mp hi])
  change 0<liftJ p d
  rw [liftJ,hs,hv]
  linarith only [hi]
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
