import AscendDuneKnobBase261
import AscendDuneStitchSecond261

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

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

local notation "htP"=>Ascend.height
variable {b:ℝ}
def lead (p:Params) (b:ℝ):Point:=((0:ℝ),(-1/p.direction.A) • Bautin.Sky.Press.V p)+( -b*Shelf.scale p p.A) • shear
theorem height_D (j:Pointed f p i) (b:ℝ):
    HasDerivAt (fun t:ℝ=>htP p (bp p+t • (lead p b).2)) (-p.A*(b*Shelf.scale p p.A)) 0:=by
  let d:Base:=(lead p b).2
  let g:=fun t:ℝ=>bp p+t • d
  have hd:HasDerivAt g d 0:=by simpa [g] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (bp p)
  have he:g 0=bp p:=by simp [g]
  have hA:HasDerivAt (fun t=>(g t).1) d.1 0:=hd.fst
  have hE:HasDerivAt (fun t=>(g t).2.1) d.2.1 0:=hd.snd.fst
  have hJ:HasDerivAt (fun t=>(g t).2.2) d.2.2 0:=hd.snd.snd
  change HasDerivAt (fun t=>(g t).2.2-((1+p.q)*p.t^2-(g t).1*(p.C*(g t).1+(g t).2.1))) _ _
  apply (hJ.fun_sub ((hA.fun_mul ((hA.const_mul p.C).fun_add hE)).const_sub _)).congr_deriv
  rw [he]
  have hr:=Shelf.rate_eq j.side j.focus
  have ha:=Y_wide_first j.box
  unfold Shelf.rate at hr
  rw [(Shelf.grade_zero j.focus).mpr j.flat,zero_div,sub_zero] at hr
  simp only [Ascend.base,d,lead,shear,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hr]
  simp only [Bautin.Sky.Press.V]
  field_simp;ring

theorem drive (j:Pointed f p i) (hb:0<b):col (normGap a H) (lead p b) (loc p 0)<0:=by
  let g:ℝ→Point:=fun t:ℝ=>(0,bp p+t • (lead p b).2)
  have hd:HasDerivAt g (lead p b) 0:=by
    have hv:HasDerivAt (fun t:ℝ=>bp p+t • (lead p b).2) (lead p b).2 0:=by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (lead p b).2).const_add (bp p)
    have he:(0,(lead p b).2)=lead p b:=by apply Prod.ext <;> simp [lead,shear]
    exact ((hasDerivAt_const 0 (0:ℝ)).prodMk hv).congr_deriv he
  have hz:g 0=loc p 0:=by simp [g,loc]
  let M:=fun z:Point=>FlatSheet.M (a.gap H) (signs p z.2 z.1)
  have hS:DifferentiableAt ℝ M (loc p 0):=by
    let F:=fun z:Point=>signs p z.2 z.1
    have hF:DifferentiableAt ℝ F (loc p 0):=by unfold F signs Ascend.height ceiling;fun_prop
    have hR:DifferentiableAt ℝ (FlatSheet.M (a.gap H)) (F (loc p 0)):=by
      rw [show F (loc p 0)=_ from FlatSheet.signs_eq a.focus]
      exact (FlatSheet.M_smooth (a.smooth H) 1).differentiableAt one_ne_zero
    exact hR.comp _ hF
  have hp:0<M (loc p 0):=by simp only [M,loc,FlatSheet.signs_eq a.focus];exact a.margin_positive H
  have hM:=hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hz.symm
  have hC:htP p (bp p)=0:=by simp [Ascend.height,Ascend.base,a.focus.ceiling_eq]
  have he:(normGap a H ∘ g)=ᶠ[𝓝 0](fun t=>htP p (g t).2*M (g t)):=by
    have hu:=height a H j.short₅
    rw [←hz] at hu
    exact (hd.continuousAt.eventually hu).mono fun _ h=>h rfl
  have hV:=((height_D j b).fun_mul hM).congr_of_eventuallyEq he
  have hR:=((norm_reg a H).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hz.symm).unique hV
  simp only [Function.comp_apply,hz,zero_smul,add_zero,hC,zero_mul] at hR
  rw [col,hR]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos j.side.pos) (mul_pos hb (Shelf.scale_pos ..))) hp

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
