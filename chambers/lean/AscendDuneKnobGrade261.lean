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

def G₀ (p:Params) (z:Plane×ℝ):=Shelf.power p (p.A+z.2)
   (forcing p (p.A+z.2) (z.1.1+z.1.2*z.2))
theorem slope (j:Pointed f p i):0<deriv (fun t=>G₀ p ((label p,0),t)) 0:=by
  let q:=fun t:ℝ=>p.A+t
  let e:=fun t=>forcing p (q t) (label p)
  have hs:=Ends.room_high j.side j.high j.box.radius.le
  have hp:0<p.direction.A:=Y_wide_first j.box
  have he:q 0=p.A:=add_zero _
  have hr:e 0=p.e:=by simp [e,he]
  have hA:HasDerivAt q 1 0:=(hasDerivAt_id' _).const_add p.A
  have hS:HasDerivAt (Shelf.scale p) (-Shelf.scale p p.A/room p p.A) (q 0):=by rw [he];exact Shelf.scaleD j.side hs
  have hE:HasDerivAt e (p.direction.e/p.direction.A) 0:=by
    apply (((hA.const_sub 1).const_mul _).fun_add ((hS.comp _ hA).const_mul _)).congr_deriv
    rw [Shelf.slope_eq j.side hs]
    unfold label
    have ht:=Shelf.scale_pos p p.A
    field_simp;ring
  have hB:HasDerivAt (fun t=>Shelf.red p (q t) (e t)) ((-p.k*p.θ-p.β/(1+p.A))/p.direction.A) 0:=by
    apply (((hA.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub hE).congr_deriv
    rw [←Shelf.red_rate j.side j.focus]
    field_simp
  have hg:HasDerivAt (fun t=>Shelf.power p (q t) (e t)) (Shelf.rise p/p.direction.A) 0:=by
    apply ((((hA.const_mul p.q).sub_const p.k).fun_mul hB).fun_add
      ((((hA.const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ)).congr_deriv
    simp only [he,hr,Shelf.red_eq j.focus,Nat.reduceSub,Nat.cast_ofNat,pow_one,Shelf.rise]
    field_simp
  simp only [G₀,zero_mul,add_zero]
  exact hg.deriv.trans_gt (div_pos (Shelf.rise_pos j.side j.focus ((Shelf.grade_zero j.focus).mpr j.flat) j.short₅) hp)
theorem band (j:Pointed f p i):∃δ>0,∀b∈Icc 0 δ,∀z∈Icc (label p-δ) (label p+δ),
    StrictMonoOn (fun t=>G₀ p ((z,b),t)) (Icc (-δ) δ):=by
  have hs:=Ends.room_high j.side j.high j.box.radius.le
  have hk:0<p.k:=j.rest.k_pos
  have h₀:AnalyticAt ℝ (G₀ p) ((label p,0),0):=by
    apply ContDiffAt.analyticAt
    have ht:0<1+p.q-p.k*(p.A+0):=by simpa [Shelf.room] using hs
    unfold G₀ Shelf.power Shelf.red forcing Shelf.scale Shelf.room
    fun_prop (disch:=positivity)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp (Motion.spread h₀ (slope j))
  refine ⟨r/2,half_pos hr,fun b hb z hz=>?_⟩
  have hd:∀t∈Icc (-(r/2)) (r/2),0<deriv (fun t=>G₀ p ((z,b),t)) t:=by
    intro t ht
    apply hR (a:=((z,b),t))
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
    rcases ht with ⟨ht,ht'⟩
    rcases hz with ⟨hz,hz'⟩
    rcases hb with ⟨hb,hb'⟩
    repeat' constructor
    all_goals linarith
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h=>(differentiableAt_of_deriv_ne_zero (hd _ h).ne').continuousAt.continuousWithinAt)
    (fun _ h=>hd _ (interior_subset h))

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
