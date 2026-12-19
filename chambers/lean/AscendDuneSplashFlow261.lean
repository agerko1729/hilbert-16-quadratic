import AscendDuneSplashLane261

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

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

theorem step_A (h:Up p) (k:ℝ):(step p k).1= -p.direction.A:=by
  rw [step,h.wind];dsimp [Bautin.Sky.Press.V];ring
theorem step_e (h:Up p) (k:ℝ):(step p k).2.1=
    (p.C+(1+p.q)*p.t^2)*p.direction.A-p.k*p.θ-p.β/(1+p.A)-2*k*p.A:=by
  have he:=Shelf.red_rate h.side h.focus
  rw [step,h.wind];dsimp [Bautin.Sky.Press.V];linarith only [he]
theorem step_j (h:Up p) (k:ℝ):(step p k).2.2=
    -(2*p.C*p.A+p.e)*(step p k).1-p.A*(step p k).2.1-k*p.A^2:=by
  have he:=Shelf.rate_eq h.side h.focus
  rw [Shelf.rate,h.grade,zero_div,sub_zero] at he
  rw [step,h.wind]
  dsimp [Bautin.Sky.Press.V] at he ⊢
  linarith only [he]

namespace Up
variable (h:Up p)
include h
theorem CD (hx:x∈I p):HasDerivAt (fun s=>(route p s).C) (-(time p x)*gainC p x) x:=
  ((h.angleD (h.lowA.trans_le hx.1) hx.2).sub_const p.θ).const_add p.C
theorem AD (hx:x∈I p) (hl:idx p<x):time p x*(route p x).direction.A=1:=by
  rw [Shelf.step]
  change time p x*(room p x/(1+x))=1
  have hv:=h.lowA.trans hl
  have hr:=h.clear hx.2
  unfold time;field_simp
theorem tracks (hx:x∈I p) (hl:idx p<x):Travel (routeP p) (step (route p x) (gainC p x))
    (gainC p x) (time p x) (-x):=by
  let c:=route p x
  let d:=step c (gainC p x)
  have w:Up c:=h.ascends hx hl
  have hv:=h.lowA.trans hl
  have ha:HasDerivAt (fun s=>(route p s).A) (-time p x*d.1) x:=by
    have he: -time p x*d.1=1:=by rw [show d.1= -c.direction.A from step_A w _];simpa using h.AD hx hl
    rw [he];exact hasDerivAt_id' _
  have he:HasDerivAt (fun s=>(route p s).e) (-time p x*d.2.1) x:=by
    have hu:=((h.CD hx).add_const ((1+p.q)*p.t^2)).fun_mul (hasDerivAt_const x (1:ℝ) |>.fun_sub ha)
    apply (hu.fun_sub (h.betaD hv hx.2)).congr_deriv
    obtain ⟨_,_,hb,ht⟩:=h.params hx
    change _=-time p x*(step c _).2.1
    rw [step_e w,show d.1= -c.direction.A from step_A w _,hb,ht]
    change -time p x*gainC p x*(1-x)+(c.C+(1+p.q)*p.t^2)*(0- -time p x* -c.direction.A)-
      (-time p x*(p.k*angl p x+beta p x/(1+x)+gainC p x*(1+x)))=
      -time p x*((c.C+(1+p.q)*p.t^2)*c.direction.A-p.k*angl p x-beta p x/(1+x)-2*gainC p x*x)
    ring
  have hj:HasDerivAt (fun s=>(route p s).j) (-time p x*d.2.2) x:=by
    have hu:=ha.fun_mul (((h.CD hx).fun_mul ha).fun_add he)
    apply (((hasDerivAt_const x ((1+p.q)*(1+2*p.q)⁻¹^2)).fun_sub hu).add_const 0).congr_deriv
    change _=-time p x*(step c _).2.2
    rw [step_j w]
    unfold d c;ring
  have ht (F:ℝ→ℝ) (r:ℝ) (hD:HasDerivAt F (-time p x*r) x):
      HasDerivAt (fun t=>F (-t)) (time p x*r) (-x):=by
    have hc:HasDerivAt F (-time p x*r) (- -x):=by rw [neg_neg];exact hD
    simpa [Function.comp_def] using hc.comp (-x) (hasDerivAt_neg (-x))
  exact ⟨⟨fun _=>rfl,fun _=>rfl,(step_A w _).trans_ne (neg_ne_zero.mpr w.F.ne'),h.ratio hv hx.2,
    ht _ _ ha,ht _ _ he,ht _ _ hj⟩,ht _ _ (h.CD hx)⟩
end Up
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
