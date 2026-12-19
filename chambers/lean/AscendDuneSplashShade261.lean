import AscendDuneSplashPrior261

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

open Bautin.Sky (Canopy)
def Dark (p:Params):=∃m,∃w:Well p m,Pure (model p) ∧ ∀u:Canopy p,w.canopy u≤0
theorem shade (hp:Rig 2 false p) (ht:p.θ<0):Dark p ∧ Dark p.flipped:=by
  obtain ⟨m,z,h⟩:=hp
  refine ⟨⟨m,h.toSun.well ht h.pure h.up h.zero,h.pure,fun u=>le_of_not_gt (no_canopy _ h.pure h.rises₂ u)⟩,?_⟩
  obtain ⟨a,ha,hz⟩:=h.good.back_well ht
  have hf:Pure (model p.flipped):=(h.toSun.large ht).pure_back h.pure
  refine ⟨a,ha,hf,fun u=>le_of_not_gt ?_⟩
  intro hu
  obtain ⟨x,hx⟩:=canopy_cycle ha hz u (ha.region.finite_fixed hf) hu
  exact h.toGlass.no_other ⟨_,strong_orbit hx.periodic hx.zero (horiz _) hz.ne' hx.surrounds⟩ hx.pos

def shadow (p:Params):=∃ᶠv in 𝓝 (codeP p),(param v).q=p.q ∧ Dark (param v)
theorem sharp {u:Flight p} (h:Sun p) (w:Well p m) (l:Lift u) (d:Base):
    ∀ᶠz in 𝓝 (codeP p),∀m,Well (param z) m → Pure (model (param z)) →
      0<Flight.run (param z) (l.left (delta p (param z) d) m.2) m.2:=by
  obtain ⟨a⟩:=scene h w.upper w.zero w.positive
  have hy:0<(a.mark (codeP p)).2:=by rw [a.point];exact w.upper
  let J:=fun z=>Flight.run (param z) (l.left (delta p (param z) d) (a.mark z).2) (a.mark z).2
  have hr:ContinuousAt J (codeP p):=by
    have hc:=a.smooth.continuousAt.snd
    have hD:Continuous (fun z=>delta p (param z) d):=by unfold delta Shelf.form;fun_prop
    have hm:ContinuousAt (fun z=>l.left (delta p (param z) d) (a.mark z).2) (codeP p):=
      ((u.tangent_rate hy).continuousAt.comp (f:=fun z=>(a.mark z).2) hc).add
        (hD.continuousAt.mul ((l.slope _ hy).continuousAt.comp (f:=fun z=>(a.mark z).2) hc))
    have he:Continuous (fun z=>(param z).q):=continuous_fst.fst
    have ha:Continuous (fun z=>(param z).A):=continuous_snd.fst
    have hq:0<(param (codeP p)).q:=h.left
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have hb:0<J (codeP p):=by simpa [J,delta,Lift.left,Bautin.Sky.Pull.edited] using u.run_pos hy
  filter_upwards [a.solved,a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy),hr.eventually_mem (Ioi_mem_nhds hb)]
    with v hv hv' ht m hw hh
  rw [(sky hw.region).upper_eq hh hv' hv hw.upper hw.zero]
  exact ht

theorem base_cont {w:Shelf.Site} (h:0<(param w).q):ContinuousAt (bp ∘ param) w:=by
  change 0<w.1.1 at h
  unfold Function.comp Shelf.form Ascend.base;dsimp;fun_prop (disch:=positivity)
theorem Travel.code (h:Travel g d k a t):ContinuousAt (fun s=>codeP (g s)) t:=by
  have hg:=h.hold.code
  have he:(fun s=>codeP (g s))=(fun s=>(((g t).q,(g s).C),(codeP (frozen g t s)).2.1,
    (codeP (frozen g t s)).2.2.1,(codeP (frozen g t s)).2.2.2+((g s).C-(g t).C)*(g s).A^2)):=by
    funext s
    have hq:(g s).q=(g t).q:=h.hold.q s
    simp only [Shelf.code,Ascend.height,ceiling,Ascend.base,frozen,Params.t,hq]
    congr 3;ring
  rw [he]
  have hA:ContinuousAt (fun x=>(g x).A) t:=h.hold.A.continuousAt
  have hc:=h.C.continuousAt
  exact (continuousAt_const.prodMk hc).prodMk (hg.snd.fst.prodMk (hg.snd.snd.fst.prodMk
    (hg.snd.snd.snd.add ((hc.sub continuousAt_const).mul (hA.pow 2)))))
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
