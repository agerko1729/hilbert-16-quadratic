import AscendDuneRidgePower261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream.Lowland
variable {t s l:ℝ}

open Bautin.Sky.Press (V leaning)
local notation "V" => Bautin.Sky.Press.V
open Bautin.Sky.Pull (edited)
variable {g:ℝ→Params}
theorem breach (u:Flight (g x)) (hr:Rest (g x)) (h:Correct g x)
    (hq:∀t,(g t).q=(g x).q)
    (hl:∀ᶠt in 𝓝[>] x,Land f (g t) ∧ 0<(g t).θ ∧ (g t).α=0):False:=by
  have hf:=h.moveD.continuousAt
  have hu:ContinuousAt (fun t=>u.tangent (g t).A) x:=(u.tangent_rate hr.pos).continuousAt.comp (f:=fun t=>(g t).A) h.rateA.continuousAt
  have hv:ContinuousAt (fun t=>leaning u 0 (g t).A) x:=
    (Bautin.Sky.Press.sun_rate u hr.toSun hr.flat hr.pos 0).continuousAt.comp (f:=fun t=>(g t).A) h.rateA.continuousAt
  have hm:ContinuousAt (fun t=>edited u.tangent (leaning u 0) (move g x t) (g t).A) x:=hu.add (hf.mul hv)
  let J (t:ℝ):=Flight.run (g t) (edited u.tangent (leaning u 0) (move g x t) (g t).A) (g t).A
  have hu:ContinuousAt J x:=by
    have ha:=h.rateA.continuousAt
    have hq':ContinuousAt (fun t=>(g t).q) x:=by rw [show (fun t=>(g t).q)=fun _=>(g x).q from funext hq];fun_prop
    have hp:=hr.left
    unfold J Flight.run Bautin.Sky.off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have hb:0<J x:=by simpa only [J,edited,move,sub_self,zero_div,zero_mul,add_zero] using u.run_pos hr.pos
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Press.ridge u hr.toSun hr.flat
  obtain ⟨t,⟨hh,ht,he⟩,hp,hb⟩:=(hl.and ((h.power M).and ((hu.eventually_mem (Ioi_mem_nhds hb)).filter_mono nhdsWithin_le_nhds))).exists
  have ha:(g t).A=(g x).A+move g x t*(V (g x)).1:=by unfold move;rw [div_mul_cancel₀ _ h.live];ring
  obtain ⟨a,ha⟩:=hM _ _ hh.toSun (hq _) ha (fun y _=>hp y)
  apply hh.avoids he ht a
  rw [ha];exact hb
end Stream.Lowland

end Chambers.Ascend.Dune
