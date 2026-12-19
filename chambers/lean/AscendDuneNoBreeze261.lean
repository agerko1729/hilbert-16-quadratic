import AscendDuneSway261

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

namespace Stream
open Bautin.Sky (Lee)
def liftLee (u:Lee c) (ht:0<x) (hs:Sun (cool c x)) : Lee (cool c x):=by
  refine ⟨hs,u.s,u.small,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩
  intro y hy
  have hh:=u.strict y hy
  change u.ratioTerm y*Flight.run c (u.tangent y) y<Bautin.Sky.res (cool c x) (u.tangent y) y
  apply hh.trans
  unfold Bautin.Sky.res Params.k Bautin.Sky.dip Bautin.Sky.g Bautin.Sky.off cool
  dsimp;linarith only [ht]
theorem Land.avoids (h:Land f c) (he:c.α=0) (ht:0<c.θ)
    (u:Lee c) (hv:0<Flight.run c (u.tangent c.A) c.A) : False:=by
  have hr:=h.good.rest he
  have hh:Rest (param (codeP c)):=by simpa using hr
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch hh.left (b:=vertex (param (codeP c))) hh.pos hh.zero hh.positive
  rw [Shelf.recover] at ha
  have hf:0<u.span (a (codeP c)):=by
    rw [ha,u.span_run,←evalu,hr.zero,Prod.snd_zero,sub_zero]
    exact hv
  have hg:0<(a (codeP c)).2:=by rw [ha];exact h.pos
  have hm:∀ᶠ w in 𝓝 (codeP c),0<(a w).2 ∧ 0<u.span (a w):=
    (hu.continuousAt.snd.eventually_mem (Ioi_mem_nhds hg)).and
      (((u.span_cont _ hg).comp hu.continuousAt).eventually_mem (Ioi_mem_nhds hf))
  obtain ⟨d,hd,hh,he,hm⟩:=((Sheet.sign_freq false).and_eventually
    ((cool_reg c).eventually (h.sustains.and (hz.and hm)))).exists
  have hu:codeP (cool c d)∈cell false false:=⟨by rwa [hr.cool_height],by rwa [Shelf.recover]⟩
  obtain ⟨m,z,hs⟩:=hh hu
  rw [Shelf.recover] at he hs
  have hh:=hs.toSun.upper_eq hs.pure hm.1 he hs.up hs.zero
  rw [←hh] at hm
  let w:=hs.toSun.bay hs.pure hs.up hs.zero
  let v:=liftLee u hd hs.toSun
  have hi:0<w.lip v:=by
    change 0<u.path m.2-m.1
    have hv:=hm.2
    rw [u.span_eq _ hs.up] at hv
    exact pos_of_mul_pos_left hv hs.up.le
  exact no_lee w (Limit.simple_finite_fixed (fun _ he=>(hs.pure _ he).ne') hs.toSun.infinity) hs.falls v hi
end Stream

end Chambers.Ascend.Dune
