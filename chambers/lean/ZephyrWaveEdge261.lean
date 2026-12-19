import ZephyrWaveBluff261
import ZephyrCliffEnd261
import AscendDuneRillEnd261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
variable {a:Scene p m}
namespace NearStone
variable (h:NearStone f p x)
include h
theorem touch:Touch 1 true f (codeP p):=by
  by_contra hn
  obtain ⟨_,⟨m,hm⟩,hz⟩:=(h.and_eventually (continuousAt_fst.eventually ((Arch.Arc.Loom.touch_closed 1 true f).isOpen_compl.mem_nhds hn))).exists
  exact hz (by simpa using hm.touch)
theorem tracks (a:Scene p m) (hp:0<m.2):∃ᶠz:Shelf.Site×ℝ in 𝓝 (codeP p,x),Stone f (param z.1) (a.mark z.1) z.2:=by
  have hh:∀ᶠz in 𝓝 (codeP p),0<(a.mark z).2:=a.smooth.continuousAt.snd.eventually_const_lt (by simpa [a.point])
  refine (h.and_eventually (continuousAt_fst.eventually (hh.and a.solved))).mono ?_
  rintro z ⟨⟨b,hb⟩,hp,hz⟩
  rw [←hb.toSun.upper_eq hb.pure hp hz hb.hit.pos hb.hit.zero]
  exact hb
theorem stable (a:Scene p m) (hp:Sun p) (hx:Cross p m x):deriv (Δ p m) x=0:=by
  have hs:AnalyticAt ℝ a.gap (codeP p,x):=(a.reg hp hx.ray hx.zero).1
  have hd:ContinuousAt a.slope (codeP p,x):=hs.fderiv.continuousAt.clm_apply continuousAt_const
  rw [a.slope_here hs]
  by_contra hn
  obtain ⟨z,hz,hk,hl⟩:=((h.tracks a hx.pos).and_eventually ((hd.eventually_ne hn).and hs.eventually_analyticAt)).exists
  exact hk ((a.slope_eq hl.differentiableAt).symm.trans hz.flat)
theorem low (a:Scene p m) (hp:Sun p) (hx:Cross p m x):LowFold p m x:=by
  intro y hy ht
  by_contra! hn
  have hr:=disk_return hx.periodic hx.surrounds hx.zero (horiz p) hx.ray.pos hx.launch_mem y ⟨hy,ht.le⟩
  have hh:ContinuousAt (fun v:Shelf.Site×ℝ=>a.gap (v.1,y)) (codeP p,x):=
    (a.reg hp hr hx.zero).1.continuousAt.comp_of_eq (by fun_prop) rfl
  have hk:0<a.gap (codeP p,y):=by rwa [a.here]
  obtain ⟨z,hz,he,hu⟩:=((h.tracks a hx.pos).and_eventually
    ((hh.eventually_const_lt hk).and (continuousAt_snd.eventually_const_lt ht))).exists
  exact he.not_ge (hz.below _ hy hu)
end NearStone
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
