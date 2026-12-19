import ZephyrWaveTorch261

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
structure Stone (f:Coeff) (p:Params) (m:Plane) (x:ℝ):Prop extends Good p where
  small:Basin.Area p
  calm:¬circuit (model p)
  cold:p.field.trace m<0
  hit:Cross p m x
  flat:deriv (Δ p m) x=0
  foot:beneath f p
namespace Stone
variable (h:Stone f p m x)
include h
theorem shell:Shore p:=(rules h.toSun h.small h.hit h.cold h.flat.le).1
theorem peak:Peak p:=(rules h.toSun h.small h.hit h.cold h.flat.le).2
theorem touch:Touch 1 true f (codeP p):=attached h.foot
theorem below:LowFold p m x:=by
  intro r hr hR
  by_contra! hn
  let hx:=h.hit
  obtain ⟨a⟩:=Arch.Arc.Loom.scene h.toSun hx.pos hx.zero (Braid.positive h.toSun h.small hx.pos hx.zero)
  have hs:Duets.Stem p m x:=disk_return hx.periodic hx.surrounds hx.zero (horiz p) hx.ray.pos hx.launch_mem
  have hk:Duets.Span (param (codeP p)) (a.mark (codeP p)) r x:=by simpa [a.point] using hs.part hr
  have hz:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point] using hx.zero
  have hpos:0<(a.mark (codeP p)).2:=by rw [a.point];exact hx.pos
  have hn':0<Δ (param (codeP p)) (a.mark (codeP p)) r:=by simpa [a.point] using hn
  have hv:=Shelf.fixed_band h.left a.smooth hk hz
  have hp:=(Shelf.fixed_ray h.left a.smooth (hk r ⟨le_rfl,hR.le⟩) hz).eventually_mem (Ioi_mem_nhds hn')
  have hS:∀ᶠt in 𝓝[<] (0:ℝ),0<(a.mark (codeP (cool p t))).2∧(cool p t).field.eval (a.mark (codeP (cool p t)))=0∧
      Duets.Span (cool p t) (a.mark (codeP (cool p t))) r x∧0<Δ (cool p t) (a.mark (codeP (cool p t))) r:=by
    have hT:=(cool_reg p).eventually ((a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hpos)).and (a.solved.and (hv.and hp)))
    simpa only [Shelf.recover,mem_Ioi,Duets.Span] using hT.filter_mono (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨t,ht,hn,hp,he,hg,hs⟩:=(h.foot.and ((earlier h.toSun a hx h.flat).and hS)).exists
  obtain ⟨z,b,k⟩:=ht.1
  rw [k.toSun.upper_eq k.pure k.up k.zero hp he] at hn hg hs
  exact hn.not_ge (Brook.shallow k hg hR hs).le
end Stone
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
