import ZephyrWaveWindow261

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
open Course (Lift Track pace)
theorem Stone.avoids (h:Stone f c m x) (u:Tent c) (hv:0<Flight.run c (u.tangent m.2) m.2) : False:=by
  obtain ⟨a,ha,hu,hz,_⟩:=Shelf.branch (v:=codeP c) (b:=m) h.left h.hit.pos (by simpa using h.hit.zero)
      (by simpa using Braid.positive h.toSun h.small h.hit.pos h.hit.zero)
  have hf:0<u.span (a (codeP c)):=by
    rw [ha,u.span_run,←evalu,h.hit.zero,Prod.snd_zero,sub_zero]
    exact hv
  have hg:0<(a (codeP c)).2:=by rw [ha];exact h.hit.pos
  have hm:∀ᶠ w in 𝓝 (codeP c),0<(a w).2 ∧ 0<u.span (a w):=
    (hu.continuousAt.snd.eventually_mem (Ioi_mem_nhds hg)).and
      (((u.span_cont _ hg).comp hu.continuousAt).eventually_mem (Ioi_mem_nhds hf))
  obtain ⟨d,hd,hh,he,hm⟩:=((show ∀ᶠd in 𝓝[<] (0:ℝ),d<0 from self_mem_nhdsWithin).and
    (h.foot.and (((cool_reg c).eventually (hz.and hm)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨m,z,hs⟩:=hh.1
  rw [Shelf.recover] at he
  have hh:=hs.toSun.upper_eq hs.pure hm.1 he hs.up hs.zero
  rw [←hh] at hm
  let w:=hs.toSun.bay hs.pure hs.up hs.zero
  let v:=Glen.dropTent u hd hs.toSun
  have hi:0<w.tent v:=by
    change 0<u.path m.2-m.1
    have hv:=hm.2
    rw [u.span_eq _ hs.up] at hv
    exact pos_of_mul_pos_left hv hs.up.le
  exact no_tent w hs.pure hs.rises v hi

theorem avoid {g:ℝ→Params} {d:Base} {a r:ℝ} (h:Track g d a t) {u:Flight (g t)} (l:Lift u) (hp:Good (g t))
    (hr:0<r) (he:∀y,0<y → r*(1+y)≤l.act d y)
    (hh:∃ᶠx in 𝓝[<] t,∃m y,Stone f (g x) m y):False:=by
  obtain ⟨m,hz,hy⟩:=hp.toSun.forward
  obtain ⟨x,⟨m,y,hw⟩,hx,hh⟩:=(hh.and_eventually ((l.trend h (.inl rfl) hr (by simpa only [one_mul] using he)).and
    ((Arch.Arc.Loom.Wall.above h l hy hz hp).filter_mono nhdsWithin_le_nhds))).exists
  let w:Still (g x) m:=⟨hw.toGood,hw.calm,hw.hit.zero,hw.hit.pos⟩
  obtain ⟨v,hv⟩:=Glen.make l w.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  apply hw.avoids v
  rw [hv]
  exact hh _ w
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
