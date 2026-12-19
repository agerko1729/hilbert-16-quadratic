import ZephyrCliffTravel261
import AscendDuneMesaTravel261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}

open Course (Lift pace)

variable {g:ℝ→ChartZ}
theorem deny (h:Backing 1 true p m z) (u:Tent p) (hv:0<Flight.run p (u.tangent m.2) m.2):False:=by
  let w:=h.toSun.bay h.pure h.up h.zero
  apply no_tent w h.pure h.rises u
  change 0<u.path m.2-m.1
  apply pos_of_mul_pos_left _ h.up.le
  rw [←u.span_eq _ h.up,u.span_run,←evalu,h.zero,Prod.snd_zero,sub_zero]
  exact hv
theorem forbid (h:Good (param (g t))) (hc:ContinuousAt g t) (d:Base) (hq:∀s,(g s).1.1=(g t).1.1)
    (he:∀u:Flight (param (g t)),∃l:Lift u,∀ᶠx in 𝓝[<] t,∀y,0<y→
      l.load (param (g x)) (pace (param ∘ g) d t x) y<0):Prior g t:=by
  rintro hw ⟨u⟩
  obtain ⟨l,hl⟩:=he u
  obtain ⟨m,hm,hp⟩:=h.toSun.forward
  have hg:=Mesa.sharp h.toSun h hp hm l d
  rw [Shelf.record] at hg
  obtain ⟨s,⟨a,z,hb⟩,hs,ht⟩:=(hw.and (hl.and ((hc.eventually hg).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,hv⟩:=Glen.make l hb.toSun (hq s) hs
  apply deny hb v
  rw [hv]
  exact ht _ ⟨hb.good,fun e=>(regular_iff _).mp hb.live (.inr (.inr (.inr e))),hb.zero,hb.up⟩ hb.pure
theorem pressure {k:Skies.Median.Haven.Hazel.Data} (h:Good (param (g t))) (hc:ContinuousAt g t)
    (hv:Skies.Median.Haven.Hazel.Track (param ∘ g) k t) (hk:Skies.Median.Haven.Hazel.pushes (param (g t)) k):Prior g t:=by
  apply forbid h hc (Skies.Median.Haven.Hazel.bare k) hv.q
  intro u
  obtain ⟨l,r,hr,he⟩:=hk u
  exact ⟨l,hv.trend l hr he⟩
end Chambers.Ascend.Dune.Zephyr.Cliff