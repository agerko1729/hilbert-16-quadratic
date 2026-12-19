import AscendDuneKnobIsles261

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
variable {a H}
namespace Isles
variable (h:Isles a H u)
include h
theorem fired (he:grade (fit p u.2)<0) (ht:Touch 1 false f (map p u.2)):htP p u.2≠0:=by
  intro hz
  let c:=fit p u.2
  have hp:c.α=0:=by
    have he:c.R c.A=0:=(height_eq h.side.hp).trans hz
    rw [Params.α,he,neg_zero,zero_div]
  have hc:=h.good.rest hp
  have hF:Focused c:=⟨Arch.rest hc h.side.theta,hc.positive⟩
  have hG:Ascend.score c<0:=(Shelf.grade_eq hF).symm.trans_lt he
  have ha:a.map u.2=vertex c:=h.good.toSun.upper_eq h.good.pure (m:=vertex c) hc.pos hc.zero h.upper h.live
  obtain ⟨s,hs,_,hS,he⟩:=h.outer
  rw [ha] at hS he
  exact he.not_ge (basement h.good hp hG ht hs hS)

theorem radial (hr:0<u.1) (hz:normGap a H u=0):
    deriv (Δ (fit p u.2) (a.map u.2)) u.1=u.1 * col (normGap a H) rad u:=by
  let v:=fun r:ℝ=>(r,u.2)
  have he:v u.1=u:=rfl
  have hd:HasDerivAt v rad u.1:=(hasDerivAt_id' _).prodMk (hasDerivAt_const ..)
  have hV:HasDerivAt (normGap a H ∘ v) (col (normGap a H) rad u) u.1:=
    h.smooth.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hd he.symm
  have hh:Δ (fit p u.2) (a.map u.2)=ᶠ[𝓝 u.1] fun r=>r*normGap a H (v r):=by
    filter_upwards [hd.continuousAt.eventually h.matchP,Ioi_mem_nhds hr] with r hh hr
    exact hh hr
  simpa [he,hz] using (((hasDerivAt_id' _).fun_mul hV).congr_of_eventuallyEq hh).deriv

theorem flat (j:Jointly 1 f (fit p u.2) m u.1):col (normGap a H) rad u=0:=by
  have hm:=h.good.toSun.upper_eq h.good.pure h.upper h.live j.edge.pos j.edge.zero
  subst m
  have hw:=h.radial j.edge.ray.pos (h.hit j.edge)
  exact (mul_eq_zero.mp (hw.symm.trans j.flat)).resolve_left j.edge.ray.pos.ne'
theorem strong (hh:Touch 1 false f (map p u.2)) (hr:0≤u.1) (hy:0≤htP p u.2)
    (he:grade (fit p u.2)<0) (hz:normGap a H u=0) (hd:col (normGap a H) rad u=0):
    Bend (fit p u.2) (a.map u.2) u.1 ∧ Right (fit p u.2) (a.map u.2) u.1 (-1):=by
  have hy:=hy.lt_of_ne' (h.fired he hh)
  have hr:=hr.lt_of_ne' (fun hp=>hy.ne' (h.down hp hz))
  obtain ⟨s,_,hx,hS,_⟩:=h.outer
  have hX:Cross (fit p u.2) (a.map u.2) u.1:=by
    have he:=h.matchP.self_of_nhds hr
    rw [hz,mul_zero] at he
    exact ⟨h.live,h.upper,hS _ ⟨hr,hx.le⟩,sub_eq_zero.mp he⟩
  have hD:deriv (Δ (fit p u.2) (a.map u.2)) u.1=0:=by rw [h.radial hr hz,hd,mul_zero]
  have hT:0<(fit p u.2).field.trace (a.map u.2):=h.good.heat (b:=false) h.upper h.live ((height_eq h.side.hp).trans_gt hy)
  have hs:Red (fit p u.2) (a.map u.2) u.1:=⟨hX,hD.ge,hT⟩
  have hv:=h.high hs hh hD
  exact ⟨⟨hs,h.side,h.good.away,hD,hv.ne'⟩,by simpa [Right]⟩
end Isles
theorem thread_eq (hi:∀ᶠv in 𝓝 u,Isles a H v) (hr:0<u.1) (hy:0<m.2) (k:Thread (fit p u.2) m):
    k.val=ᶠ[𝓝 u] fun z=>z.1*normGap a H z:=by
  have hp:0<(k.mark u.2).2:=by
    have he:k.mark u.2=m:=k.point
    rw [he];exact hy
  have hh:Tendsto Prod.snd (𝓝 u) (𝓝 (bp (fit p u.2))) :=continuousAt_snd
  filter_upwards [hi,hh.eventually k.solved,hh.eventually (k.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hp)),
    continuousAt_fst.eventually_mem (Ioi_mem_nhds hr)] with v hw hv hy hr
  have he:=hw.good.toSun.upper_eq hw.good.pure hw.upper hw.live hy hv
  rw [Load.Thread.val,he]
  exact hw.matchP.self_of_nhds hr

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
