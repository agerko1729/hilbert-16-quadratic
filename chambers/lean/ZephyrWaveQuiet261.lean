import ZephyrWaveAhead261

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
structure Quiet (p:Params) (m:Plane) (x:ℝ):Prop extends Good p where
  small:Basin.Area p
  calm:¬circuit (model p)
  cold:p.field.trace m<0
  hit:Cross p m x
  flat:deriv (Δ p m) x=0
  low:LowFold p m x
namespace Quiet
variable (h:Quiet p m x) (a:Scene p m)
include h
theorem stable:Still p m:=⟨h.toGood,h.calm,h.hit.zero,h.hit.pos⟩
theorem visible:∀ᶠw in 𝓝 (codeP p),Still (param w) (a.mark w)∧Top (param w)∧(param w).field.trace (a.mark w)<0:=by
  have ha:=a.smooth.continuousAt
  have hp:0<(codeP p).1.1:=h.left
  have h₁:ContinuousAt (fun v:Shelf.Site=>(param v).field.trace (a.mark v)) (codeP p):=by
    simp only [Shelf.form,Params.field,Field.trace,Poly.dx,Poly.dy];fun_prop (disch:=positivity)
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using h.stable
  have hk:Top (param (codeP p)):=by simpa using Braid.top h.toGood h.small
  filter_upwards [he.near ha,he.toGood.top_near hk he.safe,a.solved,
    h₁.eventually_mem (Iio_mem_nhds (by simpa [a.point] using h.cold))] with w hw hk hz ht
  exact ⟨hw hz,hk,ht⟩
theorem near_root {V:Set ℝ} (hv:V∈𝓝 x):
    ∀ᶠw in 𝓝 (codeP p),∀y,Cross (param w) (a.mark w) y→deriv (Δ (param w) (a.mark w)) y=0→y∈V:=by
  apply a.robust (Q:=fun w=>deriv (Δ (param w.1) (a.mark w.1)) w.2=0→w.2∈V) h.stable h.cold.ne
  intro y hy
  by_cases hz:deriv (Δ p m) y=0
  · have hu:=unique_neutral h.toSun h.small h.hit h.flat h.cold hy hz
    subst y
    exact (continuousAt_snd.eventually_mem hv).mono fun _ ht _=>ht
  have hs:AnalyticAt ℝ a.gap (codeP p,y):=(a.reg h.toSun hy.ray hy.zero).1
  have hd:ContinuousAt a.slope (codeP p,y):=hs.fderiv.continuousAt.clm_apply continuousAt_const
  filter_upwards [hd.eventually_ne ((a.slope_here hs).symm.trans_ne hz),hs.eventually_analyticAt] with w hw hh he
  exact (hw ((a.slope_eq hh.differentiableAt).symm.trans he)).elim
theorem order:iteratedDeriv 2 (Δ p m) x<0 ∨ 0< iteratedDeriv 3 (Δ p m) x:=by
  rcases (bend_nonpos h.hit h.flat h.low).lt_or_eq with hh|hh
  · exact .inl hh
  have h₂:Triple (Δ p m) 0 (x+1) x:=⟨⟨⟨⟨h.hit.ray.pos,lt_add_one _⟩,sub_eq_zero.mpr h.hit.fix⟩,h.flat⟩,hh⟩
  exact .inr (sink_cubic (Braid.admissible h.toSun h.small h.hit h.cold h.flat.le) (Braid.ordinary h.toSun)
    ⟨enclosed_good h.hit.surrounds h.hit.zero,h.cold⟩ h.hit.pos h.hit.ray h₂)
end Quiet
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
