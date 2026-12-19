import ZephyrSlopeRidgePay261
import AscendDuneRillFlow261
import AscendDuneBraidLimit261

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
theorem wall_rate (h:Sun p) (g:∀y∈Icc (-1:ℝ) 0,0≤Stream.Rill.floor p i y) (hy:y∈Ioo (-1:ℝ) 0) (hn:y≠0) (he:Stream.Rill.floor p i y=0):
    Stream.Rill.total p-Stream.P p y-Stream.Rill.weight i y= -Stream.Rill.H p/(p.A-y) ∧
    Rock.K p y= 2*i.2*y*Stream.Rill.weight i y + Stream.Rill.H p/(p.A-y)^2:=by
  let F:=fun t=>(p.A-t)*(Stream.Rill.total p-Stream.P p t-Stream.Rill.weight i t)+Stream.Rill.H p
  have hh (t:ℝ) (ht:t≠0):Stream.Rill.floor p i t=F t*t^2:=by rw [floor_value h ht,force' h ht];unfold F;ring
  rw [hh _ hn,mul_eq_zero] at he
  have hv:=he.resolve_right (pow_ne_zero _ hn)
  have hm:IsLocalMin F y:=by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2,continuousAt_id.eventually_ne hn] with t ht hs
    rw [hv]
    have he:=g _ (Ioo_subset_Icc_self ht)
    change t≠0 at hs
    rw [hh t hs] at he
    exact nonneg_of_mul_nonneg_left he (sq_pos_of_ne_zero hs)
  have hd:=(((hasDerivAt_id' y).const_sub p.A).fun_mul (((Stream.Rill.PD p hn).const_sub (Stream.Rill.total p)).fun_sub (weightD i y))).add_const (Stream.Rill.H p)
  have hu:=hd.deriv.symm.trans hm.deriv_eq_zero
  have hA:=sub_pos.mpr (hy.2.trans h.pos)
  have ha:Stream.Rill.total p-Stream.P p y-Stream.Rill.weight i y= -Stream.Rill.H p/(p.A-y):=(eq_div_iff hA.ne').mpr (by unfold F at hv;linarith only [hv])
  refine ⟨ha,?_⟩
  rw [ha] at hu
  field_simp at hu ⊢
  linarith only [hu]
theorem reaction (h:Sun p) (g:∀y∈Icc (-1:ℝ) 0,0≤Stream.Rill.floor p i y) (hy:y∈Ioo (-1:ℝ) 0) (hn:y≠0) (he:Stream.Rill.floor p i y=0) (s t:ℝ):
    responseG p i (Stream.Rill.wind p s t) y=(2*i.2*y^2*(1+y)-p.k*(1+p.A)+y)/(1+p.A)*Stream.Rill.weight i y+
      Stream.Rill.H p*Stream.Rill.tip p y-s*y+t:=by
  obtain ⟨hu,hk⟩:=wall_rate h g hy hn he
  have hr:=Stream.Rill.response h (Stream.Rill.total p) hn
  rw [hk,show Stream.Rill.total p-Stream.P p y= -Stream.Rill.H p/(p.A-y)+Stream.Rill.weight i y from sub_eq_iff_eq_add.mp hu] at hr
  unfold responseG Stream.Rill.wind Stream.Rill.climb
  rw [tip_value h (hy.2.trans h.pos),show Stream.Rill.total p-Stream.Rill.weight i y-Stream.P p y= -Stream.Rill.H p/(p.A-y) by linarith only [hu]]
  dsimp only
  have hp:=h.pos
  have hv:=sub_pos.mpr (hy.2.trans h.pos)
  field_simp at hr ⊢
  linarith only [hr]


end Tidepool

end Zephyr
end Chambers.Ascend.Dune
