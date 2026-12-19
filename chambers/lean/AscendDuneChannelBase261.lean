import AscendDuneChannelBack261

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

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

structure Base (c:Params) : Prop where
  low:c.q<1/3
  under:c.A<Balance.m₀ c
theorem Base.holds (h:Base c):Balance.Stable c false:=by
  refine ⟨?_,?_⟩
  · change 0<3*(1-c.q)-2;linarith only [h.low]
  simpa [sign] using (sub_nonpos.mpr h.under.le)
theorem Base.score (h:Base c) (hu:Rest c) (ht:c.θ≤0): Hopf.first (model c) (vertex c)*sign false<0:=by
  have he:= (lt_div_iff₀ hu.left).mp h.under
  have hk:=hu.toSun.k_pos
  have hg:Ascend.score c<0:=by
    unfold Ascend.score
    linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr he) hu.away,
      mul_nonpos_of_nonneg_of_nonpos (show 0≤c.k*(1+c.A)^2 by positivity) ht]
  simp only [sign,Bool.false_eq_true,↓reduceIte,mul_one]
  exact neg_of_mul_neg_right (hu.first.trans_lt (mul_neg_of_pos_of_neg hu.pos hg)) (pow_nonneg hu.freq_pos.le 3)
theorem safe_weak (h:Good (param v)) (hx:Touch n b f v) (hv:v.2.2.2=0)
    (ht:(param v).θ≤0) (hs:¬circuit (model (param v))) (hm:Mismatch (param v)):
    Hopf.Clean (model (param v)) (vertex (param v)):=by
  have hr:=h.sheet hv
  have hh:Hard (param v) (vertex (param v)):=fun _ hc=>(Equal.top_miss h.toSun.range hm hc.periodic hc.upper).elim
  have he:=h.simple hr.pole hs hh (weak_back h ht hr.pole)
  have hu:=h.top (m:=vertex (param v)) hr.pos (hx.size h hr.pos he).1
  refine ⟨he.zero,he.positive,he.trace,he.simple,he.infinite,he.nocircuit,?_,he.only⟩
  intro z T hT
  have hg:=hT.projects
  rw [model_field] at hg
  exact Equal.top_miss h.toSun.range hm hg (hu hg)
theorem nurture (h:Good (param v)) (hx:Touch 1 false f v) (hv:v.2.2.2=0)
    (ht:(param v).θ≤0) (hs:¬circuit (model (param v))) (ha:Base (param v)):Nurture 1 false v:=by
  have hr:=h.sheet hv
  have hh:=weak_miss h.toSun ht hr.pole h.away ha.holds
  exact h.parent hv (safe_weak h hx hv ht hs hh) (ha.score hr ht)
theorem hot (h:Nurture 1 false (codeP c)) (hr:Rest c) (ha:0<x):
    ∃d∈Ioo 0 x,Rig 1 false (cool c d):=by
  obtain ⟨d,hd,hs⟩:=((show ∀ᶠd in 𝓝[>] (0:ℝ),d∈Ioo 0 x from Ioo_mem_nhdsGT ha).and
    (((cool_reg c).eventually h).filter_mono nhdsWithin_le_nhds)).exists
  have hh:=hs (show side false (codeP (cool c d)).2.2.2 by rw [hr.cool_height];exact hd.1)
  exact ⟨d,hd,by simpa only [Shelf.recover] using hh⟩
end Channel

end Chambers.Ascend.Dune
