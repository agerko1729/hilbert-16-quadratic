import AscendDuneBasin261
import AscendDuneOutflow261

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
theorem Course.far (h:Course c) (ha:1≤c.A) (hy:c.A≤y) : slope c y<0 :=by
  have hp:=h.pos.trans_le hy
  have hq:=h.left
  have hn:=sub_nonpos.mpr ha
  have hv:=h.pos
  have he:=E_pos h.toSun
  have hd:D₁ c≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  have hg:V₁ c≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  have ht:=mul_neg_of_neg_of_pos h.down (show 0<1+2*y-c.A by linarith only [hy,hp])
  rw [speed h.toSun hp.ne']
  linarith only [hd,ht,div_nonpos_of_nonpos_of_nonneg hg (sq_nonneg y),show 0<2*c.A*E₁ c/y^3 by positivity,
    h.margin,mul_nonneg h.turn (add_pos zero_lt_one hv).le]

structure Trim (c:Params) : Prop extends Course c where
  focal : c.A<1 → 0<W₁ c ∧ 0<gauge c
theorem trim (h:Backing n false c m z) (hn:n≠0) (ht:0<c.θ):Trim c:=
  ⟨course h hn ht,fun hs=>short h hn ht hs.le⟩
theorem Trim.outflow (h:Trim c) (hy:c.A<y) (he:c.R y=0) : slope c y<0:=by
  rcases lt_or_ge c.A 1 with ha|ha
  swap;exact h.toCourse.far ha hy.le
  rcases le_total (U₁ c) 0 with hh|hh
  · exact h.toCourse.convex hh hy he
  obtain ⟨hb,hg⟩:=h.focal ha
  exact curved h.toSun hg hb hh hy.le
def Entry (c:Params):=(∀y,0<y→y<c.A→0<c.R y) ∧ (c.R c.A=0 → slope c c.A<0)
def Exit (c:Params):=∀y,-1≤y→y<0→0<c.R y
theorem Trim.bay (h:Trim c) (hp:Entry c) (hm:Exit c) : Good c:=by
  refine ⟨h.toSun,?_,h.away,h.toSun.rear⟩
  intro m he
  rw [←determinant]
  obtain ⟨hn,_,h₀,hz,_⟩ := station h.toSun ((evalu ..).trans he)
  rw [hz]
  rcases hn.lt_or_gt with hy|hy
  · have hv:m.2< -1 := lt_of_not_ge fun hh=>(hm _ hh hy).ne' h₀
    exact mul_pos (neg_pos.mpr hy) (h.toCourse.inflow hv h₀)
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos hy)
  rcases lt_trichotomy m.2 c.A with hh|hh|hh
  · exact ((hp.1 _ hy hh).ne' h₀).elim
  · rw [hh] at h₀ ⊢
    exact hp.2 h₀
  exact h.outflow hh h₀
theorem Course.arrive (h:Course c) (hp:P c c.A<c.β) (he:c.R c.A=0):slope c c.A<0:=by
  have hn:c.α=0:=by simp [Params.α,he]
  rw [rise h.toSun h.pos.ne',hn];linarith only [hp]
theorem Course.entry (h:Course c) (hl:0≤lo c):Entry c:=
  ⟨fun _ hy hh=>h.upper hl hy hh,h.arrive (h.level (by linarith only [h.pos]) le_rfl (front h.toSun hl h.pos))⟩
theorem Course.exit (h:Course c) (hu:0≤hi c):Exit c :=fun _ hh hv=>h.lower hu hh hv
end Stream

end Chambers.Ascend.Dune
