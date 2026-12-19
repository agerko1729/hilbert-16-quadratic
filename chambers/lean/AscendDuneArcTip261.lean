import AscendDuneKnitEnd261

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

theorem long (h:FullBox p b) {G:Orbit}{Q:ℝ→ℝ}
    (hg:G⊆upperHalfPlane) (hr:ReturnAt p.field G Q x) (hd:1≤deriv Q x)
    (ha:p.A≤ idx p):∃z∈G,idx p<z.2:=by
  obtain ⟨L,rfl,d,he⟩:=Saddle.flights_of_return h.hp hg hr
  refine ⟨L.z d.b,mem_range_self _,?_⟩
  change idx p<d.hi
  by_contra! hv
  rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonneg] at hd
  let z:=d.paired h.hp
  let v:=Positive.Flights.of_saddle z
  let w:=v.wings h.toRepresents
  have hr:b.k/b.q=idx p:=by simp [Positive.Profile.k,h.q,index,Params.k]
  have ht:∀x∈Ioc 0 (min v.i.h v.e.h),w.r x≤b.k/b.q:=by
    intro x hx
    rw [hr]
    have ht:x≤Saddle.height p d.hi:=hx.2.trans (min_le_right _ _)
    have hw:=z.right x ⟨hx.1,ht⟩
    change z.n x≤ idx p
    apply le_trans _ hv
    by_contra! hm
    exact ht.not_gt ((Saddle.height_mono p h.hp d.middle.2.le hw.1.le hm).trans_eq hw.2)
  exact hd.not_gt (w.narrow_duration ht v.common (by rw [h.A,hr];exact ha))

structure Red (p:Params) (m:Plane) (x:ℝ):Prop where
  edge:Cross p m x
  kink:0≤deriv (Δ p m) x
  hot:0<p.field.trace m
namespace Red
variable (j:Red p m x)
include j
theorem above (hp:p.saddleRange):p.A<m.2:=by
  have ht:=j.hot
  rw [Params.mark_trace hp j.edge.pos j.edge.zero,Params.h,div_pos_iff_of_pos_right j.edge.pos] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ht (by linarith [j.edge.pos]))
theorem box (hp:LargerSide p) (hb:0≤p.β):∃b,FullBox p b:=
  let h:=Channel.box hp hb j.hot j.edge j.kink
  ⟨h.choose,h.choose_spec.1⟩
theorem short (h:FullBox p b):Short p:=by
  obtain ⟨G,P,r,hg,hs,hr,hd⟩:=middle j.edge j.kink
  exact fun _ hy=>h.projection hg hr hd j.edge.zero (j.above h.hp).le hs hy
end Red
end Arc
end Arch

end Chambers.Ascend.Dune
