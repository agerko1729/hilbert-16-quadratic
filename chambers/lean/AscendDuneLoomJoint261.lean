import AscendDuneLoomTurn261
import AscendDuneLoomSpan261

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

variable {a:Scene p m}
theorem box_good (h:FullBox p b) (w:LargerSide p) (hs:Short p):Good p:=by
  obtain ⟨z,hz,hy⟩:=Duets.find_zero w.mirror
  have he:=(p.flipped.flipConjugacy w.mirror.pos.ne').equilibrium hz
  change p.flipped.flipped.field.eval (p.flipped.flipPoint z)=0 at he
  rw [p.flipped_flipped w.pos.ne'] at he
  exact ⟨sky w,h.pure w hs,h.beta,_,div_neg_of_neg_of_pos (neg_neg_of_pos hy) w.mirror.pos,he⟩
structure Jointly (n:ℕ) (f:Coeff) (p:Params) (m:Plane) (x:ℝ):Prop extends Bend p m x where
  safe:¬circuit (model p)
  touch:Touch n false f (codeP p)
theorem Bend.good (h:Bend p m x):Good p:=by
  obtain ⟨_,hb⟩:=h.toRed.box h.side h.beta.le
  exact box_good hb h.side (h.toRed.short hb)
theorem Jointly.still (h:Jointly n f p m x):Still p m:=⟨h.toBend.good,h.safe,h.edge.zero,h.edge.pos⟩
theorem Jointly.top (h:Jointly n f p m x):Top p:=by
  obtain ⟨_,hb⟩:=h.toRed.box h.side h.beta.le
  have hh:LowerHard p:=fun _ _ hg hz he hs=>hb.back hg hz he hs
  simpa using Channel.shelter (by simpa using h.toBend.good) (by simpa using hh) h.touch
theorem Jointly.hitch (h:Jointly 1 f p m x):Hitch f p m x:=
  ⟨⟨h.toBend.good,h.side.theta,h.touch,h.safe,h.top.lower⟩,h.hot,h.edge,h.flat⟩
theorem jointly (h:Hitch f p m x) (hb:iteratedDeriv 2 (Δ p m) x≠0):Jointly 1 f p m x:=
  ⟨⟨⟨h.edge,h.flat.ge,h.hot⟩,h.toSun.large h.angle,h.away,h.flat,hb⟩,h.safe,h.touch⟩

theorem Fold.window (k:Fold a x) (h:Jointly n f p m x):Window n false f k.value (codeP p):=by
  refine ⟨h.touch,k.zero h.toBend,k.reg h.toBend,(k.passes h.toBend).ne',?_⟩
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using h.still
  have hg:0<(codeP p).2.2.2:=(wide_alpha h.side).mp (alpha h.toRed h.side)
  filter_upwards [he.near a.smooth.continuousAt,he.toGood.top_near (by simpa using h.top) he.safe,
    k.nearby h.toBend,k.isolates h.toBend h.still,a.solved,
    continuousAt_snd.snd.snd.eventually_mem (Ioi_mem_nhds hg),
    Shelf.valid (v:=codeP p) (by simpa using h.side) (by simpa using h.beta)] with w H hT hh hk hz hH hs
  constructor
  · intro ht hr
    exact (Duets.regular_cross hr.live (hh ht).edge) (hh ht).flat
  intro hv ht
  have hV:=H hz
  have hW:0<(param w).R (param w).A:=by rw [height_eq hs.1.hp,Shelf.height_form];exact hH
  refine Channel.coax hV.toGood hs.1.theta hW hV.safe ?_ hT.lower (by simpa using ht)
  intro z hy he _ r hX hd
  have hh:=hV.toSun.upper_eq hV.pure hV.upper hz hy he
  subst z
  have hK:=hk r hX hd
  apply hv
  change Δ (param w) (a.mark w) (k.turn w)=0
  rw [hK];exact sub_eq_zero.mpr hX.fix

theorem Jointly.near (h:Jointly n f p m x):
    ∀ᶠw in 𝓝 (codeP p),∀m x,Bend (param w) m x→Jointly n f (param w) m x:=by
  have h₀:=h.still
  obtain ⟨a⟩:=scene h₀.toSun h.edge.pos h.edge.zero ((determinant ..).trans_gt (h₀.pure _ ((evalu ..).symm.trans h.edge.zero)))
  obtain ⟨k⟩:=fold h.toBend a
  have he:Still (param (codeP p)) (a.mark (codeP p)):=by simpa [a.point] using h₀
  filter_upwards [he.near a.smooth.continuousAt,a.solved,(k.window h).walk,k.isolates h.toBend h₀] with w he hz ht hK m x hm
  have hV:=he hz
  refine ⟨hm,hV.safe,?_⟩
  rw [Shelf.record]
  apply ht
  have he:=hV.toSun.upper_eq hV.pure hV.upper hz hm.edge.pos hm.edge.zero
  subst m
  change Δ (param w) (a.mark w) (k.turn w)=0
  rw [hK x hm.edge hm.flat];exact sub_eq_zero.mpr hm.edge.fix
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
