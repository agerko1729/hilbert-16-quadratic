import AscendDuneSpurSlow261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Slow
variable (h:Slow g d t)
include h
theorem flip (hp:0<(g t).A):Slow (fun x=>(g x).flipped) (fun x=>turned (g x) (d x)) t:=by
  have ha:ContinuousAt (fun x=>(g x).A) t:=h.base.fst
  have he:ContinuousAt (fun x=>(g x).e) t:=h.base.snd.fst
  have hj:ContinuousAt (fun x=>(g x).j) t:=h.base.snd.snd
  have hd:=h.rate
  refine ⟨?_,?_,neg_ne_zero.mpr h.ne,?_⟩
  · unfold turned;fun_prop (disch:=positivity)
  · unfold Ascend.base Params.flipped;dsimp;fun_prop (disch:=positivity)
  filter_upwards [h.left,(ha.eventually_mem (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with x hx hp
  obtain ⟨a,ha⟩:=hx
  exact ⟨_,ha.flipped hp⟩

theorem force {u:Flight (g t)} (l:Lift u) {r:ℝ} (hr:0<r) (he:∀y,0<y→ r*(1+y)≤l.act (d t) y):
    ∀ᶠx in 𝓝[<] t,∀y,0<y→l.load (g x) (pace g (d t) t x) y<0:=by
  obtain ⟨B,hB⟩:=l.bounded
  obtain ⟨M,_,hM⟩:=Bautin.Sky.Pull.upper_rem (g t) (d t) B
  filter_upwards [h.press hr M] with x hx y hy
  rw [l.press (h.q x) (h.C x) (h.height x) hy]
  linarith only [mul_neg_of_neg_of_pos hx.2.1 hy,hx.2.2,
    mul_le_mul_of_nonneg_left (hM _ _ _ hy (hB y hy).1 (hB y hy).2) (sq_nonneg (pace g (d t) t x)),
    mul_le_mul_of_nonpos_left (he _ hy) hx.1.le]

theorem passive (u:Flight (g t).flipped) (hw:LargerSide (g t))
    (he:Wall.Opens (g t) (d t)) (hh:∃ᶠx in 𝓝[<] t,Good (g x) ∧ Top (g x)):False:=by
  obtain ⟨l,r,hr,hL⟩:=Wall.pressed u hw he
  have hv:=h.flip hw.pos
  obtain ⟨x,⟨hg,hp⟩,hx⟩:=(hh.and_eventually (hv.force l hr hL)).exists
  have hz:(g x).θ<0:=by unfold Params.θ Params.k;rw [h.q,h.C];exact hw.theta
  exact Wall.empty hg hz hp (l.roof (hg.toSun.flip.large hz) (hv.q x) (hv.C x) hx)
end Slow

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
