import AscendDuneBoomZero261
import AscendDuneBoomLift261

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

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

theorem Pairing.roof (h:Pairing f p m x):¬Nonempty (Roof p):=by
  rintro ⟨v⟩
  let w:=h.good.toSun.well h.side.theta h.good.pure h.edge.pos h.edge.zero
  have hf:=w.region.finite_fixed h.good.pure
  have hp:0<w.roof v:=(w.roof_at v 0).mp (by
    rw [show launch m 0=m by simp [launch]]
    exact ⟨h.edge.pos,w.roof_mark h.hot v hf⟩)
  let R:=w.roof v
  have ht:x<R:=(w.roof_at v _).mp (Eaves.within w v hp h.edge.periodic h.edge.surrounds h.edge.launch_mem)
  have hc {r:ℝ} (he:r∈Ioc x R):=Eaves.hit w h.edge he.1 v hf ⟨h.edge.ray.pos.trans he.1,he.2⟩
  obtain ⟨T,hT⟩:=h.outer
  have hs (r:ℝ) (hr:r∈Ioc 0 R):HasRay p.field m r:=by
    rcases le_or_gt r x with he|he
    · exact hT.stem _ ⟨hr.1,he.trans (hT.free x h.edge).le⟩
    obtain ⟨_,_,_,_,_,_,_,h₁,_⟩:=hc ⟨he,hr.2⟩
    exact h₁
  obtain ⟨_,_,_,_,_,_,_,_,h₁⟩:=hc ⟨ht,le_rfl⟩
  exact (sub_neg.mpr h₁).not_ge (h.floor hs hp)
theorem active_push (h:Bend p m x) (u:Flight p) {d:Base} (j:Thread p m)
    (he:col j.val (0,d) (loc p x)=0) (hA:d.1=s*p.direction.A) (hE:d.2.1=s*p.direction.e) (ht:0<s):
    ∃l:Lift u,∃r>0,∀y,0<y→ r*(1+y)≤l.act d y:=by
  have hh:=equal_velocity (t:=0) h j he hA (by simpa)
  rw [pressure_zero] at hh
  change d=s • (Pitch.direction p j.val (loc p x)).2 at hh
  obtain ⟨l,r,hr,hR⟩:=Pitch.direction_active u h.side h.toRed j h.flat
  refine ⟨Wall.expand l s,s*r,mul_pos ht hr,fun y hy=>?_⟩
  rw [hh,Wall.expand_act]
  linarith only [mul_le_mul_of_nonneg_left (hR _ hy) ht.le]

variable {b:ℝ} {d:Base}
theorem clears (h:Step (g t) m x 1 b d) (ht:Track g d 1 t)
    (he:∃ᶠz in 𝓝[<] t,∃m x,Jointly 2 f (g z) m x):¬circuit (model (g t)):=by
  intro hn
  have hg:=h.toBend.good
  have hh:=h.side.circuit_emits hg.pure hn
  rcases h.permit with hu|⟨hu,hw⟩|⟨hu,hb⟩
  · exact hu hn
  · obtain ⟨u⟩:=hh.resolve_left hu
    apply Wall.passive ht u h.side hw
    refine he.mono ?_
    rintro _ ⟨m,x,hW⟩
    exact ⟨hW.toBend.good,hW.top⟩
  obtain ⟨u⟩:=hh.resolve_right hu
  obtain ⟨a⟩:=bend_scene h.toBend
  have hA:=source h.toBend
  have heq:d.2.1=1/(g t).direction.A*(g t).direction.e:=by simpa [hb] using h.changeE
  obtain ⟨l,r,hR,hU⟩:=active_push h.toBend u a.thread (h.tangent a)
    (h.rate.trans (div_mul_cancel₀ 1 hA.ne').symm) heq (one_div_pos.mpr hA)
  have hT:=l.trend ht (s:=1) (.inl rfl) hR (fun y hy=>by simpa using hU y hy)
  obtain ⟨x,⟨m,x',hw⟩,hx⟩:=(he.and_eventually hT).exists
  exact (pair hw).roof (l.roof hw.side (ht.q x) (ht.C x)
    (fun y hy=>by simpa only [one_mul] using hx y hy))

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
