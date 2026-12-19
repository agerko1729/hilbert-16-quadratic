import AscendDuneLoomLimit261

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

namespace Ends
open FourCycles.Saddle
open ChamberFlightConvergence (Shrinks Returns)
open ChamberFlightRadius (euclid)
variable {q:ℕ→Params} {z:ℕ→Plane} {v:ℕ→Base} {r:ℕ→ℝ}

local notation "bp"=>Ascend.base
open Shelf (forcing label)
variable {w:Base} {i:ℝ}

def Cover (p:Params) (E:ℝ):Set Base:=
  {u|0<u.1 ∧ E≤label (fit p u) ∧ 0≤(fit p u).β ∧ ∃m x,Red (fit p u) m x}

theorem room_high (h:LargerSide p) (hq:1/3<p.q) (hx:x≤2):0<room p x:=by
  have hk:=sub_pos.mpr h.right
  unfold Shelf.room Params.k;linarith only [mul_le_mul_of_nonneg_left hx hk.le,hq]
theorem forcing_cont (h:LargerSide p) (hq:1/3<p.q) (E:ℝ):
    ContinuousOn (fun x=>forcing p x E) (Icc 0 2):=by
  intro x hx
  have hv:=room_high h hq hx.2
  have hh:Continuous (room p):=by unfold Shelf.room;fun_prop
  apply ContinuousAt.continuousWithinAt
  unfold forcing Shelf.scale;fun_prop (disch:=positivity)
theorem label_cont (h:LargerSide p) (hq:1/3<p.q) (hw:w.1≤2):ContinuousAt (fun v=>label (fit p v)) w:=by
  have hv:=room_high h hq hw
  have hh:Continuous (room p):=by unfold Shelf.room;fun_prop
  change ContinuousAt (fun v:Base=>(v.2.1-Shelf.offset p*(1-v.1))/Shelf.scale p v.1) w
  unfold Shelf.scale;fun_prop (disch:=positivity)

theorem floor_exists (h:LargerSide p) (hq:1/3<p.q):
    ∃E,E<label p ∧ ∀v:Base,0≤v.1→v.1≤2→sunken p≤v.2.1→E<label (fit p v):=by
  let g:=fun t:ℝ=>(t,sunken p,(0:ℝ))
  let f:=fun t=>label (fit p (g t))
  have hc:ContinuousOn f (Icc 0 2):=by
    intro t ht
    exact ((label_cont (w:=g t) h hq ht.2).comp (x:=t) (f:=g) (by unfold g;fun_prop)).continuousWithinAt
  obtain ⟨b,hb⟩:=(isCompact_Icc.image_of_continuousOn hc).bddBelow
  have hh:=sub_lt_self (min b (label p)) zero_lt_one
  refine ⟨_,hh.trans_le (min_le_right _ _),fun v hv hu he=>?_⟩
  have hv:=hb (mem_image_of_mem f ⟨hv,hu⟩)
  have hU:f v.1≤label (fit p v):=
    div_le_div_of_nonneg_right (sub_le_sub_right he _) (Shelf.scale_pos p v.1).le
  exact hh.trans_le ((min_le_left _ _).trans (hv.trans hU))

def bulk (p:Params) (E:ℝ):Set Base:=lift p '' fullBody (fit p 0) E
theorem compact_bulk (p:Params) (E:ℝ):IsCompact (bulk p E):=(compact_fullBody _ _).image (lift_cont p)
theorem contained (h:LargerSide p) (hq:1/3<p.q):∃D,closure (Cover p E)⊆bulk p D:=by
  obtain ⟨D,hD⟩:=(isCompact_Icc.image_of_continuousOn (forcing_cont h hq E)).bddBelow
  refine ⟨D,closure_minimal ?_ (compact_bulk _ _).isClosed⟩
  rintro v ⟨hv,he,hβ,m,x,j⟩
  have hw:=larger_fit (u:=v) h hv
  obtain ⟨_,hb⟩:=j.box hw hβ
  have hl:D≤forcing p v.1 E:=hD (mem_image_of_mem _ ⟨hv.le,hb.radius.le⟩)
  have he:D≤v.2.1:=by
    apply le_trans hl
    rw [←show forcing p v.1 (label (fit p v))=v.2.1 from Shelf.label_force (fit p v)]
    unfold forcing;gcongr
    exact (Shelf.scale_pos p _).le
  exact FullBox.inside (p:=fit p 0) (v:=v) hb hv.le he
theorem compact (h:LargerSide p) (hq:1/3<p.q):IsCompact (closure (Cover p E)):=by
  obtain ⟨D,hd⟩:=contained (E:=E) h hq
  exact (compact_bulk p D).of_isClosed_subset isClosed_closure hd
end Ends
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
