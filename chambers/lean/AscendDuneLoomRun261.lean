import AscendDuneLoomCurve261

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

variable {j:ℝ}
namespace Border
variable (h:Border n f p m x i j)
include h

theorem floor_motion {a:Scene p m}{k:Fold a x}(r:Road k.value (codeP p)) {s b:ℝ}
    (hs:Bend p m x) (hb:b=0 ∨ sunken p≤p.e):
    ∀ᶠz in 𝓝 (bp p,0),h.E≤label (fit p z.1)→h.E≤label (pointP r s b z):=by
  rcases hb with rfl|hb
  · exact Eventually.of_forall (fun _ hh=>by rwa [moved,zero_mul,add_zero])
  have hc:ContinuousAt (fun v=>label (fit p v)) (bp p):=label_cont h.side h.high h.box.radius.le
  have he:=h.both hb
  exact ((movement r hs).eventually (hc.eventually_mem (Ioi_mem_nhds he))).mono (fun _ hh _=>hh.le)

theorem past {s t:ℝ} (hs:0<j*s) (ht:0<t):∀ᶠn in atTop,j*p.A<j*((h.v n).1+s*t):=by
  have hv:j*p.A<j*(p.A+s*t):=by linarith only [mul_pos hs ht]
  have hw:Tendsto (fun n=>j*((h.v n).1+s*t)) atTop (𝓝 (j*(p.A+s*t))):=
    tendsto_const_nhds.mul (h.field_lim.fst_nhds.add tendsto_const_nhds)
  exact hw.eventually (Ioi_mem_nhds hv)

omit h in
theorem no_bend (h:Border 1 f p m x i i) (hi:i≠0) (ht:0<p.field.trace m)
    (he:Cross p m x):iteratedDeriv 2 (Δ p m) x=0:=by
  by_contra! hn
  obtain ⟨hd,hC⟩:=h.curvature he
  have hs:Bend p m x:=⟨⟨he,hd.ge,ht⟩,h.side,h.good.away,hd,hn⟩
  have hv:Right p m x i:=hC.lt_of_ne (mul_ne_zero hi hn)
  obtain ⟨a⟩:=h.place
  obtain ⟨k⟩:=fold hs a
  obtain ⟨r⟩:=road (k.reg hs) (k.passes hs).ne'
  obtain ⟨b,hb,hH⟩:=ready r hs hv
  obtain ⟨T,hT,hW⟩:=Motion.duration (hH.and (h.floor_motion (s:=i) r hs hb))
  obtain ⟨n,hk,hp,hJ⟩:=((h.field_lim.eventually hW).and
    ((h.past (mul_self_pos.mpr hi) hT).and (h.begins hs r i b))).exists
  have hR:=ride r hJ (fun t ht=>(hk _ ht).1) T ⟨hT.le,le_rfl⟩
  let z:Base×ℝ:=(h.v n,T)
  have hu:=hk T ⟨hT.le,le_rfl⟩
  have hm:action r i b z∈sheet 1 f p h.E i:=
    ⟨hu.2 (h.label_lim n),_,_,hR,hu.1.2.2⟩
  have hmax:=h.max _ hm
  change i*(pointP r i b z).A≤ i*p.A at hmax
  rw [rises] at hmax
  exact hp.not_ge hmax
end Border
end Ends
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
