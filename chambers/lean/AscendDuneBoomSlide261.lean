import AscendDuneBoomPress261
import AscendDuneBoomFloor261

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

variable {a:Scene p m}{k:Fold a x}(r:Road k.value (codeP p)) {b:ℝ}
def Ready (r:Road k.value (codeP p)) (b:ℝ) (z:Base×ℝ):Prop:=
  let q:=pointP r 1 b z
  let d:=velocity r 1 b z
  Track (fun t=>pointP r 1 b (z.1,t)) d 1 z.2 ∧ Step q (spot r 1 b z) (heightP r 1 b z) 1 b d
theorem ready (h:Bend p m x):∃b,(b=0∨sunken p≤p.e) ∧ ∀ᶠz in 𝓝 (bp p,0),Ready r b z:=by
  obtain ⟨b,hb,hq⟩:=select (i:=1) r h one_ne_zero
  refine ⟨b,hb,?_⟩
  filter_upwards [hq,course (i:=1) r h one_ne_zero,bends r h] with z hk hG hB
  exact ⟨hG.1,hB,hk,hG.2.1,hG.2.2.1,hG.2.2.2⟩
theorem ride {v:Base} (h₀:Jointly 2 f (pointP r 1 b (v,0)) (spot r 1 b (v,0)) (heightP r 1 b (v,0)))
    (h:∀t∈Icc 0 T,Ready r b (v,t)):
    ∀t∈Icc 0 T,Jointly 2 f (pointP r 1 b (v,t)) (spot r 1 b (v,t)) (heightP r 1 b (v,t)):=by
  let g:=fun t=>pointP r 1 b (v,t)
  let m:=fun t=>spot r 1 b (v,t)
  let x:=fun t=>heightP r 1 b (v,t)
  apply Duets.forever (Q:=fun t=>Jointly 2 f (g t) (m t) (x t)) h₀
  · intro t ht hJ
    filter_upwards [((h _ ht).1.code).eventually hJ.near] with s hs hS
    rw [Shelf.recover] at hs
    exact hs (m s) (x s) (h _ hS).2.toBend
  intro t ht hJ
  obtain ⟨hG,hU⟩:=h t (Ioc_subset_Icc_self ht)
  have hh:∀ᶠs in 𝓝[<] t,Jointly 2 f (g s) (m s) (x s):=by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact hJ _ (Ioo_subset_Ico_self hs)
  have hf:Touch 2 false f (codeP (g t)):=(touch_closed 2 false f).mem_of_tendsto
    (hG.code.tendsto.mono_left nhdsWithin_le_nhds) (hh.mono (fun _ hs=>hs.touch))
  exact ⟨hU.toBend,clears (f:=f) hU hG (hh.frequently.mono (fun _ he=>⟨_,_,he⟩)),hf⟩
theorem Pairing.right (h:Pairing f p m x):Right p m x (-1):=mul_neg_of_neg_of_pos (by norm_num) h.positive
theorem weak_limit (h:Border 2 f p m x (-1) 1):p.field.trace m=0:=by
  by_contra! hn
  have ht:=h.heat.lt_of_ne hn.symm
  have he:=h.limit.resolve_left (fun hy=>hn hy.2)
  obtain ⟨hd,_⟩:=h.curvature he
  have hh:Red p m x:=⟨he,hd.ge,ht⟩
  have hs:Bend p m x:=⟨hh,h.side,h.good.away,hd,((limit_floor h).hot hh h.side hd).ne'⟩
  obtain ⟨a⟩:=h.place
  obtain ⟨k⟩:=fold hs a
  obtain ⟨r⟩:=road (k.reg hs) (k.passes hs).ne'
  obtain ⟨b,hb,hH⟩:=ready r hs
  obtain ⟨T,hT,hW⟩:=Motion.duration (hH.and (h.floor_motion (s:=1) r hs hb))
  obtain ⟨n,hk,hp,hJ⟩:=((h.field_lim.eventually hW).and
    ((h.past (s:=1) (by norm_num) hT).and (h.begins hs r 1 b))).exists
  have hR:=ride r hJ (fun t ht=>(hk _ ht).1) T ⟨hT.le,le_rfl⟩
  let z:Base×ℝ:=(h.v n,T)
  have hu:=hk T ⟨hT.le,le_rfl⟩
  have hm:action r 1 b z∈Ends.sheet 2 f p h.E (-1):=
    ⟨hu.2 (h.label_lim n),_,_,hR,(pair hR).right⟩
  have hmax:=h.max _ hm
  change 1*(pointP r 1 b z).A≤1*p.A at hmax
  rw [rises] at hmax
  exact hp.not_ge hmax

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
