import AscendDuneLoomForward261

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

open scoped ContDiff
variable {a:Scene p m} {k:Fold a x} (r:Road k.value (codeP p))
variable {i b:ℝ} {z:Base×ℝ}
local notation "bp"=>Ascend.base
open Shelf (forcing label scale offset)

theorem touch_closed (n:ℕ) (b:Bool) (f:Coeff):IsClosed {w|Touch n b f w}:=by
  have he:{w|Touch n b f w}=closure {w|Stays n b f (param w)}:=by
    ext w;exact mem_closure_iff_frequently.symm
  rw [he];exact isClosed_closure

def Ready (r:Road k.value (codeP p)) (i b:ℝ) (z:Base×ℝ):Prop:=
  let q:=pointP r i b z
  let d:=velocity r i b z
  Track (fun t=>pointP r i b (z.1,t)) d 1 z.2 ∧
    Step q (spot r i b z) (heightP r i b z) i b d ∧ Right q (spot r i b z) (heightP r i b z) i
theorem ready (h:Bend p m x) (hr:Right p m x i):∃b,(b=0∨sunken p≤p.e) ∧
    ∀ᶠz in 𝓝 (bp p,0),Ready r i b z:=by
  have hi:i≠0:=by intro he;simp [Right,he] at hr
  obtain ⟨b,hb,hq⟩:=select r h hi
  refine ⟨b,hb,?_⟩
  filter_upwards [hq,course r h hi,bends r h,kind r h] with z hk hG hB he
  refine ⟨hG.1,⟨hB,hk,hG.2.1,hG.2.2.1,hG.2.2.2⟩,?_⟩
  rcases mul_pos_iff.mp he with he|he
  · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left hr he.2.le) he.1
  exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left hr he.2.le) he.1

theorem ride {v:Base} (h₀:Jointly 1 f (pointP r i b (v,0)) (spot r i b (v,0)) (heightP r i b (v,0)))
    (h:∀t∈Icc 0 T,Ready r i b (v,t)):
    ∀t∈Icc 0 T,Jointly 1 f (pointP r i b (v,t)) (spot r i b (v,t)) (heightP r i b (v,t)):=by
  let g:=fun t=>pointP r i b (v,t)
  let m:=fun t=>spot r i b (v,t)
  let x:=fun t=>heightP r i b (v,t)
  apply Duets.forever (Q:=fun t=>Jointly 1 f (g t) (m t) (x t)) h₀
  · intro t ht hJ
    filter_upwards [((h _ ht).1.code).eventually hJ.near] with s hs hS
    rw [Shelf.recover] at hs
    exact hs (m s) (x s) (h _ hS).2.1.toBend
  intro t ht hJ
  obtain ⟨hG,hU,hR⟩:=h t (Ioc_subset_Icc_self ht)
  have hh:∀ᶠs in 𝓝[<] t,Jointly 1 f (g s) (m s) (x s) ∧ Right (g s) (m s) (x s) i:=by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact ⟨hJ _ (Ioo_subset_Ico_self hs),(h _ ⟨hs.1.le,hs.2.le.trans ht.2⟩).2.2⟩
  have hf:Touch 1 false f (codeP (g t)):=(touch_closed 1 false f).mem_of_tendsto
    (hG.code.tendsto.mono_left nhdsWithin_le_nhds) (hh.mono (fun _ hs=>hs.1.touch))
  exact ⟨hU.toBend,clears hU hR hG hf (hh.frequently.mono (fun _ he=>⟨_,_,he⟩)),hf⟩
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
