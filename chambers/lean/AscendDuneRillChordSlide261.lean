import AscendDuneRillSize261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Chord
open Arch
open Arch.Reel (Design Pole)
open Arch.Knit (stem Vars Graph key)
open Boom.Splash.Pond (readP read_reg root_read)
open FourCycles.Confinement (Signed)
variable (a:Design p) (V:Signed (field (model p)) (vertex p))

variable {d:Shelf.Site}
theorem tuck (hd:d.2.2.2=0) (hv:fderiv ℝ (D a V) (pt p 0) (d,0)<0):Tuck (sceneP a) 0 d:=by
  filter_upwards [decrease_near (smooth a V) hv,continuousAt_fst.eventually (detect a V),
    (shift_lim d (pt p 0)).eventually (detect a V)] with z hh hk hj ht hx he
  obtain ⟨k,hk,h₁⟩:=hk hx
  obtain ⟨j,hj,h₂⟩:=hj (by simpa using hx)
  have h₃:(shift d z.1 z.2).1.2.2.2=z.1.1.2.2.2:=by
    change _+z.2*d.2.2.2=_
    rw [hd,mul_zero,add_zero]
  rw [he] at h₁
  have hz:=(mul_eq_zero.mp h₁.symm).resolve_left hk.ne'
  rw [h₂,shift_r,h₃]
  apply mul_neg_of_pos_of_neg hj
  linarith only [hz,mul_lt_mul_of_pos_left (hh ht) (sq_pos_of_pos hx)]
theorem slide (hz:Ascend.score p=0) (hd:d.2.2.2=0) (hv:fderiv ℝ (D a V) (pt p 0) (d,0)<0)
    (hc:∀ᶠu in 𝓝 (pt p 0),Canvas (sceneP a) u):
    ∀ᶠt in 𝓝[>] (0:ℝ),∃m y R,Ascend.Dip (param (codeP p+t • d)) m y R:=by
  have hT:Tendsto (fun t:ℝ=>(pt p 0,t)) (𝓝[>] 0) (𝓝 (pt p 0,0)):=tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hF:=(shift_lim d (pt p 0)).comp hT
  filter_upwards [hT.eventually (decrease_near (smooth a V) hv),eventually_mem_nhdsWithin,
    hF.eventually ((smooth a V).eventually (by norm_num)),hF.eventually (eventually_eventually_nhds.mpr (hc.and (detect a V)))]
      with t hh ht hG hC
  let u:=codeP p+t • d
  have hZ:u.2.2.2=0:=by
    change (codeP p).2.2.2+t*d.2.2.2=0
    rw [hd,mul_zero,add_zero];exact a.weak.rest.level
  have he:shift d (pt p 0) t=(u,0):=by simp [u,shift,pt]
  have hD:=hh ht
  change D a V (shift d (pt p 0) t)<D a V (pt p 0) at hD
  simp only [he,value,hz,zero_mul] at hD
  simp only [Function.comp_apply,he] at hC hG
  have h₁:Tendsto (fun y:ℝ=>(u,y)) (𝓝[>] 0) (𝓝 (u,0)):=tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  obtain ⟨y,⟨ha,hd⟩,hb,hy⟩:=((h₁.eventually hC).and
    ((h₁.eventually (hG.continuousAt.eventually_mem (Iio_mem_nhds hD))).and eventually_mem_nhdsWithin)).exists
  obtain ⟨k,hk,hv⟩:=hd hy
  have hgap:(sceneP a).gap (u,y)<0:=by
    rw [hv,hZ,zero_add]
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg (sq_pos_of_pos hy) hb)
  obtain ⟨R,hR⟩:=ha.2.2.2.2 hy hgap
  exact ⟨_,_,_,hR⟩

end Chord
end Stream.Rill
end Chambers.Ascend.Dune
