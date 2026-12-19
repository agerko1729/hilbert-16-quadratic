import ZephyrGlenTent261
import ZephyrGlenCloud261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
theorem landing (h:Rain f p) (hs:p.A≠stop p) (hr:Fence p i B)
    (ht:0<t) (hh:∀u∈Ico 0 t,Flow f p i u):Flow f p i t ∨ Home f:=by
  have H (u:ℝ) (hu:u∈Ico 0 t):S p u<0:=(score_eq h.toSun hu.1).symm.trans_lt (hh u hu).1.cool
  have hL:∀ᶠu in 𝓝[<] t,u∈Ico 0 t:=(show ∀ᶠu in 𝓝[<] t,u∈Ioo 0 t from Ioo_mem_nhdsLT ht).mono (fun _ hu=>Ioo_subset_Ico_self hu)
  have hS:S p t≤0:=le_of_tendsto ((S_reg p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
     (hL.mono fun u hu=>(H _ hu).le)
  have hR:=hr.protect _ ht.le
  have hG:=stays_green h.toAir ht (fun u hu=>(hh u hu).2) hR hS
  let j:=run p t
  have hsun:=sub h.toSun ht.le
  have hz: j.α=0:=(places h.toSun ht.le).1
  have hV: Ascend.score j=S p t:=score_eq h.toSun ht.le
  have k:Air j:=⟨green_good hsun hz h.angle hG (hV.trans_le hS) hR.pos,h.angle,hz⟩
  have hT:Touch 1 true f (codeP j):=by
    have hv:∀ᶠu in 𝓝[<] t,Touch 1 true f (road p u):=hL.mono fun u hu=>by
      simpa only [run,Shelf.record] using (hh u hu).1.touch
    have hw:=Lake.mark_closed.mem_of_tendsto ((road_reg p).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hv
    simpa only [j,run,Shelf.record,mem_setOf_eq] using hw
  rcases hS.eq_or_lt with he|he
  · have hB (u:ℝ) (hu:u∈Icc 0 t):0<b p u:=by
      rw [←(places h.toSun hu.1).2]
      rcases hu.2.eq_or_lt with rfl|hu'
      · exact k.away
      exact (hh u ⟨hu.1,hu'⟩).1.away
    have hi:Focused.strength j<5:=limit_size h.toSun ht he H hB h.angle
    exact .inr (Lane.home k.toGood ⟨k.toSun,k.angle,hz,k.away,hV.trans he,hi⟩ hT)
  have hC:¬circuit (model j):=by
    apply k.clear
    rintro ⟨u⟩
    obtain ⟨l,r,hp,hact⟩:=lift u (k.toGood.rest hz) (hV.trans_lt he)
    apply avoid (track h.toSun hs ht.le) l hsun hp (by simpa only [one_mul] using hact)
    filter_upwards [hL] with v hv
    exact ⟨(hh v hv).1.toAir,(hh v hv).1.nurse⟩
  exact .inl ⟨⟨k,hC,hT,hV.trans_lt he⟩,hG⟩
theorem home (h:Rain f p):Home f:=by
  obtain ⟨p,h,hs⟩:=h.reserve
  obtain ⟨i,B,k⟩:=reserve h.toAir
  obtain ⟨t,ht,hb⟩:=falls h.toAir
  by_contra hn
  have h₀:Flow f p i 0:=by rw [Flow,initial h.toAir];exact ⟨h,k.start⟩
  have hw:Flow f p i t:=Duets.forever h₀
    (fun u hu hv=>(flowing h.toSun hu.1 hv).mono (fun _ he hh=>he hh.1))
    (fun u hu hv=>(landing h hs k hu.1 hv).resolve_right hn) t ⟨ht.le,le_rfl⟩
  exact hb.not_ge ((places h.toSun ht.le).2.symm.trans_ge hw.1.away.le)

end Glen

end Zephyr
end Chambers.Ascend.Dune
