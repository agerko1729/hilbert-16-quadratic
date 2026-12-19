import AscendDuneBoardOne261
import AscendDuneOver261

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
variable {c : Params} {z : Plane} {b : Bool}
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
open Duets (Limits Free Stem)
variable {R : ℝ}
variable {e:Bool}
theorem Arrives.other (h:Arrives n b e f v) (hg:Good (param v)) (hv:v.2.2.2=0 ∨ side b v.2.2.2) (ht:(param v).θ=0)
    (hc:¬circuit (model (param v))) (hk:Sustains n b e v) :
    ∃d,Stays n b f d ∧ side (!e) d.θ := by
  rcases hv with hv|hh
  · exact h.over hg hv ht hc hk
  have hm := eventually_eventually_nhds.mpr (h.united hg.toSun hk)
  have hy:∀ᶠw in 𝓝 v,side b w.2.2.2 := continuousAt_snd.snd.snd.eventually (side_near hh)
  obtain ⟨w,⟨he,hu⟩,hg,hy,hj⟩ := ((hg.deviation hh hc).and_eventually (hg.near.and (hy.and hm))).exists
  have hi:(param w).θ=0:=he.trans ht
  have ha:Touch n b f w := ((index_freq hy hi).and_eventually hj).mono fun _ hx=>hx.2 hx.1
  obtain ⟨m,hy,hz,ht⟩:=hg.signed hy
  have hr:=hg.known hy hz ha.rig hu ht
  obtain ⟨d,hd,ht⟩:=hr.bias hi (!e)
  exact ⟨d,⟨hd.1,(Stays.limit hr ha).2.trans hd.2⟩,ht⟩


def Pontoon (v:Shelf.Site):=∃m R,Board (param v) m R ∧ 0≤(param v).field.trace m
theorem Pontoon.sustains (h:Pontoon v):Sustains 1 false false v:=by
  obtain ⟨m,R,h,ht⟩:=h
  have he:=(evalu ..).symm.trans h.zero
  obtain ⟨a,ha,hu,hz,_⟩ := Shelf.branch h.left h.upper h.zero ((determinant ..).trans_gt (h.pure _ he))
  rw [←ha] at h ht
  filter_upwards [h.around hu ht,hz] with w hh hz hg
  have hd := hh hz
  have he := hg.1
  rw [←Shelf.height_form,←height_eq hd.toSun.range] at he
  exact hd.rig (hd.toGood.heat hd.upper hd.zero he) hg.2
theorem Touch.nonneg (h:Touch n false f v) : 0≤v.2.2.2 := by
  by_contra! he
  obtain ⟨w,hw,hh⟩:=(h.rig.and_eventually (continuousAt_snd.snd.snd.eventually_mem (Iio_mem_nhds he))).exists
  exact hh.not_ge (show 0<w.2.2.2 from hw.height).le
theorem Touch.pontoon (h:Touch 1 false f v) (hs:Good (param v)) (hn:¬circuit (model (param v))) (ht:Top (param v)) :
    Pontoon v:=by
  obtain ⟨m,hy,hz,hu⟩:∃m:Plane,0<m.2 ∧ (param v).field.eval m=0 ∧ 0≤(param v).field.trace m:=by
    rcases h.nonneg.eq_or_lt with hv|hv
    · have ha:= hs.sheet hv.symm
      exact ⟨vertex (param v),ha.pos,ha.zero,ha.weak.ge⟩
    obtain ⟨m,hy,hz,hu⟩:=hs.signed (b:=false) hv
    exact ⟨_,hy,hz,(show 0<(param v).field.trace m from hu).le⟩
  obtain ⟨w⟩ := hs.tide hy hz h.rig
  obtain ⟨R,hR⟩ := w.board ⟨hs,hn,hz,hy⟩ ht
  exact ⟨m,R,hR,hu⟩
theorem Arrives.crosses (h:Arrives 1 false false f v) (hs:Good (param v)) (hn:¬circuit (model (param v))) (ht:Top (param v))
    (he:(param v).θ=0):∃d,Stays 1 false f d ∧ d.θ<0:=by
  have hv:=h.touch.nonneg.eq_or_lt
  exact h.other hs (hv.imp_left Eq.symm) he hn (h.touch.pontoon hs hn ht).sustains

end Chambers.Ascend.Dune
