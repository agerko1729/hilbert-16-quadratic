import AscendDuneBraidBend261
import AscendDuneRillSize261
import AscendBasinEqual261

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

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open FourCycles.Focus.General

structure Warm (p:Params):Prop extends Good p where
  mark:Basin.Mark p
  first:Chambers.Hopf.first (model p) (vertex p)=0
  large:5<Focused.strength p
  empty:∀x,¬Cross p (vertex p) x
theorem Warm.score (h:Warm p):Ascend.score p=0:=by
  have hv:=h.mark.first
  rw [h.first,mul_zero,eq_comm,mul_eq_zero] at hv
  exact hv.resolve_left h.pos.ne'
theorem bud.shrink (h:bud f p x) (w:Good p) (k:Area p) (hz:p.α=0):Warm p:=by
  have a:Arch.Reel.Pole p:=⟨w,hz,k.theta⟩
  let q:Basin.Mark p:=⟨k,hz⟩
  have hc:=h.cusp w q.zero w.pos (.inl q.weak)
  have he:Chambers.Hopf.first (model p) (vertex p)=0:=by
    by_contra he
    have hn:=q.nonneg.lt_of_ne (Ne.symm he)
    let v:=mode (field (model p)) (vertex p)
    have hs:0<D4 v:=by change 0<8*D4 v at hn;linarith
    let P:=order a.zeroTrace (F4 v) hs.ne'
    have hk:=a.zeroTrace.wpos
    have hP:0<P.c:=mul_pos (by positivity) hs
    obtain ⟨r,hr,hR,hD⟩:=Stream.Rill.Chord.order_test a P (mul_pos hP (show (0:ℝ)<1 from zero_lt_one))
    linarith only [hc r hr hR,hD]
  have hs:Ascend.score p=0:=by
    have hv:=q.first
    rw [he,mul_zero,eq_comm,mul_eq_zero] at hv
    exact hv.resolve_left w.pos.ne'
  have hj:5<Focused.strength p:=by
    apply k.strength.lt_of_ne
    intro e
    obtain ⟨r,hr,hR,hD⟩:=Stream.Rill.Chord.jet_outer a hs e.symm
    exact hD.not_ge (hc r hr hR)
  exact ⟨w,q,he,hj,fun x hx=>(q.rises he hx).ne' (hc.flat hx)⟩
theorem Warm.valid (h:Warm p) (hc:¬circuit (model p)):Arch.Twig.Field p true:=by
  have hv:=h.mark.simple h.first ⟨fun z he=>(h.pure z he).ne',hc⟩
  refine ⟨⟨h.toGood,h.mark.pole,h.large.ne'⟩,h.score,by simpa [sign] using h.large,?_⟩
  refine ⟨hv.zero,hv.positive,hv.trace,hv.simple,hv.infinite,hc,?_,hv.only⟩
  intro z T hT
  have hg:=hT.projects
  rw [model_field] at hg
  obtain ⟨x,hx⟩:=crossed h.mark.zero h.pos hg (h.mark.all hg)
  exact h.empty x hx

end Braid
end Chambers.Ascend.Dune
