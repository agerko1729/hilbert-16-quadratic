import AscendDuneGladeBurn261
import AscendDuneGladeShorter261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

theorem Burn.shifts (h:Burn p) (w:Good p) (hθ:p.θ<0) (hv:p.α=0) (hx:0<x) {u:ℝ → Plane}
    (he:u 0=vertex p) (ha:AnalyticAt ℝ u 0) (hu:∀ᶠt in 𝓝 (0:ℝ),(drive.shift p t).field.eval (u t)=0):
    ∀ᶠt in 𝓝[>] (0:ℝ),Good (drive.shift p t) ∧ (drive.shift p t).θ<0 ∧
      0<(drive.shift p t).field.trace (u t) ∧ ∃ s,s<x∧Cross (drive.shift p t) (u t) s:=by
  have hV:Tendsto (fun t=>codeP (drive.shift p t)) (𝓝 (0:ℝ)) (𝓝 (codeP p)):=by
    simpa only [Drive.zero] using (code_shift drive p).tendsto 0
  have hM:Tendsto (fun t=>(model (drive.shift p t),u t)) (𝓝 (0:ℝ)) (𝓝 (model p,vertex p)):=by
    have hg:=(Shelf.works (v:=codeP p) w.left).tendsto.comp hV
    simpa only [Function.comp_apply,Shelf.recover,he] using hg.prodMk_nhds ha.continuousAt
  have hG:Good (param (codeP p)):=by simpa
  have hY:0<(u 0).2:=by rw [he];exact w.pos
  have hm:∀ᶠt in 𝓝 (0:ℝ),0<t → Good (drive.shift p t) ∧ (drive.shift p t).θ<0 ∧
      0<(drive.shift p t).field.trace (u t) ∧ ∃s,s<x∧Cross (drive.shift p t) (u t) s:=by
    filter_upwards [hV.eventually hG.near,hu,hM.eventually (h.tiny hx),
      ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds hY)] with t hg he hm hy ht
    rw [Shelf.recover] at hg
    have hT:0<(drive.shift p t).R (drive.shift p t).A:=by
      rw [Drive.shifted_A,Drive.shifted_R,(w.rest hv).flat];simpa [drive,Drive.eval] using ht
    have hT:=hg.heat (b:=false) hy he hT
    have ht':(drive.shift p t).θ<0:=by rw [Drive.shifted_θ];simpa [drive] using hθ
    exact ⟨hg,ht',hT,hm _ rfl hy he hT⟩
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht hT
  exact ht hT

theorem fired_no_front (ht:0<t) (w:Good (drive.shift p t)) (h:Descends (drive.shift p t) m):
    ¬Nonempty (Bautin.Sky.Flight p):=by
  rintro ⟨v⟩
  let u:=positive_drive p ht
  obtain ⟨x,hx,_⟩:=show Descends (drive.shift p t) m from h
  let W:=w.toSun.bay w.pure hx.pos hx.zero
  have hf:=Limit.simple_finite_fixed (fun z he=>(w.pure z he).ne') w.toSun.infinity
  exact no_lee W hf h (u.lee W.region v) (u.cuts W v)

theorem Summit.inactive (h:Summit p):¬Nonempty (Bautin.Sky.Flight p):=by
  let k:=h.toGood.rest h.pole
  have hdet:0<(drive.shift p 0).field.det (vertex p):=by simpa using k.positive
  have he:(drive.shift p 0).field.eval (vertex p)=0:=by simpa using k.zero
  obtain ⟨u,hu,ha,he⟩:=drive.analytic_mark p h.range (b:=vertex p) h.pos he hdet
  obtain ⟨t,ht,hg,hT,hm,s,hs,hx⟩:=(eventually_mem_nhdsWithin.and
    (h.burn.shifts h.toGood h.angle h.pole zero_lt_one hu ha he)).exists
  refine fired_no_front ht hg ⟨s,hx,fun _ _ hd=>lt_of_not_ge fun hn=>?_⟩
  rcases shorter (hg.toSun.large hT) hg.away.le hm hd hn with hl|hl
  · exact h.high.not_gt hl
  change Dune.Stream.lo p<0 at hl
  unfold Dune.Stream.lo at hl
  linarith only [hl,gate k h.angle h.fair,h.pos]

end Glade

end Chambers.Ascend.Dune
