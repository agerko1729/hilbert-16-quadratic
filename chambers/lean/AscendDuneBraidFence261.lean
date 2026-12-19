import AscendDuneBraidBend261
import AscendDuneLoomApproach261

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

open Bautin.Sky (Lee)
open Dune.Course (Track Lift pace)
theorem Pin.fence (h:Pin f p m x) (w:Bay p m) (hf:(Limit.fixed (model p)).Finite)
    (u:Lee p) (hp:0<w.lip u):False:=by
  let hx:=h.edge
  let z:=w.lip u
  have hy:x<z:=(w.lip_at u _).mp (Inlet.within w u hp hx.periodic hx.surrounds hx.launch_mem)
  obtain ⟨hQ,hq⟩:=w.back_hit hx.ray.pos hx.ray.pos hx.hit
  let F:=rayReturn p.field.reverse m
  have hb (r) (hh:r∈Icc x z):HasRay p.field.reverse m r:=by
    rcases hh.1.eq_or_lt with rfl|hh'
    ·exact hQ
    exact (Inlet.caught w u hf hx hh' hh.2).1
  obtain ⟨R,b⟩:=h.outer
  have hF:F x<R:=hq.trans_lt (b.free _ hx)
  obtain ⟨r,hr,hv⟩:=((show ∀ᶠr in 𝓝[>] x,r∈Ioo x z from Ioo_mem_nhdsGT hy).and
    (((hQ.regular w.back_zero).1.continuousAt.eventually_mem (Iio_mem_nhds hF)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ha,he⟩:=(hb r (Ioo_subset_Icc_self hr)).reverse
  rw [reverse_twice] at ha he
  have hh:Δ p m (F r)≤0:=h.floor (fun s hs=>b.stem _ ⟨hs.1,hs.2.trans hv.le⟩) ha.pos
  have hc:ContinuousOn (fun r=> F r-r) (Icc r z):=fun t ht=>
    (((hb t ⟨hr.1.le.trans ht.1,ht.2⟩).regular w.back_zero).1.continuousAt.sub continuousAt_id).continuousWithinAt
  have h₀:0≤F r-r:=by change rayReturn p.field m (F r)-F r≤0 at hh;rw [he] at hh;linarith only [hh]
  obtain ⟨t,ht,hfix⟩:=intermediate_value_Icc' hr.2.le hc ⟨(sub_neg.mpr (Inlet.caught w u hf hx hy le_rfl).2).le,h₀⟩
  exact (hr.1.trans_le ht.1).ne' (h.only (w.forward_fixed (hb t ⟨hr.1.le.trans ht.1,ht.2⟩) (sub_eq_zero.mp hfix)))

variable {g:ℝ→Params} {d:Base} {a r:ℝ}
theorem avoid (h:Track g d a t) {u:Bautin.Sky.Flight (g t)} (l:Lift u) (hp:Good (g t))
    (hr:0<r) (he:∀y,0<y → r*(1+y)≤(-1)*l.act d y)
    (hh:∃ᶠx in 𝓝[<] t,∃m y,Pin f (g x) m y):False:=by
  obtain ⟨m,hz,hy⟩:=hp.toSun.forward
  obtain ⟨x,⟨m,y,hw⟩,hx,hh⟩:=(hh.and_eventually ((l.trend h (.inr rfl) hr he).and
    ((Wall.above h l hy hz hp).filter_mono nhdsWithin_le_nhds))).exists
  let w:Still (g x) m:=⟨hw.toGood,hw.safe,hw.edge.zero,hw.edge.pos⟩
  obtain ⟨v,hv⟩:=l.lee w.toSun (h.q x) (fun y hy=>by linarith only [hx y hy])
  let B:=w.toSun.bay w.pure w.upper w.zero
  have hf:=Limit.simple_finite_fixed (fun a ha=>(w.pure a ha).ne') w.toSun.infinity
  apply hw.fence B hf v
  apply (B.lip_at _ 0).mp
  rw [show FourCycles.launch m 0=m by simp [FourCycles.launch]]
  refine ⟨w.upper,?_⟩
  rw [Lee.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,hv]
  exact hh _ w


end Braid
end Chambers.Ascend.Dune
