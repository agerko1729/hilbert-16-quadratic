import AscendDuneRillFloor261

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

def flock (f:Coeff):Set Row:={v|∃m,Stays 2 false f (param v.1)∧Cross (param v.1) m v.2}
theorem Scene.visible (a:Scene p m) (h:Good p) (hy:0<m.2):
    ∀ᶠw in 𝓝 (codeP p), 0<(a.mark w).2 ∧ (param w).field.eval (a.mark w)=0∧Good (param w):=by
  have he:Good (param (codeP p)):=by simpa
  exact (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds (by simpa [a.point]))).and (a.solved.and he.near)
theorem Pin.flock (h:Pin f p m x):pt p x∈closure (flock f):=by
  obtain ⟨a⟩:=scene h.toSun h.edge.pos h.edge.zero ((determinant ..).trans_gt (h.good.pure _ ((evalu ..).symm.trans h.edge.zero)))
  apply mem_closure_iff_nhds.mpr
  intro U hu
  have ht:=a.robust (Q:=fun v=>v∈U) ⟨h.good,h.safe,h.edge.zero,h.edge.pos⟩ h.hot.ne' (fun y hy=>by rwa [h.only hy])
  obtain ⟨w,k,⟨hy,he,hg⟩,hv⟩:=(h.touch.and_eventually ((Scene.visible a h.good h.edge.pos).and ht)).exists
  obtain ⟨u,z,l⟩:=k.1
  obtain ⟨r,hr⟩:=l.toGlass.cross (by decide)
  rw [hg.toSun.upper_eq hg.pure hy he l.up l.zero] at hr
  exact ⟨_,hv _ hr,_,k,hr⟩
theorem bud.flock (h:bud f p x):∃ᶠu in 𝓝 (pt p x),u∈flock f:=by
  apply mem_closure_iff_frequently.mp
  refine closure_minimal (s:=land f) ?_ isClosed_closure h
  rintro u ⟨m,j⟩
  simpa only [pt,Shelf.record,Prod.mk.eta] using j.flock
theorem bud.flat (h:bud f p x) (w:Good p) (hx:Cross p m x):deriv (Δ p m) x=0:=by
  obtain ⟨a⟩:=scene w.toSun hx.pos hx.zero ((determinant ..).trans_gt (w.pure _ ((evalu ..).symm.trans hx.zero)))
  have he:AnalyticAt ℝ a.gap (pt p x):=(a.reg w.toSun hx.ray hx.zero).1
  rw [a.slope_here he]
  by_contra hn
  have ht:=((Motion.col_reg he ray).continuousAt.eventually_ne hn).and he.eventually_analyticAt
  have hv:=continuousAt_fst (p:=pt p x)
  obtain ⟨u,⟨m,j⟩,⟨hy,hz,hg⟩,h₁,h₂⟩:=((mem_closure_iff_frequently.mp h).and_eventually
    ((hv.eventually (Scene.visible a w hx.pos)).and ht)).exists
  have hu:=j.flat
  rw [hg.toSun.upper_eq hg.pure hy hz j.edge.pos j.edge.zero,a.slope_eq h₂.differentiableAt] at hu
  exact h₁ hu

end Stream.Rill
end Chambers.Ascend.Dune
