import AscendDuneRillVelocity261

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

open Joint (loc)
open Motion (col)
variable {d:Base}
theorem origin_debit (a:Load.Thread p m) (hp:Sun p) (hh:0≤H p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    col a.val (Joint.pivot p 0) (loc p x)≤0∧(0<H p→col a.val (Joint.pivot p 0) (loc p x)<0):=by
  have hu:AnalyticAt ℝ a.val (loc p x):=(a.reg hx.ray hx.zero).1
  have hr:col a.val rad (loc p x)=0:=by
    unfold loc
    rw [←radial (D:=a.val) hu.differentiableAt]
    simpa only [Load.Thread.here] using hd
  have he:Cross p (a.mark (base p)) x:=a.point.symm ▸ hx
  have h₀:a.val (loc p x)=0:=sub_eq_zero.mpr he.fix
  obtain ⟨w⟩:=Joint.raw a.smooth he.pos he.zero he.ray h₀
  obtain ⟨q,hq⟩:=w.regular hp.range
  exact Response.debit hq h₀ hr hp hh rfl
theorem impulse (a:Scene p m) (hp:Sun p) (hx:Cross p m x) (d:Base):
    fderiv ℝ a.gap (pt p x) (crosswind p d,0)=col a.thread.val (0,speedF p d) (loc p x):=by
  let F:=fun t=>(x,fitline p d t)
  let G:=fun t:ℝ=>(codeP p+t • crosswind p d,x)
  have h₁:HasDerivAt F (0,speedF p d) 0:=(hasDerivAt_const ..).prodMk (derivative hp d)
  have h₂:HasDerivAt G (crosswind p d,0) 0:=by
    simpa only [G,one_smul] using ((((hasDerivAt_id' (0:ℝ)).smul_const (crosswind p d)).const_add (codeP p)).prodMk (hasDerivAt_const 0 x))
  have hu:F 0=loc p x:=by simp [F,startF hp,loc]
  have hv:G 0=pt p x:=by simp [G,pt]
  have he:a.thread.val ∘ F=a.gap ∘ G:=by
    funext t
    change a.thread.val (x,fitline p d t)=a.gap (G t)
    rw [a.thread_eq,mapF,street_eq hp]
  have hX:=((a.thread.reg hx.ray hx.zero).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₁ hu.symm)
  rw [he] at hX
  exact ((a.reg hp hx.ray hx.zero).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₂ hv.symm).unique hX
theorem decrease (a:Scene p m) (hp:Sun p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (hh:0≤H p) (hs:0≤s) (hu:0<H p∨0<s):
    fderiv ℝ a.gap (pt p x) (crosswind p (wind p s 0),0)<0:=by
  rw [impulse a hp hx,speedF_eq hp,zero_smul,add_zero]
  have he:=origin_debit a.thread hp hh hx hd
  have hg:0<col a.thread.val shear (loc p x):=a.thread.push hp hx hd (Load.light _ 1 0 (by simp))
  unfold col at *
  rw [map_sub,map_smul,smul_eq_mul]
  rcases hu with h|h
  · exact sub_neg.mpr ((he.2 h).trans_le (mul_nonneg hs hg.le))
  exact sub_neg.mpr (he.1.trans_lt (mul_pos h hg))

end Stream.Rill
end Chambers.Ascend.Dune
