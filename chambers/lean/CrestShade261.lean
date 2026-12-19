import CrestOperator261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}

variable {u y:ℝ} {b:ℝ→ℝ}
def shade (b:ℝ→ℝ) (u y:ℝ):= -dslope b u y
theorem shade_cont (hb:ContDiffAt ℝ 2 b y) (hu:ContDiffAt ℝ 2 b u):
    ContinuousAt (shade b u) y:=by
  have he:ContDiffAt ℝ 2 (fun w:Plane=>b w.2) (0,y):=hb.comp (0,y) contDiffAt_snd
  have ht:ContDiffAt ℝ 2 (fun w:Plane=>b w.2) (0,u):=hu.comp (0,u) contDiffAt_snd
  have hd:=RootsChart.cut_one (u:=u) he ht
  have hg:ContinuousAt (fun t:ℝ=>((0:ℝ),t)) y:=by fun_prop
  exact (hd.continuousAt.comp_of_eq hg rfl).neg
theorem unshade (h:b u=0) (y:ℝ):b y=(u-y)*shade b u y:=by
  have he:=RootsChart.uncut (fun w:Plane=>b w.2) (0,y) u
  change b y=b u+(y-u)*dslope b u y at he
  unfold shade;rw [he,h];ring
theorem shade_head (h:deriv b u<0):0<shade b u u:=by simpa [shade] using neg_pos.mpr h
theorem shade_body (h:b u=0) (hy:y<u) (hb:0<b y):0<shade b u y:=by
  rw [unshade h y] at hb
  exact pos_of_mul_pos_right hb (sub_nonneg.mpr hy.le)
end Transfer
end Chambers.Crest