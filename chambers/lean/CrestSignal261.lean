import CrestScene261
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
namespace Bend
variable (d:Bend) {u:ℝ}

def Raised (w:State):=DifferentiableAt ℝ (d.R w.1.2.2) w.2.1 ∧
  0<wedge (fderiv ℝ (d.R w.1.2.2) w.2.1 (left w)) (vel (past w.1) (d.image w))
def Fired (w:State):=w.2.1≠0 → ∀ a:ℝ,left w=a • w.2.1 → 0<a
theorem boost {w:State} (h:d.stripe w) (ht:0<d.height w) {v:Plane} (hv:0<wedge v (d.speed w)):
    0<wedge v (vel (past w.1) (d.image w)):=by
  rw [h.2.2];convert mul_pos ht hv using 1;simp [wedge];ring

theorem raise {w:State} (hc: ContDiffAt ℝ 1 d.B w.2.1)
    (hp:0<wedge (d.pressure w) (d.speed w)):∀ᶠ z in 𝓝 w,
      d.stripe z → 0<d.height z → 0<z.1.2.2 → d.Raised z:=by
  have hg:=d.pressure_cont hc
  have hu:=d.speed_cont.continuousAt (x:=w)
  have hh:ContinuousAt (fun z:State=>wedge (d.pressure z) (d.speed z)) w:=
    (hg.fst.mul hu.snd).sub (hg.snd.mul hu.fst)
  filter_upwards [hh.eventually_const_lt hp,continuousAt_snd.fst.eventually (hc.eventually (by norm_num))]
    with z hz he hs ht hv
  exact d.outward (he.differentiableAt (by norm_num)) hv (d.boost hs ht hz)

def plus (w:State):=d.force w+(Wheel.ratio w.2.1 (left w)) • d.B w.2.1
theorem plus_cont {w:State} (hn:w.2.1≠0):ContinuousAt d.plus w:=by
  have hu:ContinuousAt (fun v:State=>Wheel.ratio v.2.1 (left v)) w:=
    (Wheel.ratio_cont hn).comp_of_eq (continuousAt_snd.fst.prodMk left_cont.continuousAt) rfl
  exact d.force_cont.continuousAt.add (hu.smul ((d.cont.comp continuous_snd.fst).continuousAt))
theorem resting {w:State} (he:left w=0):d.plus w=d.pressure w:=by
  change d.force w+Wheel.ratio _ _ • _=d.force w+fderiv ℝ _ _ (left w)
  rw [he,map_zero];simp [Wheel.ratio]
theorem fire {w:State} (hn:w.2.1≠0) (he:left w=0) (hp:0<wedge (d.pressure w) (d.speed w)):
    ∀ᶠ z in 𝓝 w, d.stripe z → 0<d.height z → 0<z.1.2.2 →
    0≤spin (past z.1) (d.image z) → Fired z:=by
  have hg:=d.plus_cont hn
  have hu:=d.speed_cont.continuousAt (x:=w)
  have hh:ContinuousAt (fun z:State=>wedge (d.plus z) (d.speed z)) w:=
    (hg.fst.mul hu.snd).sub (hg.snd.mul hu.fst)
  rw [←d.resting he] at hp
  filter_upwards [hh.eventually_const_lt hp] with z hz hs ht hv ha hx a he
  have hj:=d.boost hs ht hz
  unfold plus at hj
  rw [he,Wheel.ratio_scale hx] at hj
  exact d.axial hv he ha hj
end Bend
end Chambers.Crest