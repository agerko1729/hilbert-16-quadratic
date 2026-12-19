import AscendDuneArcTip261
import AscendClockGuide261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)
variable {h:Thread p m}

theorem alpha (j:Red p m x) (w:LargerSide p):p.α<0:=by
  obtain ⟨G,P,r,hG,hv,hP,_⟩:=middle j.edge j.kink
  have hm:m∈p.field.marks:=⟨_,strong_orbit hP.periodic j.edge.zero (horiz p) j.hot.ne' hv⟩
  rcases Params.sign_of_upper_mark w.hp j.edge.pos hm with ⟨he,_⟩|⟨he,_⟩|⟨_,ha⟩
  · exact (j.hot.not_gt he).elim
  · exact (j.hot.ne' he).elim
  exact ha
theorem improving (j:Red p m x) (w:LargerSide p) (hb:FullBox p b)
    (hn:col h.val rad (loc p x)=0) (h₂:Motion.Q h.val (loc p x) rad rad=0):
    0<Joint.diffAt p h.val (Joint.pure p) x:=by
  have hu:AnalyticAt ℝ h.val (loc p x):=(h.reg j.edge.ray j.edge.zero).1
  have hS:slice (h.val ∘ Joint.chart p) 0=(fun t=>h.val (t,base p)):=by
    funext t;change h.val (Joint.chart p (t,0))=_
    rw [Joint.chart_zero];rfl
  have he:deriv (slice (h.val ∘ Joint.chart p) 0) x=0:=by
    rw [hS,radial hu.differentiableAt];exact hn
  have he':iteratedDeriv 2 (slice (h.val ∘ Joint.chart p) 0) x=0:=by
    rw [hS,radial_two hu];exact h₂
  have hα:=alpha j w
  have hi:ChamberClock.admissible p:=⟨w.pos,⟨w.left,w.right⟩,hα.ne⟩
  have hA:p.direction.A≠0:=(Y_wide_first hb).ne'
  have hoff:(h.mark (base p)).2≠p.A:=by rw [h.point];exact (j.above w.hp).ne'
  have hX:Cross p (h.mark (base p)) x:=h.point.symm ▸ j.edge
  obtain ⟨g⟩:=Joint.raw h.smooth hX.pos hX.zero hX.ray (sub_eq_zero.mpr hX.fix)
  obtain ⟨a⟩:=g.bundle hi hA hoff
  obtain ⟨G,P,r,hg,_,hr,hv⟩:=middle j.edge j.kink
  have hc:=ChamberSourceVariation.physical_cap (p:=p)
    ⟨w.pos,⟨w.left,w.right⟩,hα⟩ (.inr ⟨w.theta,hb.beta.le⟩) hg hr hv
  obtain ⟨hB,ht,_⟩:=ChamberClock.regular_higher hi (.inr hc) a.s he he'
  have hk:κ p<0:=by
    have hz:0<p.R p.A:=(height_eq w.hp).trans_gt ((wide_alpha w).mp hα)
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) w.pos
  have hβ:0<col h.val bias (loc p x):=(Joint.cols hu.differentiableAt).2.symm.trans_gt hB
  change deriv (FourCycles.Restoration.ratio (h.val ∘ Joint.chart p)) x / κ p<0 at ht
  rw [(Joint.pure_D hu hβ.ne').deriv,div_lt_iff_of_neg hk,zero_mul,
    div_pos_iff_of_pos_right (sq_pos_of_pos hβ)] at ht
  exact ht
end Arc
end Arch

end Chambers.Ascend.Dune
