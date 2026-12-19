import AscendValeSouth261
import AscendDaleRegion261
import SkiesMiddleBasin261
import AscendBasinFirm261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Confinement
open Bautin.Sky
open Skies.Median (Crowded)
variable {f : Coeff}

theorem pure_of_no_saddles (hs : SimpleZeros f) (hh : ¬(Zeros.saddles f).Nonempty) : Pure f := by
  intro t ht
  exact (hs t ht).lt_or_gt.resolve_left fun he => hh ⟨t,ht,he⟩

theorem west_any (h : Area p) (hq : 0<p.q) (hc : p.C<0) (hs : SimpleZeros (model p))
    (hy : 0<m.2) (hm : Crowded (model p) m) (N : Network (model p)) : west∈N.knots := by
  have hu := only_up h hq hc
  by_cases hh : (Zeros.saddles (model p)).Nonempty
  · exact hu.west_knot hy.le (Skies.Median.secondary_control h hq hc hy hm hs hh N).1
  exact west_only hu h.range h.theta.ne' (south h.pos hq h.right h.theta h.alpha (h.top hc))
    (pure_of_no_saddles hs hh) N

theorem flight (h : Area p) (hq : 0<p.q) (hc : p.C<0) (hs : SimpleZeros (model p))
    (hy : 0<m.2) (hm : Crowded (model p) m) (hn : circuit (model p)) : Nonempty (Flight p) := by
  obtain ⟨N⟩ := network_of_circuit hn
  exact (only_up h hq hc).flight (west_any h hq hc hs hy hm N)

theorem circle (t : Cross p m r) : Binest.Circle (model p) m (Set.range t.L.z) :=
  ⟨by rw [model_field];exact t.periodic,t.surrounds,(evalu ..).symm.trans t.zero⟩

theorem crowd_weak (t : Cross p m r) (ht : p.field.trace m=0) : Crowded (model p) m :=
  Crowded.weak (circle t) ((trace ..).symm.trans ht)

theorem crowd (t : Cross p m r) (u : Cross p m s) (he : r≠s) : Crowded (model p) m :=
  Crowded.many (circle t) (circle u) (Last.separated t u he)

theorem dale (h : Area p) (hq : 0<p.q) (hc : p.C<0) (hy : 0<m.2) (he : p.field.eval m=0) : Dale p m := by
  have hd {x : Plane} (ha : 0<x.2) (hb : p.field.eval x=0) : 0<p.field.det x := by
    rw [(axis_zero h hb).2.2.2.1]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos ha) (slope_neg p (h.bounds hq) ha (.inr hc.le))
  exact ⟨h.theta,hy,he,hd hy he,fun _ ha hb => h.same hb he ha hy (hd ha hb).le (hd hy he).le⟩

end Chambers.Ascend.Basin.Vale
