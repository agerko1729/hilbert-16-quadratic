import AscendDuneArchRoll261
import AscendDuneArchFlag261
import AscendDuneArchHike261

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

open FourCycles Confinement
open Bautin.Sky.Flight (past)
open Chambers.Angle (spin)
variable {w:Space} {z:ℝ→Space} {u:Flight p}

theorem inner_dip (h:Rest p) (hs:Ascend.score p<0) (he:0<x):
    ∃a∈Ioo 0 x,HasRay p.field (vertex p) a ∧ Δ p (vertex p) a<0:=by
  have hu:=Chambers.Hopf.zeroTrace ((trace ..).symm.trans h.weak) ((determinant ..).symm.trans_gt h.positive)
  obtain ⟨H⟩:=hu.sectionFlow
  obtain ⟨R,hR,h₁⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H hu)
  obtain ⟨a,ha,hv⟩:=negative_test ((evalu ..).symm.trans h.zero) ((trace ..).symm.trans h.weak)
    ((determinant ..).symm.trans_gt h.positive) (neg_first h hs) (lt_min he hR)
  have hh:=h₁.self_of_nhds a (by rw [abs_of_pos ha.1];exact ha.2.trans_le (min_le_right ..))
  simp only [FourCycles.Flow.field_coefficients,model_field] at hh
  exact ⟨a,⟨ha.1,ha.2.trans_le (min_le_left ..)⟩,hh h.zero ha.1,hv⟩
theorem dark (h:Rest p) (hu:Good p) (ht:p.θ<0) (hs:Ascend.score p<0)
    (hf:Touch 1 false f (codeP p)):¬Nonempty (Flight p):=by
  let w:=hu.toSun.well ht hu.pure (m:=vertex p) hu.pos h.zero
  have hd:=w.region.finite_fixed hu.pure
  rintro ⟨u⟩
  obtain ⟨a,ha,h₀,h₁⟩:=inner_dip h hs (w.edge_pos u)
  have hk:p.field.trace (vertex p)^2<4*p.field.det (vertex p):=by rw [h.weak];linarith only [h.positive]
  obtain ⟨y,hy⟩:=fallback w hd hk ha.2 h₀ h₁
  obtain ⟨_,_,hl⟩:=w.weak_dip hd h.weak (neg_first h hs) hy u
  exact no_dip hf hu hl
theorem basement (h:Good p) (ha:p.α=0) (hs:Ascend.score p<0) (hf:Touch 1 false f (codeP p))
    (he:0<x) (hr:Duets.Stem p (vertex p) x):Δ p (vertex p) x≤0:=by
  by_contra! hn
  have hw:=h.rest ha
  obtain ⟨a,hA,_,hv⟩:=inner_dip hw hs he
  exact no_dip hf h (m:=vertex p) ⟨hw.zero,h.pos,hA.2,hr.part hA.1,hv,hn⟩
theorem maximum (h:Near f p) (hs:Ascend.score p<0) (hx:Cross p (vertex p) x):
    IsLocalMax (Δ p (vertex p)) x:=by
  obtain ⟨r,hr,hR⟩:=Duets.longer hx
  filter_upwards [Ioo_mem_nhds hx.ray.pos hr] with a ha
  rw [show Δ p (vertex p) x=0 from sub_eq_zero.mpr hx.fix]
  exact basement h.toGood h.pole hs h.touch ha.1 (fun y hy=>hR y ⟨hy.1,hy.2.trans ha.2.le⟩)
structure Hook (f:Coeff) (p:Params) (x:ℝ):Prop extends Near f p where
  low:Ascend.score p<0
  edge:Cross p (vertex p) x
theorem Hook.flat (h:Hook f p x):deriv (Δ p (vertex p)) x=0:=(maximum h.toNear h.low h.edge).deriv_eq_zero
theorem boundary (h:Near f p) (hq:1/3<p.q) (hr:largeRadius p≤p.A) (hs:Ascend.score p<0):
    Balance.Home false f:=by
  have he:Benign p:=.inr ((FourCycles.One.threshold_eq h.range h.left h.k_pos).mpr hr)
  have hu:=h.stays (.inr ⟨he,hs⟩)
  have hz:ContinuousAt (fun a=>chart p a p.β) p.A:=by unfold chart;fun_prop
  rw [←origin h.toWeak.rest] at hu
  obtain ⟨a,ha,hz⟩:=(eventually_mem_nhdsWithin.and
    ((hz.eventually hu).filter_mono (nhdsWithin_le_nhds (s:=Ioi p.A)))).exists
  have hk:Near f (point p a p.β):=hz rfl
  exact (le_or_gt (Ascend.score (point p a p.β)) 0).elim (upper hk ⟨hq,hr.trans_lt ha⟩) (positive hk)
end Arch

end Chambers.Ascend.Dune
