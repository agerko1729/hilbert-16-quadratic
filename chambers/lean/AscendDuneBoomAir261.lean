import AscendDuneKnobEnd261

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

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

theorem no_board (h:Board p m R) (hi:0≤p.field.trace m) (ht:Touch 2 false f (codeP p)):False:=by
  obtain ⟨a⟩:=scene h.toSun h.upper h.zero (good_det h.good)
  have he:Board (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point]
  obtain ⟨v,⟨z,_,hz⟩,hh,hK⟩:=(ht.rig.and_eventually
    ((he.around a.smooth (by simpa [a.point])).and a.solved)).exists
  have hh:=hh hK
  rw [hh.toSun.upper_eq hh.pure hh.upper hh.zero hz.up hz.zero] at hz
  exact hh.no_climbs hz.rises₂
theorem dock (h:Still p m) (hh:Top p) (hg:m∈p.field.good) (hi:0≤p.field.trace m)
    (ht:Touch 2 false f (codeP p)) (hn:(Duets.Limits p m).Nonempty):∃R,Dock p m R:=by
  obtain ⟨R,hR,hS,hF,hD⟩:=h.collar hn
  rcases lt_or_gt_of_ne hD with he|he
  · exact (no_board ⟨h,hh,hg,hR,hS,hF,he⟩ hi ht).elim
  exact ⟨R,h,hh,hg,hR,hS,hF,he⟩
structure Pairing (f:Coeff) (p:Params) (m:Plane) (x:ℝ):Prop extends Red p m x where
  side:LargerSide p
  away:0<p.β
  flat:deriv (Δ p m) x=0
  safe:¬circuit (model p)
  touch:Touch 2 false f (codeP p)
theorem Pairing.good (h:Pairing f p m x):Good p:=by
  obtain ⟨_,hb⟩:=h.toRed.box h.side h.away.le
  exact box_good hb h.side (h.toRed.short hb)
theorem Pairing.still (h:Pairing f p m x):Still p m:=⟨h.good,h.safe,h.edge.zero,h.edge.pos⟩
theorem Pairing.top (h:Pairing f p m x):Top p:=by
  obtain ⟨_,hb⟩:=h.toRed.box h.side h.away.le
  have hh:LowerHard p:=fun _ _ hg hz he hs=>hb.back hg hz he hs
  simpa using Channel.shelter (by simpa using h.good) (by simpa using hh) h.touch
theorem Pairing.outer (h:Pairing f p m x):∃R,Dock p m R:=
  dock h.still h.top (enclosed_good h.edge.surrounds h.edge.zero) h.hot.le h.touch ⟨x,.inr h.edge⟩
theorem pair (h:Jointly 2 f p m x):Pairing f p m x:=⟨h.toRed,h.side,h.beta,h.flat,h.safe,h.touch⟩
theorem Pairing.cut (h:Pairing f p m x) (hu:Dock p m R) (hy:0<y) (hR:y<R):
    ∃L∈Ioo 0 y,0<Δ p m L ∧ ¬FourCountingMultiplicity (Δ p m) L R:=by
  obtain ⟨L,hL,he⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 y from Ioo_mem_nhdsGT hy).and
    ((source_sign hu.good h.hot).filter_mono nhdsWithin_le_nhds)).exists
  have hv:=he (hu.stem _ ⟨hL.1,(hL.2.trans hR).le⟩)
  exact ⟨L,hL,hv,larger_bound h.side h.away.le h.hot (alpha h.toRed h.side) hu.good h.edge.pos
    (hu.stem.part hL.1) hv hu.posD.ne'⟩
theorem Pairing.positive (h:Pairing f p m x):0< iteratedDeriv 2 (Δ p m) x:=by
  by_contra! hn
  obtain ⟨R,hR⟩:=h.outer
  have hr:=hR.free _ h.edge
  obtain ⟨L,hL,hY,hF⟩:=h.cut hR h.edge.ray.pos hr
  obtain ⟨y,hy,he⟩:=((show ∀ᶠr in 𝓝[>] x,r∈Ioo x R from Ioo_mem_nhdsGT hr).and
    (falls h.toRed h.side h.flat hn)).exists
  obtain ⟨b,hb,hZ⟩:=Spur.Close.crosses (Duets.span_cont h.edge.zero (hR.stem.part (h.edge.ray.pos.trans hy.1)))
    hy.2.le (.inl ⟨he,hR.posD⟩)
  have hx:ZeroAt (Δ p m) L R x:=⟨⟨hL.2,hr⟩,sub_eq_zero.mpr h.edge.fix⟩
  have hu:ZeroAt (Δ p m) L R b:=⟨⟨hL.2.trans (hy.1.trans hb.1),hb.2⟩,hZ⟩
  rcases hn.eq_or_lt with he|he
  · exact hF (.inr (.inr (.inr (.inl ⟨x,b,(hy.1.trans hb.1).ne,⟨⟨hx,h.flat⟩,he⟩,hu⟩))))
  have hA:AnalyticAt ℝ (Δ p m) x:=(h.edge.ray.regular h.edge.zero).1.sub analyticAt_id
  obtain ⟨a,ha,hN⟩:=((show ∀ᶠr in 𝓝[<] x,r∈Ioo L x from Ioo_mem_nhdsLT hL.2).and
    (Spur.Close.lower₂ hA hx.2 h.flat he)).exists
  obtain ⟨c,hc,hC⟩:=Spur.Close.crosses
    ((Duets.span_cont h.edge.zero (hR.stem.part hL.1)).mono (Icc_subset_Icc_right (ha.2.trans hr).le))
    ha.1.le (.inr ⟨hN,hY⟩)
  exact hF (.inr (.inl ⟨c,x,b,hc.2.trans ha.2,hy.1.trans hb.1,⟨⟨hc.1,hc.2.trans (ha.2.trans hr)⟩,hC⟩,
    hx,hu,.inr (.inl h.flat)⟩))
theorem Pairing.contact (h:Pairing f p m x):Jointly 2 f p m x:=⟨⟨h.toRed,h.side,h.away,h.flat,h.positive.ne'⟩,h.safe,h.touch⟩

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
