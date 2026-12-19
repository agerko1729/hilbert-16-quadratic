import AscendDuneLoomGraph261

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

theorem exterior (h:Jointly 1 f p m x) (hp:0< iteratedDeriv 2 (Δ p m) x):Descends p m:=by
  obtain ⟨R,hR⟩:=h.hitch.toDrag.deck h.edge.pos h.edge.zero
  have hx:=hR.free _ h.edge
  have ha:=rising₂ (F:=Δ p m) ((h.edge.ray.regular h.edge.zero).1.sub analyticAt_id) (sub_eq_zero.mpr h.edge.fix) h.flat hp
  obtain ⟨y,hy,hB⟩:=((show ∀ᶠy in 𝓝[>] x,y∈Ioo x R from Ioo_mem_nhdsGT hx).and ha).exists
  have ht:=hR.stem.part (h.edge.ray.pos.trans hy.1)
  obtain ⟨t,hT,h₀,_⟩:=find_cross false (f:=Δ p m) hy.2
    (fun t hu=>((ht t hu).regular h.edge.zero).1.sub analyticAt_id) ⟨hB.le,hR.negD.le⟩
  refine ⟨t,⟨h.edge.zero,h.edge.pos,ht t hT,sub_eq_zero.mp h₀⟩,fun z hz he=>?_⟩
  apply (nonpos h.toBend.good h.touch h.hot he).lt_of_ne
  exact fun hh=>(hy.1.trans_le (hT.1.trans hz)).ne' (distinct h.toRed h.side h.beta.le h.flat he hh)

theorem falls (j:Red p m x) (w:LargerSide p) (hz:deriv (Δ p m) x=0)
    (hd:iteratedDeriv 2 (Δ p m) x≤0):∀ᶠr in 𝓝[>] x,Δ p m r<0:=by
  have ha:AnalyticAt ℝ (Δ p m) x:=(j.edge.ray.regular j.edge.zero).1.sub analyticAt_id
  have ht:Δ p m x=0:=sub_eq_zero.mpr j.edge.fix
  rcases hd.lt_or_eq with he|he
  · exact falling₂ ha ht hz he
  have hc:=larger_cubic (L:=0) (R:=x+1) w j.hot (enclosed_good j.edge.surrounds j.edge.zero)
    j.edge.pos j.edge.ray ⟨⟨⟨⟨j.edge.ray.pos,lt_add_one x⟩,ht⟩,hz⟩,he⟩
  exact falling₃ ha ht hz he hc
theorem inactive (j:Red p m x) (w:LargerSide p) (hg:Good p) (hz:deriv (Δ p m) x=0)
    (ht:Touch 1 false f (codeP p)) (hd:iteratedDeriv 2 (Δ p m) x≤0):¬Nonempty (Flight p):=by
  rintro ⟨u⟩
  let h:=hg.toSun.well w.theta hg.pure j.edge.pos j.edge.zero
  obtain ⟨R,hr,hR,hP⟩:=h.past_sign (h.region.finite_fixed hg.pure) hg.away.le j.hot.ne' j.edge u
  obtain ⟨L,hL,hN⟩:=((show ∀ᶠz in 𝓝[>] x,z∈Ioo x R from Ioo_mem_nhdsGT hr).and (falls j w hz hd)).exists
  exact no_dip ht hg ⟨j.edge.zero,j.edge.pos,hL.2,fun _ hh=>hR _ ⟨hL.1.le.trans hh.1,hh.2⟩,hN,hP⟩
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
