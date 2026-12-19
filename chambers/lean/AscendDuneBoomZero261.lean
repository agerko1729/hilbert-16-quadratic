import AscendDuneBoomAir261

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

theorem above₂ {D:ℝ→ℝ}(h:AnalyticAt ℝ D x) (he:D x=0) (hd:deriv D x=0) (hv:0< iteratedDeriv 2 D x):
    ∀ᶠt in 𝓝[<] x,0<D t:=by
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hv
  exact Spur.Close.above h.continuousAt he (Spur.below h.deriv.continuousAt hd
    ((h.deriv.deriv.continuousAt.eventually_mem (Ioi_mem_nhds hv)).filter_mono nhdsWithin_le_nhds))
theorem Pairing.inside (h:Pairing f p m x) (hu:Dock p m R) (hy:0<y) (hR:y<R):0≤Δ p m y:=by
  by_contra! hn
  have hr:=hu.free _ h.edge
  obtain ⟨L,hL,hY,hF⟩:=h.cut hu (lt_min h.edge.ray.pos hy) ((min_le_right _ _).trans_lt hR)
  have hl:=lt_min_iff.mp hL.2
  have hx:ZeroAt (Δ p m) L R x:=⟨⟨hl.1,hr⟩,sub_eq_zero.mpr h.edge.fix⟩
  have hA:AnalyticAt ℝ (Δ p m) x:=(h.edge.ray.regular h.edge.zero).1.sub analyticAt_id
  have cr {a b:ℝ} (ha:L≤a) (hb:b≤R) (he:a<b)
      (hv:Δ p m a<0∧0<Δ p m b ∨ Δ p m b<0∧0<Δ p m a):∃c∈Ioo a b,ZeroAt (Δ p m) L R c:=by
    obtain ⟨c,hc,hv⟩:=Spur.Close.crosses
      ((Duets.span_cont h.edge.zero (hu.stem.part hL.1)).mono (Icc_subset_Icc ha hb)) he.le hv
    exact ⟨c,hc,⟨ha.trans_lt hc.1,hc.2.trans_le hb⟩,hv⟩
  rcases lt_trichotomy x y with he|he|he
  · obtain ⟨z,hz,hv⟩:=((show ∀ᶠr in 𝓝[>] x,r∈Ioo x y from Ioo_mem_nhdsGT he).and
      (rising₂ hA hx.2 h.flat h.positive)).exists
    obtain ⟨a,ha,hc⟩:=cr (hl.1.trans hz.1).le hR.le hz.2 (.inr ⟨hn,hv⟩)
    obtain ⟨b,hb,hd⟩:=cr hl.2.le le_rfl hR (.inl ⟨hn,hu.posD⟩)
    exact hF (.inr (.inl ⟨x,a,b,hz.1.trans ha.1,ha.2.trans hb.1,hx,hc,hd,.inl h.flat⟩))
  · rw [←he,hx.2] at hn;exact hn.false
  obtain ⟨z,hz,hv⟩:=((show ∀ᶠr in 𝓝[<] x,r∈Ioo y x from Ioo_mem_nhdsLT he).and
    (above₂ hA hx.2 h.flat h.positive)).exists
  obtain ⟨a,ha,hc⟩:=cr le_rfl hR.le hl.2 (.inr ⟨hn,hY⟩)
  obtain ⟨b,hb,hd⟩:=cr hl.2.le (hz.2.trans hr).le hz.1 (.inl ⟨hn,hv⟩)
  exact hF (.inr (.inl ⟨a,b,x,ha.2.trans hb.1,hb.2.trans hz.2,hc,hd,hx,.inr (.inr h.flat)⟩))
theorem Pairing.floor (h:Pairing f p m x) (hS:∀u∈Ioc 0 y,HasRay p.field m u) (hy:0<y):0≤Δ p m y:=by
  obtain ⟨R,hu⟩:=h.outer
  rcases lt_or_ge y R with he|he
  · exact h.inside hu hy he
  by_contra! hn
  have hs:∀u∈Icc R y,HasRay p.field m u:=fun u hz=>hS u ⟨hu.length.trans_le hz.1,hz.2⟩
  obtain ⟨u,hv,h₀⟩:=Spur.Close.crosses (Duets.span_cont h.edge.zero hs) he (.inr ⟨hn,hu.posD⟩)
  exact (hu.free u ⟨h.edge.zero,h.edge.pos,hs u (Ioo_subset_Icc_self hv),sub_eq_zero.mp h₀⟩).not_ge hv.1.le

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
