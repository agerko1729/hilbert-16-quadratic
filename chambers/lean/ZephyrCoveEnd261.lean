import ZephyrCoveLanding261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Cove
open Arch.Knit (Key Row Vars key stem tilt put put_stem raise frame W M yard Up Window PeakLevel rail rising solve Graph raise_deriv)
open Arch.Reel (Design Pole)
open FourCycles.Confinement (Signed)
local notation "DN" => Arch.Knit.D
local notation "base" => Arch.Reel.Design.base
local notation "origin" => Arch.Knit.origin
variable {t L R:ℝ} {Y:Row→ℝ}
open Arch.Knit (stand)
theorem strand (a:Design p) (c:Choice a) (hz:Ascend.score p=0):
    ∀ᶠt in 𝓝 (0:ℝ),t≠0→Touch 1 true f (codeP (stand p t))→Home f:=by
  let S:=fun t=>put (tilt (stem p) t) 0
  have hS:Tendsto S (𝓝 0) (𝓝 (codeP p)):=by
    have hu:Continuous S:=by unfold S put Arch.Knit.tilt;fun_prop
    simpa [S,put_stem a.weak.rest] using hu.tendsto 0
  filter_upwards [hS.eventually c.hold] with t he hn ht
  obtain ⟨R,hD,_⟩:=he.1
  have k:Good (stand p t):=hD.toGood
  have u:Rest (stand p t):=hD.toGood.sheet rfl
  have hA:Air (stand p t):=⟨k,a.weak.angle,u.pole⟩
  apply Bluff.regular hA hD.safe _ ht
  rw [←u.grade]
  change Arch.Reel.Design.pressure (tilt (stem p) t)≠0
  rw [press,a.pressure_eq,hz,zero_add]
  exact mul_ne_zero (positive a hz).ne' hn
theorem home (h:Air p) (hc:¬circuit (model p)) (ht:Touch 1 true f (codeP p)):Home f:=by
  by_cases hv:Ascend.score p=0
  swap;exact Bluff.regular h hc hv ht
  have hw:=ht.moor (by simpa using h.toGood) h.height (by simpa using hc) (by simpa using h.top)
  obtain ⟨a⟩:=Arch.Reel.exists_design ⟨h.toGood,h.level,h.angle⟩
  obtain ⟨b⟩:=choice a hw hv
  have hs:=strand (f:=f) a b hv
  rcases lift_peak b ht with hg|hg
  · obtain ⟨u,hu,hg⟩:=cap_hit b hg
    have hn:Tendsto (fun t:ℝ=> -t) (𝓝 0) (𝓝 0):=by simpa using continuous_neg.tendsto (0:ℝ)
    obtain ⟨t,hp,hj⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 u from Ioo_mem_nhdsGT hu).and
      ((hn.eventually hs).filter_mono nhdsWithin_le_nhds)).exists
    exact hj (neg_ne_zero.mpr hp.1.ne') (hg _ (Ioo_subset_Ioc_self hp))
  obtain ⟨u,hu,hg⟩:=peak_hit b hg
  obtain ⟨t,hp,hj⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 u from Ioo_mem_nhdsGT hu).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact hj hp.1.ne' (hg _ (Ioo_subset_Ioc_self hp))
theorem weak (h:Zephyr.Weak f):Home f:=by
  obtain ⟨p,a,h,hz⟩:=h
  have he:p.R p.A=0:=by
    rcases lt_trichotomy (p.R p.A) 0 with hs|hs|hs
    · exact ((show p.field.trace a<0 from h.toGood.heat (b:=true) h.up h.zero hs).ne hz).elim
    · exact hs
    exact ((show 0<p.field.trace a from h.toGood.heat (b:=false) h.up h.zero hs).ne' hz).elim
  have hv:p.α=0:=by rw [Params.α,he,neg_zero,zero_div]
  exact home ⟨h.toGood,h.angle,hv⟩ h.calm h.touch
end Cove

end Zephyr
end Chambers.Ascend.Dune
