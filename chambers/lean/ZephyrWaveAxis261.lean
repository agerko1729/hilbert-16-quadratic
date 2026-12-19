import ZephyrWaveLeft261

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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
open Arch.Arc.Loom (Window Fold)
local notation "axis" => Arch.Arc.Loom.vertical
theorem lift (p:Params) (t:ℝ):codeP (cool p t)=axis (codeP p) t:=Arch.Arc.Loom.vertical_eq _
variable {D:Shelf.Site→ℝ} {w₀:Shelf.Site}
theorem axis_neg (hd:AnalyticAt ℝ D v) (hp:0<deriv (D ∘ axis v) 0):
    ∀ᶠw in 𝓝 v,D w=0→∀ᶠt in 𝓝[<] (0:ℝ),D (axis w t)<0:=by
  let q:Shelf.Site:=(0,0,0,1)
  have hh (w:Shelf.Site):HasDerivAt (axis w) q 0:=
    (hasDerivAt_const 0 w.1).prodMk ((hasDerivAt_const 0 w.2.1).prodMk
      ((hasDerivAt_const 0 w.2.2.1).prodMk ((hasDerivAt_id' 0).const_add w.2.2.2)))
  have hD {w:Shelf.Site} (h:DifferentiableAt ℝ D w):deriv (D ∘ axis w) 0=fderiv ℝ D w q:=
    (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hh w) (by simp)).deriv
  rw [hD hd.differentiableAt] at hp
  have ht:ContinuousAt (fun w=>fderiv ℝ D w q) v:=hd.fderiv.continuousAt.clm_apply continuousAt_const
  filter_upwards [hd.eventually_analyticAt,ht.eventually_const_lt hp] with w h hh he
  have hv:=eventually_nhdsWithin_sign_eq_of_deriv_pos ((hD h.differentiableAt).trans_gt hh) (by simp [he])
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hs
  exact sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hs)))

def NearStone (f:Coeff) (p:Params) (x:ℝ):=∃ᶠw:Shelf.Site×ℝ in 𝓝 (codeP p,x),∃m,Stone f (param w.1) m w.2
theorem Stone.localizes {m:Plane} (h:Stone f p m x):NearStone f p x:=by
  intro hn;apply hn.self_of_nhds;exact ⟨m,by simpa using h⟩
theorem Stone.underneath (h:Stone f p m x) (hd:∀ᶠt in 𝓝[<] (0:ℝ),D (axis (codeP p) t)<0):Left f D (codeP p):=by
  intro hn
  obtain ⟨t,ht,hs,hh⟩:=(h.foot.and (hd.and (((cool_reg p).eventually hn).filter_mono nhdsWithin_le_nhds))).exists
  exact hh ⟨by rwa [lift],by simpa using ht⟩
theorem prior (h:Window 1 true f D v) (he:Left f D v) (hp:0<deriv (D ∘ axis v) 0):
    ∀ᶠw in 𝓝 v,D w=0→beneath f (param w):=by
  filter_upwards [axis_neg h.smooth hp,eventually_eventually_nhds.mpr (step h he)] with w hw hs hz
  have hh:Tendsto (fun t=>codeP (cool (param w) t)) (𝓝[<] (0:ℝ)) (𝓝 w):=by
    simpa only [Shelf.record] using (cool_reg (param w)).mono_left (show 𝓝[<] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [hw hz,hh.eventually hs] with t ht hc
  rw [Shelf.recover] at hc
  exact hc (by rwa [lift,Shelf.record])
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
