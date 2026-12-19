import ZephyrCoveHold261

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
open Arch.Knit (capPath cap_reg cap_zero)
variable {a:Design p}
def route (Y:Row→ℝ) (w:Shelf.Site×ℝ) (t:ℝ):=put (tilt (key w.1) t) (-raise Y (tilt (key w.1) t,w.2))

theorem route_reg {w:Shelf.Site×ℝ} (h:DifferentiableAt ℝ Y (tilt (key w.1) t,w.2)):
    ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>route Y u.1 u.2) (w,t):=by
  have hu:ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>(tilt (key u.1.1) u.2,u.1.2)) (w,t):=by unfold Arch.Knit.tilt key;fun_prop
  have hv:ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>Y (tilt (key u.1.1) u.2,u.1.2)) (w,t):=
    h.continuousAt.comp (x:=(w,t)) (f:=fun u:(Shelf.Site×ℝ)×ℝ=>(tilt (key u.1.1) u.2,u.1.2)) hu
  exact hu.fst.fst.prodMk (hu.fst.snd.fst.prodMk (hu.fst.snd.snd.prodMk (((hu.snd.pow 2).mul hv).neg)))



theorem cap_advance (h:Stays 1 true f (param v)) (hc:Cap Y v L) (ht:0<t)
    (hH:∀x∈Icc 0 t,Holds a Y L (capPath v x)):Stays 1 true f (param (capPath v t)):=by
  have hG:Stays 1 true f (param (capPath v 0)):=by simpa
  have hv:Continuous (capPath v):=by unfold capPath put Arch.Knit.tilt;fun_prop
  apply follow hG (fun _ _=>hv.continuousAt) _ t ⟨ht.le,le_rfl⟩
  intro r hr _
  have hW:Window Y (key v) (-r) 0 L:=by
    intro s hs x hx
    have hh: -s∈Icc 0 t:=⟨neg_nonneg.mpr hs.2,by linarith only [hs.1,hr.2]⟩
    simpa [capPath] using ((hH _ hh).2 _ hx).1
  have hU:=hH _ (Ioc_subset_Icc_self hr)
  apply hU.1.hard h.1.height
  intro x hx hg
  have hn:=hW.increase (neg_neg_of_pos hr.1) hx
  rw [Arch.Knit.tilt_zero] at hn
  exact ((hn.trans (hc _ hx)).ne ((hU.hit hx).mp hg)).elim

def TrackPeak (f:Coeff) (Y:Row→ℝ) (L:ℝ) (w:Shelf.Site×ℝ):=
  Stays 1 true f (param w.1) ∧ PeakLevel Y (key w.1) w.2 L ∧ raise Y (key w.1,w.2)= -w.1.2.2.2
theorem peak_advance {w:Shelf.Site×ℝ} (h:TrackPeak f Y L w) (ht:0<t)
    (hH:∀x∈Icc 0 t,Holds a Y L (route Y w x)):Stays 1 true f (param (route Y w t)):=by
  let g:=route Y w
  have he:g 0=w.1:=by simp [g,route,h.2.2]
  have hs:Stays 1 true f (param (g 0)):=by rw [he];exact h.1
  have hu (x:ℝ) (hx:x∈Icc 0 t):ContinuousAt g x:=by
    have hv:=((hH _ hx).2 _ (Ioc_subset_Icc_self h.2.1.1)).1.2.2
    exact (route_reg (t:=x) (w:=w) hv).comp (x:=x) (f:=fun t=>(w,t)) (continuousAt_const.prodMk continuousAt_id)
  apply follow hs hu _ t ⟨ht.le,le_rfl⟩
  intro r hr _
  have hW:Window Y (key w.1) 0 r L:=fun x hx y hy=>((hH _ ⟨hx.1,hx.2.trans hr.2⟩).2 _ hy).1
  have hL:=hW.holds hr.1 (show PeakLevel Y (tilt (key w.1) 0) w.2 L by simpa using h.2.1)
  have hU:=hH _ (Ioc_subset_Icc_self hr)
  apply hU.1.hard (neg_neg_of_pos hL.2.2.1)
  intro x hx hg
  apply (hU.slope hx hg).mpr
  have he:raise Y (tilt (key w.1) r,x)=raise Y (tilt (key w.1) r,w.2):=by
    simpa [g,route,put,key] using (hU.hit hx).mp hg
  rw [hL.2.2.2 _ hx he]
  exact hL.2.1

end Cove

end Zephyr
end Chambers.Ascend.Dune
