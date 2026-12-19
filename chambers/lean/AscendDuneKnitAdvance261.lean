import AscendDuneKnitHold261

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

namespace Knit
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth coeff)
open FlatSheet (divided)
variable {L R:ℝ}

variable {Y:Row→ℝ} {q:Key} {r:ℝ}

open Design
variable {a:Design p}
def capPath (w:Shelf.Site) (t:ℝ):=put (tilt (key w) (-t)) w.2.2.2
def route (Y:Row→ℝ) (w:Shelf.Site×ℝ) (t:ℝ):=put (tilt (key w.1) t) (raise Y (tilt (key w.1) t,w.2))
theorem cap_reg:Continuous (fun u:Shelf.Site×ℝ=>capPath u.1 u.2):=by unfold capPath put tilt key;fun_prop
theorem route_reg {w:Shelf.Site×ℝ} (h:DifferentiableAt ℝ Y (tilt (key w.1) t,w.2)):
    ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>route Y u.1 u.2) (w,t):=by
  have hu:ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>(tilt (key u.1.1) u.2,u.1.2)) (w,t):=by unfold tilt key;fun_prop
  have hv:ContinuousAt (fun u:(Shelf.Site×ℝ)×ℝ=>Y (tilt (key u.1.1) u.2,u.1.2)) (w,t):=
    h.continuousAt.comp (x:=(w,t)) (f:=fun u:(Shelf.Site×ℝ)×ℝ=>(tilt (key u.1.1) u.2,u.1.2)) hu
  exact hu.fst.fst.prodMk (hu.fst.snd.fst.prodMk (hu.fst.snd.snd.prodMk ((hu.snd.pow 2).mul hv)))
@[simp] theorem cap_zero (v:Shelf.Site):capPath v 0=v:=by simp [capPath]
@[simp] theorem key_put (q:Key) (h:ℝ):key (put q h)=q:=rfl

theorem cap_advance (h:Stays 1 false f (param v)) (hc:Cap Y v L) (ht:0<t)
    (hH:∀x∈Icc 0 t,a.Holds Y L (capPath v x)):Stays 1 false f (param (capPath v t)):=by
  have hG:Stays 1 false f (param (capPath v 0)):=by simpa
  have hv:Continuous (capPath v):=by unfold capPath put tilt;fun_prop
  apply follow hG (fun _ _=>hv.continuousAt) _ t ⟨ht.le,le_rfl⟩
  intro r hr _
  have hW:Window Y (key v) (-r) 0 L:=by
    intro s hs x hx
    have hh: -s∈Icc 0 t:=⟨neg_nonneg.mpr hs.2,by linarith only [hs.1,hr.2]⟩
    simpa [capPath] using ((hH _ hh).2 _ hx).1
  have hU:=hH _ (Ioc_subset_Icc_self hr)
  apply Design.Safe.hard a hU.1 h.1.height
  intro x hx hg
  have hn:=hW.increase (neg_neg_of_pos hr.1) hx
  rw [tilt_zero] at hn
  exact ((hn.trans (hc _ hx)).ne ((hU.hit hx).mp hg)).elim

def TrackPeak (f:Coeff) (Y:Row→ℝ) (L:ℝ) (w:Shelf.Site×ℝ):=
  Stays 1 false f (param w.1) ∧ PeakLevel Y (key w.1) w.2 L ∧ raise Y (key w.1,w.2)=w.1.2.2.2
theorem peak_advance {w:Shelf.Site×ℝ} (h:TrackPeak f Y L w) (ht:0<t)
    (hH:∀x∈Icc 0 t,a.Holds Y L (route Y w x)):Stays 1 false f (param (route Y w t)):=by
  let g:=route Y w
  have he:g 0=w.1:=by simp [g,route,h.2.2]
  have hs:Stays 1 false f (param (g 0)):=by rw [he];exact h.1
  have hu (x:ℝ) (hx:x∈Icc 0 t):ContinuousAt g x:=by
    have hv:=((hH _ hx).2 _ (Ioc_subset_Icc_self h.2.1.1)).1.2.2
    exact (route_reg (t:=x) (w:=w) hv).comp (x:=x) (f:=fun t=>(w,t)) (continuousAt_const.prodMk continuousAt_id)
  apply follow hs hu _ t ⟨ht.le,le_rfl⟩
  intro r hr _
  have hW:Window Y (key w.1) 0 r L:=fun x hx y hy=>((hH _ ⟨hx.1,hx.2.trans hr.2⟩).2 _ hy).1
  have hL:=hW.holds hr.1 (show PeakLevel Y (tilt (key w.1) 0) w.2 L by simpa using h.2.1)
  have hU:=hH _ (Ioc_subset_Icc_self hr)
  apply Design.Safe.hard a hU.1 hL.2.2.1
  intro x hx hg
  apply (hU.slope hx hg).mpr
  rw [hL.2.2.2 _ hx ((hU.hit hx).mp hg)]
  exact hL.2.1
end Knit
end Arch

end Chambers.Ascend.Dune
