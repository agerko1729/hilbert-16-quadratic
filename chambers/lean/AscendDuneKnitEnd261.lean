import AscendDuneKnitLanding261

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
theorem weak_turn (h:Near f p) (hs:Ascend.score p=0) (ht:0<t) {e:ℝ} (he:e≠0)
    (hc:∀x∈Ioc 0 t,Touch 1 false f (codeP (stand p (e*x)))):Balance.Home false f:=by
  let g:=fun x=>stand p (e*x)
  have hr:=h.toWeak.rest
  have hu:Weak (param (codeP p)):=by simpa using h.toWeak
  have hg:Tendsto (fun x=>codeP (g x)) (𝓝 0) (𝓝 (codeP p)):=by
    have he:Continuous (fun x=>codeP (g x)):=by simp only [g,stand,Shelf.record];unfold put tilt;fun_prop
    simpa only [g,mul_zero,stand_zero hr] using he.tendsto 0
  obtain ⟨x,hx,hh⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),x∈Ioo 0 t from Ioo_mem_nhdsGT ht).and
    ((hg.eventually hu.near).filter_mono nhdsWithin_le_nhds)).exists
  have hz:Weak (g x):=by
    rw [Shelf.recover] at hh
    apply hh
    simp [g,stand,put]
  apply regular_weak ⟨hz,hc _ (Ioo_subset_Ioc_self hx)⟩
  rw [show g x=stand p (e*x) from rfl,stand_score hr,hs,zero_sub,neg_ne_zero]
  exact mul_ne_zero (tail h.toSun (tall h.toSun h.angle h.away hs.ge)).ne' (mul_ne_zero he hx.1.ne')
theorem weak_zero (h:Near f p) (hs:Ascend.score p=0):Balance.Home false f:=by
  obtain ⟨a⟩:=exists_design h.toWeak
  obtain ⟨c⟩:=a.choice h hs
  rcases lift_peak c h.touch with hr|hr
  · obtain ⟨t,ht,hc⟩:=cap_hit c hr
    exact weak_turn h hs ht (e:= -1) (by norm_num) (by simpa using hc)
  obtain ⟨t,ht,hc⟩:=peak_hit c hr
  exact weak_turn h hs ht (e:=1) one_ne_zero (by simpa using hc)
end Knit
theorem Near.home (h:Near f p):Balance.Home false f:=
  (eq_or_ne (Ascend.score p) 0).elim (Knit.weak_zero h) (regular_weak h)
theorem ordered_of_hitch (h:∀f c m x,Hitch f c m x→Balance.Home false f):Ordered 1 false true:=
  Course.ordered_reduction (fun _ _ h he=>(Near.of_drag h he).home) h
end Arch

end Chambers.Ascend.Dune
