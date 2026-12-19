import ZephyrCoveLarge261
import ZephyrCoveSlope261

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
variable (a:Design p) (H:Signed (field (model p)) (vertex p))

def setR (w:Shelf.Site) (x:ℝ):Vars:=((key w,x),w.2.2.2)
def Holds (Y:Row→ℝ) (L:ℝ) (w:Shelf.Site):=Safe a w L ∧
    ∀x∈Icc 0 L,Up Y (key w,x) ∧ Shape a Y (setR w x)
structure Choice (a:Design p) where
  Y:Row→ℝ
  L:ℝ
  pos:0<L
  none:∀x∈Ioc 0 L,¬Cross p (vertex p) x
  hold:∀ᶠw in 𝓝 (codeP p),Holds a Y L w
theorem choice (h:Moor (codeP p)) (hs:Ascend.score p=0):Nonempty (Choice a):=by
  have hr:=a.weak.rest
  obtain ⟨H⟩:=a.weak.zeroTrace.sectionFlow
  obtain ⟨G⟩:=solve (a.regular H)
  have hu:=Arch.Knit.rising (Y:=flip G.Y) G.reg.neg (increase a H G hs)
  have hv:Continuous (fun v:Shelf.Site×ℝ=>setR v.1 v.2):=by unfold setR key;fun_prop
  have hh:=hv.tendsto (codeP p,0)
  have he:setR (codeP p) 0=origin (stem p):=by simp [setR,hr.level,Arch.Knit.origin]
  rw [he] at hh
  obtain ⟨R,hR,hS⟩:=FourCycles.Confinement.prod_radius ((hh.fst_nhds.eventually hu).and (hh.eventually (behaves a H G)))
  have h₀:∃L∈Ioo 0 R,∀x∈Ioc 0 L,¬Cross p (vertex p) x:=by
    rcases em (∃x,Cross p (vertex p) x) with ⟨x,hx⟩|hn
    · obtain ⟨L,hL,hT⟩:=exists_between (lt_min hR hx.ray.pos)
      refine ⟨L,⟨hL,hT.trans_le (min_le_left ..)⟩,fun y hy he=>?_⟩
      exact (hy.2.trans_lt (hT.trans_le (min_le_right ..))).ne (single hr a.weak.angle hs he hx)
    obtain ⟨L,hL,hL'⟩:=exists_between hR
    exact ⟨L,⟨hL,hL'⟩,fun x _ hx=>hn ⟨x,hx⟩⟩
  obtain ⟨L,hL,hN⟩:=h₀
  refine ⟨⟨flip G.Y,L,hL.1,hN,?_⟩⟩
  filter_upwards [safe a h hs hL.1,hS] with w hs hw
  exact ⟨hs,fun x hx=>hw _ (by rw [abs_of_nonneg hx.1];exact hx.2.trans_lt hL.2)⟩
variable {a}
theorem Holds.hit (h:Holds a Y L v) (hx:x∈Ioc 0 L):
    Cross (param v) (a.mark v) x↔ raise Y (key v,x)= -v.2.2.2:=
  ((h.2 _ (Ioc_subset_Icc_self hx)).2 hx.1).1
theorem Holds.slope (h:Holds a Y L v) (hx:x∈Ioc 0 L) (hr:Cross (param v) (a.mark v) x):
    0<deriv (Δ (param v) (a.mark v)) x↔0<rail Y (key v,x):=
  ((h.2 _ (Ioc_subset_Icc_self hx)).2 hx.1).2 hr
def Cap (Y:Row→ℝ) (v:Shelf.Site) (L:ℝ):=∀x∈Ioc 0 L,raise Y (key v,x) < -v.2.2.2
theorem Holds.options (h:Holds a Y L v) (hv:Rig 1 true (param v)):
    Cap Y v L ∨ ∃r,PeakLevel Y (key v) r L ∧ raise Y (key v,r)= -v.2.2.2:=by
  have ht:0< -v.2.2.2:=neg_pos.mpr hv.height
  rcases em (∃x∈Ioc 0 L,Cross (param v) (a.mark v) x) with ⟨x,hx,he⟩|hn
  · obtain ⟨m,z,hg⟩:=hv
    have hm:=hg.toSun.upper_eq hg.pure he.pos he.zero hg.up hg.zero
    rw [hm] at hg
    obtain ⟨y,hy,hw⟩:=hg.rises
    have hp:0<rail Y (key v,x):=(h.slope hx he).mp (hw _ (hg.toGlass.ones hy he).le he)
    have hE:raise Y (key v,x)= -v.2.2.2:=(h.hit hx).mp he
    exact .inr ⟨x,⟨hx,hp,hE.trans_gt ht,fun r hr h₀=>hg.toGlass.ones ((h.hit hr).mpr (h₀.trans hE)) he⟩,hE⟩
  left
  intro x hx
  by_contra! hk
  have hC:ContinuousOn (fun r=>raise Y (key v,r)) (Icc 0 x):=fun y hy=>
    (raise_deriv (h.2 y ⟨hy.1,hy.2.trans hx.2⟩).1.2.2).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hE⟩:=intermediate_value_Icc hx.1.le hC ⟨by simpa [raise] using ht.le,hk⟩
  have hP:0<y:=hy.1.lt_of_ne (by rintro rfl;exact ht.ne (by simpa [raise] using hE))
  have hY:y∈Ioc 0 L:=⟨hP,hy.2.trans hx.2⟩
  exact hn ⟨y,hY,(h.hit hY).mpr hE⟩

end Cove

end Zephyr
end Chambers.Ascend.Dune
