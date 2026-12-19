import AscendDuneTwigClean261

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

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

namespace Tie
open Balance (unit C A atP tent cap)
variable {t:Plane} {β:ℝ}
def base (b:Bool) : Set Plane := {t|0<t.1 ∧ t.1<1 ∧ 0<t.2 ∧ side b (3*t.1-1) ∧ t.2=1}
theorem convex : Convex ℝ (base b) := by
  intro x hx y hy a r ha hr he
  have ht {x y:ℝ} (s:ℝ) : 1-s*(a*x+r*y)=a*(1-s*x)+r*(1-s*y) := by linarith only [he]
  refine ⟨(convex_Ioi (0:ℝ)) hx.1 hy.1 ha hr he,(convex_Iio (1:ℝ)) hx.2.1 hy.2.1 ha hr he,
    (convex_Ioi (0:ℝ)) hx.2.2.1 hy.2.2.1 ha hr he,?_,?_⟩
  · change side b (3*(a*x.1+r*y.1)-1)
    rw [show 3*(a*x.1+r*y.1)-1=a*(3*x.1-1)+r*(3*y.1-1) by linarith only [he]]
    exact convex_sign hx.2.2.2.1 hy.2.2.2.1 ha hr he
  change a*x.2+r*y.2=1
  rw [hx.2.2.2.2,hy.2.2.2.2,mul_one,mul_one,he]
theorem sun (h:t∈base b) : Sun (atP t β) := by
  have hq:=h.1
  have hk:=sub_pos.mpr h.2.1
  have ha:=h.2.2.1
  refine ⟨(show 0<A t by unfold A;positivity),hq,h.2.1,neg_neg_of_pos (by positivity),?_⟩
  change 0<1+4*(1-t.1)*C t
  rw [show 1+4*(1-t.1)*C t=1/(1+2*t.1)^2 by unfold C;field_simp;ring]
  positivity
theorem angle (h:t∈base b) : (atP t β).θ=0 := by
  have hq:=h.1
  have hk:=sub_pos.mpr h.2.1
  dsimp [atP,Balance.unit,Shelf.form,Params.θ,Params.k,C];field_simp;ring
theorem pole (h:t∈base b) : (atP t β).α=0 := by
  unfold Params.α
  rw [height_eq (sun h).range,atP,Shelf.height_form]
  simp [Balance.unit]
theorem beta (h:t∈base b) : (atP t β).β=β := by
  have hs:=sun (β:=β) h
  have he:=(atP t β).interpolate_e hs.pos hs.range.2.2.2
  rw [pole h,sub_zero] at he
  change (C t+(1+t.1)*(1+2*t.1)⁻¹^2)*(1-A t)-β=
    (C t+(1+t.1)*(1+2*t.1)⁻¹^2)*(1-A t)-(atP t β).β at he
  linarith only [he]
theorem level (h:t∈base b) (hh:0<β) : Equal.Level (atP t β) :=
  ⟨sun h,pole h,angle h,(beta h).trans_gt hh⟩
def yard (b:Bool) : Set Shelf.Site := {v|∃t∈base b,∃β,Good (atP t β) ∧ Balance.unit t β=v}
theorem canopy (h:t∈base b) : Good (atP t (tent t)) := by
  have hp:=sun (β:=0) h
  have ha:=hp.pos
  have hq:=hp.left
  have ht:0<tent t := by unfold tent Equal.ceiling;positivity
  apply (level h ht).good
  apply Equal.high (sun h)
  rw [beta h]
  exact lt_add_one _
theorem cap_reg (h:t∈base b) : ContinuousAt Balance.cap t := by
  have hq:=h.1
  have hk:=sub_pos.mpr h.2.1
  have hv:=h.2.2.1
  unfold Balance.cap
  dsimp [tent,Equal.ceiling,atP,Balance.unit,A,C,Shelf.form,Params.t]
  fun_prop (disch:=positivity)
theorem high (h:t∈base b) (hp:Good (atP t β)) {y:ℝ} (hy:β≤y) : Good (atP t y) := by
  have hx:=hp.away
  rw [beta h] at hx
  apply (level h (hx.trans_le hy)).good
  intro r hr he
  have hw:=(level h hx).sound hp r hr he
  unfold Rock.B at hw ⊢
  rw [beta h] at hw ⊢
  exact (sub_le_sub_left hy _).trans_lt hw

theorem upright (h:t∈base b) (hp:Good (atP t β)) {y:ℝ} (hy:β≤y) :
    JoinedIn (yard b) (Balance.unit t β) (Balance.unit t y) := by
  have hc:Continuous (Balance.unit t) := by unfold Balance.unit;fun_prop
  let S:=Balance.unit t '' Ici β
  have hs:IsPathConnected S:=((convex_Ici β).isPathConnected ⟨β,mem_Ici.mpr le_rfl⟩).image hc
  exact (hs.joinedIn _ (mem_image_of_mem _ (mem_Ici.mpr le_rfl))
    _ (mem_image_of_mem _ (mem_Ici.mpr hy))).mono (image_subset_iff.mpr fun w hw=>⟨_,h,w,high h hp hw,rfl⟩)
theorem access (h:t∈base b) (hp:Good (atP t β)) : JoinedIn (yard b) (Balance.unit t β) (Balance.cap t) := by
  rcases le_total β (tent t) with hh|hh
  · exact upright h hp hh
  exact (upright h (canopy h) hh).symm
theorem connected : IsPreconnected (yard b) := by
  rcases (yard b).eq_empty_or_nonempty with he|hv
  · rw [he];exact isPreconnected_empty
  obtain ⟨v,t,h,β,hβ,rfl⟩:=hv
  have hp:ContinuousOn Balance.cap (base b):=fun _ ht=>(cap_reg ht).continuousWithinAt
  have hu:Balance.cap '' base b ⊆ yard b:=image_subset_iff.mpr (fun _ ht=>⟨_,ht,_,canopy ht,rfl⟩)
  have hn:=(convex.isPathConnected ⟨_,h⟩).image' hp
  have hs:IsPathConnected (yard b) := by
    refine ⟨Balance.cap t,hu (mem_image_of_mem _ h),?_⟩
    rintro _ ⟨u,hu',a,ha,rfl⟩
    exact ((hn.joinedIn _ (mem_image_of_mem _ h) _ (mem_image_of_mem _ hu')).mono hu).trans
      (access hu' ha).symm
  exact hs.isConnected.isPreconnected
end Tie
end Twig
end Arch
end Chambers.Ascend.Dune
