import AscendDuneKnobBase261
import AscendDuneStitchSecond261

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

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

local notation "htP"=>Ascend.height
structure Isles (u:Point):Prop where
  smooth:AnalyticAt ℝ (normGap a H) u
  matchP:∀ᶠv in 𝓝 u,0<v.1→ rawGap a v=v.1*normGap a H v
  clear:0<u.1→0≤htP p u.2→normGap a H u=0→grade (fit p u.2)<0
  down:u.1=0→normGap a H u=0→htP p u.2=0
  side:LargerSide (fit p u.2)
  good:Good (fit p u.2)
  live:(fit p u.2).field.eval (a.map u.2)=0
  upper:0<(a.map u.2).2
  outer:∃s>0,u.1<s ∧ Duets.Stem (fit p u.2) (a.map u.2) s ∧ 0<Δ (fit p u.2) (a.map u.2) s

theorem isles (j:Pointed f p i):∀ᶠu in 𝓝 (loc p 0),Isles a H u:=by
  have hk:Good (param (codeP p)):=by simpa using j.toBorder.good
  have hV:Tendsto (fun u:Point=>map p u.2) (𝓝 (loc p 0)) (𝓝 (codeP p)):=
    (map_reg p _).continuousAt.tendsto.comp continuousAt_snd.tendsto
  obtain ⟨s,hs,hS⟩:=a.quintic_high j.flat j.short₅
  have hB:=(continuousAt_snd (p:=loc p 0)).eventually hS
  have hM:∀ᶠu in 𝓝 (loc p 0),0<FlatSheet.M (a.gap H) (signs p u.2 u.1):=
    (signT a).eventually ((FlatSheet.M_smooth (a.smooth H) 1).continuousAt.eventually_mem (Ioi_mem_nhds (a.margin_positive H)))
  filter_upwards [(norm_reg a H).eventually_analyticAt,(matched a H).eventually_nhds,
    (project a).eventually (matched a H),height a H j.short₅,hM,hB,(project a).eventually hB,
    (continuousAt_fst (p:=loc p 0)).eventually_mem (Iio_mem_nhds hs),hV.eventually hk.near,
    (projT (p:=p)).eventually a.sheet_mark] with u hD hh hG h₀ hM hT hU hu hk hF
  rw [map,Shelf.recover] at hk
  have hw:=larger_fit (u:=u.2) j.side hk.pos
  refine ⟨hD,hh,?_,?_,hw,hk,hT.1,hT.2.1,⟨s,hs,hu,hT.2.2⟩⟩
  · intro hx he hz
    by_contra! hd
    let q:=Ascend.sheet p (proj u.2)
    have hr:LargerSide q:=larger_fit j.side hk.pos
    have hQ:Focused q:=hF.1
    have hK:0≤Ascend.score q:=by rw [←Shelf.grade_eq hQ];exact hd
    have he':normGap a H (root p u)≤0:=by
      rw [jump] at hz
      linarith only [hz,mul_nonneg he hM.le]
    have hL:rawGap a (root p u)≤0:=by rw [hG hx];exact mul_nonpos_of_nonneg_of_nonpos hx.le he'
    change Δ q (a.map (liftSheet p (proj u.2))) u.1≤0 at hL
    have hh:Duets.Stem q (a.map (liftSheet p (proj u.2))) s ∧ 0<Δ q (a.map (liftSheet p (proj u.2))) s:=hU.2.2
    rw [hF.2] at hh hL
    exact (clear (anchor hQ hr) hr.theta hK ⟨hx,hu.le⟩ hh.1 hh.2).not_ge hL
  intro hx hz
  exact (mul_eq_zero.mp ((h₀ hx).symm.trans hz)).resolve_right hM.ne'

namespace Isles
variable {a H} (h:Isles a H u)
include h
theorem hit {m:Plane} (he:Cross (fit p u.2) m u.1):normGap a H u=0:=by
  have hm:=h.good.toSun.upper_eq h.good.pure h.upper h.live he.pos he.zero
  subst m
  have hz:rawGap a u=0:=sub_eq_zero.mpr he.fix
  rw [h.matchP.self_of_nhds he.ray.pos] at hz
  exact (mul_eq_zero.mp hz).resolve_left he.ray.pos.ne'
theorem bend (he:Jointly 1 f (fit p u.2) m u.1):grade (fit p u.2)<0 ∧ 0<htP p u.2:=by
  have ht:0<htP p u.2:=(wide_alpha h.side).mp (alpha he.toRed h.side)
  exact ⟨h.clear he.edge.ray.pos ht.le (h.hit he.edge),ht⟩
theorem high (he:Red (fit p u.2) m u.1) (hf:Touch 1 false f (map p u.2)) (hz:deriv (Δ (fit p u.2) m) u.1=0):
    0< iteratedDeriv 2 (Δ (fit p u.2) m) u.1:=by
  by_contra! hn
  have hm:=h.good.toSun.upper_eq h.good.pure h.upper h.live he.edge.pos he.edge.zero
  subst m
  obtain ⟨s,_,hs,hT,hP⟩:=h.outer
  obtain ⟨y,hy,hN⟩:=((show ∀ᶠy in 𝓝[>] u.1,y∈Ioo u.1 s from Ioo_mem_nhdsGT hs).and
    (falls he h.side hz hn)).exists
  exact no_dip hf h.good ⟨h.live,h.upper,hy.2,hT.part (he.edge.ray.pos.trans hy.1),hN,hP⟩
end Isles

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
