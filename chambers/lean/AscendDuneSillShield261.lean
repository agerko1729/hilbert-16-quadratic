import AscendDuneBraidFence261
import AscendDuneRillFind261
import AscendDuneRillGuard261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

def Gate (p:Params) (i:Plane):=∀ y∈Icc (-1:ℝ) 0,0≤floor p i y
theorem Gate.exit (g:Gate p i) (h:Sun p) (hi:0< i.1):Exit p:=by
  intro y hy ha
  have hh:=g y ⟨hy,ha.le⟩
  rw [floor_value h ha.ne] at hh
  exact (mul_pos (sub_pos.mpr (ha.trans h.pos)) (mass hi y)).trans_le
    (sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (sq_pos_of_neg ha)))
theorem gate (h:Good p) (N:ℝ):∀ᶠk in 𝓝 (0:ℝ),Gate p (k,N):=by
  have hh (y:ℝ) (hy:y∈Icc (-1:ℝ) 0):0<floor p (0,N) y:=by
    rcases hy.2.eq_or_lt with rfl|ht
    · exact floor_zero h.toSun
    rw [floor_value h.toSun ht.ne]
    simp only [weight,zero_mul,mul_zero,sub_zero]
    exact mul_pos (Braid.corridor h y hy.1 ht) (sq_pos_of_neg ht)
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hc:Continuous (fun z:Plane=>Rill.floor p (z.1,N) z.2):=by unfold Rill.floor weight Pi L;fun_prop
  exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds (hh _ hy))).mono (fun z h=>h.le)

structure Data (p:Params) (i:Plane) (B:ℝ):Prop where
  pos:0< i.1
  norm:i.1<1
  bound:i.1<p.θ/6
  span:0≤ i.2
  step:∀y,Danger p y→p.k*(1+p.A)-y<2*i.2*y^2*(1+y)
  wash:∀y,Danger p y→1/|y|<B∧(P p y+1)*(p.A-y)/(-y)<B
theorem cost (h:Sun p) (a:Area p):stop p<2:=
  (div_lt_iff₀ h.k_pos).mpr (by unfold Params.k;linarith only [a.high])
theorem covers (h:Sun p) (a:Area p) (hu:x∈Icc 2 p.A):x∈zone p:=
  ⟨(min_le_right ..).trans ((cost h a).le.trans hu.1),hu.2.trans (le_max_left ..)⟩

theorem choose (h:Good p) (a:Area p):∃i B,Gate p i∧0<B∧total p<B∧
    ∀u:Base,u.1∈Icc 2 p.A → Data (body p u) i B:=by
  let F:=fun z:Plane=>max (1/|z.2|) ((P (plate p z.1) z.2+1)*(z.1-z.2)/(-z.2))
  have hF:ContinuousOn F (risk p):=by
    intro z hz
    have hu:Sun (plate p z.1):=sun h.toSun (zone_pos h.toSun hz.1)
    have hn:=(hz.2.range hu a.theta).2.1
    apply ContinuousAt.continuousWithinAt
    have hn':-z.2≠0:=neg_ne_zero.mpr hn
    unfold F P Rock.L plate body frame Shelf.form Params.t;dsimp
    fun_prop (disch:=positivity)
  obtain ⟨M,hM⟩:=((risk_compact p).image_of_continuousOn hF).bddAbove
  obtain ⟨K,N,δ,hK,hd,hN,hr⟩:=parameters h.toSun a.theta
  let d:=min δ (min 1 (p.θ/6))
  have hpos:0<d:=by unfold d;have:=a.theta;positivity
  obtain ⟨k,⟨hk,h₀⟩,hg⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 d from Ioo_mem_nhdsGT hpos).and
    ((gate h N).filter_mono nhdsWithin_le_nhds)).exists
  have hv:k<δ∧k<1∧k<p.θ/6:=by simpa only [d,lt_min_iff] using h₀
  let B:=max (max K M) 0+1
  refine ⟨(k,N),B,hg,by unfold B;positivity,hK.trans ((le_max_left K M).trans_lt ((le_max_left ..).trans_lt (lt_add_one _))),?_⟩
  intro u hu
  have he:=covers h.toSun a hu
  have hw:=hr k ⟨hk,hv.1⟩ u he
  refine ⟨hk,hv.2.1,hv.2.2,hN.le,hw.step,fun y hy=>?_⟩
  have hZ:(u.1,y)∈risk p:=⟨he,hy⟩
  have ht:M<B:=((le_max_right K M).trans (le_max_left ..)).trans_lt (lt_add_one _)
  exact max_lt_iff.mp ((hM (mem_image_of_mem F hZ)).trans_lt ht)

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
