import AscendDuneLoomJoint261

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

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable (u:Flight p)
local notation "N" => Bautin.Sky.slope u.b
theorem east_sign (hh:u.firstValue<N):res p N 0<0 ∧ 0<railB p N:=by
  let a:=N
  have hz:res p a 0<0:=by rw [first_sign u];exact mul_neg_of_pos_of_neg (first_weight u) (sub_neg.mpr hh)
  refine ⟨hz,?_⟩
  by_contra! hn
  let B:=1-p.A+(2*p.q-1)*off p
  let Q:=fun m=>4*res p m 0*(1-p.k*(m+a))-(m-a)*B^2
  have h₁:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  have hQ:Q a<0:=by
    simp only [Q,sub_self,zero_mul,sub_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hz) (by unfold a;linarith only [h₁])
  have hq:Continuous Q:=by unfold Q res;fun_prop
  obtain ⟨m,hm,hq⟩:=((show ∀ᶠm in 𝓝[<] a,m∈Ioo u.firstValue a from Ioo_mem_nhdsLT hh).and
    ((hq.continuousAt.eventually_mem (Iio_mem_nhds hQ)).filter_mono nhdsWithin_le_nhds)).exists
  have h₀:res p m 0<0:=by rw [first_sign u];exact mul_neg_of_pos_of_neg (first_weight u) (sub_neg.mpr hm.1)
  have hgt:0<(m-a)*Q m:=mul_pos_of_neg_of_neg (sub_neg.mpr hm.2) hq
  obtain ⟨l,hl,hu⟩:=((eventually_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))).and
    (u.tangent_low.eventually (gt_mem_nhds hm.1))).exists
  obtain ⟨r,hr,hv⟩:=((eventually_gt_atTop l).and (u.end_high.eventually (lt_mem_nhds hm.2))).exists
  obtain ⟨y,hy,he⟩:=u.rise_at hl hr hu hv
  have hy:=(show 0<l from hl).trans hy.1
  have hd:4*res p m 0*(res p m y-railB p a*y)=
      (2*res p m 0+(m-a)*B*y)^2+(m-a)*Q m*y^2:=by
    rw [res_expand p m y,u.rail_gap]
    unfold railB B Q a;ring
  have hv:=add_pos_of_nonneg_of_pos (sq_nonneg (2*res p m 0+(m-a)*B*y)) (mul_pos hgt (sq_pos_of_pos hy))
  rw [←hd] at hv
  have hp:=neg_of_mul_pos_right hv (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h₀.le)
  exact ((sub_neg.mp hp).trans_le (mul_nonpos_of_nonpos_of_nonneg hn hy.le)).not_ge he

theorem even_line (hh:u.firstValue=N) (hx:0<x):u.tangent x=N:=by
  have hv:Tendsto u.tangent (𝓝[>] 0) (𝓝 N):=by rw [←hh];exact u.tangent_low
  rcases lt_trichotomy (u.tangent x) N with hl|he|hr
  · obtain ⟨m,hm,hq⟩:=exists_between hl
    have h₀:0≤res p m 0:=by rw [first_sign u,hh];exact mul_nonneg (first_weight u).le (sub_nonneg.mpr hq.le)
    obtain ⟨l,hl,hu⟩:=((show ∀ᶠl in 𝓝[>] 0,l∈Ioo 0 x from Ioo_mem_nhdsGT hx).and
      (hv.eventually (lt_mem_nhds hq))).exists
    obtain ⟨r,hr,hv⟩:=((eventually_gt_atTop x).and (u.end_high.eventually (lt_mem_nhds hq))).exists
    obtain ⟨a,ha,hA⟩:=u.fall_at hl.1 hl.2 hu hm
    obtain ⟨b,hb,hB⟩:=u.rise_at hx hr hm hv
    exact (hA.not_gt (Flight.quadratic_middle (hl.1.trans ha.1) (ha.2.trans hb.1) (u.angle_left hq) h₀ hB)).elim
  · exact he
  obtain ⟨m,⟨hm,hq⟩,hC⟩:=u.angle_right hr
  have h₀:res p m 0≤0:=by rw [first_sign u,hh];exact mul_nonpos_of_nonneg_of_nonpos (first_weight u).le (sub_nonpos.mpr hm.le)
  obtain ⟨l,hl,hu⟩:=((show ∀ᶠl in 𝓝[>] 0,l∈Ioo 0 x from Ioo_mem_nhdsGT hx).and
    (hv.eventually (gt_mem_nhds hm))).exists
  obtain ⟨r,hr,hv⟩:=((eventually_gt_atTop x).and (u.end_high.eventually (gt_mem_nhds hm))).exists
  obtain ⟨a,ha,hA⟩:=u.rise_at hl.1 hl.2 hu hq
  obtain ⟨b,hb,hB⟩:=u.fall_at hx hr hq hv
  exact (hB.not_gt (Flight.quadratic_right (hl.1.trans ha.1) (ha.2.trans hb.1) hC h₀ hA)).elim
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
