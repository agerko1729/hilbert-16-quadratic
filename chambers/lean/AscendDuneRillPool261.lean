import AscendDuneRillRisk261
import AscendDuneRillFlock261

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

variable {u:Base} {i:Plane} {B:ℝ}
def pool (f:Coeff) (c:Params) (i:Plane) (B:ℝ):Set Base:=
  {u|u.1∈zone c∧u.2.1≤B∧Guard (body c u) i∧∃m x,Pin f (body c u) m x}
theorem Pin.mark (h:Pin f p m x):m∈p.field.marks:=⟨_,strong_orbit h.edge.periodic h.edge.zero (horiz p) h.hot.ne' h.edge.surrounds⟩
theorem Pin.alpha (h:Pin f p m x):p.α<0:=by
  rcases Params.sign_of_upper_mark h.toSun.range h.edge.pos h.mark with hx|hx|hx
  · exact (h.hot.not_gt hx.1).elim
  · exact (h.hot.ne' hx.1).elim
  exact hx.2
theorem Pin.lit (h:Pin f p m x):0<H p:=by unfold H;rw [start h.toSun];exact mul_pos (neg_pos.mpr h.alpha) (add_pos zero_lt_one h.pos)
theorem Pin.slim (h:Pin f p m x):Slim p:=by
  refine ⟨⟨h.toSun,h.angle,h.trace,h.margin.le⟩,fun hs=>?_⟩
  have hi:p.p≤p.pStar∨p.k≤2/3:=by
    rcases le_total p.k (2/3) with hk|hk
    · exact .inr hk
    left
    have hb:p.p≤1/2:=(div_le_iff₀ (add_pos zero_lt_one h.pos)).mpr (by linarith only [hs])
    unfold Params.pStar;linarith only [hk,hb]
  obtain ⟨ha,hg⟩:=marked h.toSun h.trace h.good.away h.angle ((Saddle.regular_nest h.toSun.range h.edge.pos).matched h.mark) hi
  exact ⟨ha,hg.le⟩
def block (p:Params) (B:ℝ):Set Base:=zone p ×ˢ (Icc 0 B ×ˢ Icc 0 (B^2/(4*p.θ)))
theorem block_compact (p:Params) (B:ℝ):IsCompact (block p B):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
theorem block_contains:closure (pool f c i B)⊆block c B:=by
  apply closure_minimal _ (block_compact c B).isClosed
  rintro u ⟨hu,hb,_,m,x,h⟩
  let p:=body c u
  have ht:0<c.θ:=h.angle
  have ha:0<p.θ*(1+p.A):=mul_pos h.angle (add_pos zero_lt_one h.pos)
  have he:0<width p:=sub_pos.mpr h.margin
  have hv:width p<u.2.1:=by rw [←b_val h.toSun];exact sub_lt_self _ ha
  have hw:=cap h.toSun h.angle h.good.away h.alpha h.mark h.edge.pos
  have hz:4*c.θ*u.2.2≤B^2:=by
    rw [←h_val h.toSun]
    exact hw.trans (pow_le_pow_left₀ he.le (hv.le.trans hb) _)
  exact ⟨hu,⟨(he.trans hv).le,hb⟩,(h_val h.toSun) ▸ h.lit.le,
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hz])⟩
theorem pool_compact (f:Coeff) (c:Params) (i:Plane) (B:ℝ):IsCompact (closure (pool f c i B)):=
  (block_compact _ _).of_isClosed_subset isClosed_closure block_contains

theorem tight_slim (w:Sun c) (ht:0<c.θ) (hu:u∈closure (pool f c i B)):Slim (body c u)∧Guard (body c u) i:=by
  let p:=body c u
  have hd:=block_contains hu
  have hA:0<u.1:=zone_pos w hd.1
  have hS:=sun w hA
  obtain ⟨v,hv,hlim⟩:=mem_closure_iff_seq_limit.mp hu
  choose m x k using fun n=>(hv n).2.2.2
  have hH:0≤H p:=(h_val hS).trans_ge hd.2.2.1
  have he:p.α≤0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH) (add_pos zero_lt_one hA).le
  have hg:c.θ*(1+u.1)≤u.2.1:=by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.add hlim.fst_nhds)) hlim.snd_nhds.fst_nhds
    exact Eventually.of_forall fun n=>(k n).margin.le.trans_eq (b_val (k n).toSun)
  refine ⟨⟨⟨hS,ht,he,hg.trans_eq (b_val hS).symm⟩,?_⟩,?_⟩
  · intro hs
    let Z:=fun v:Base=>(c.k-c.q*v.1)*v.2.1-c.k*(1+v.1)^2*c.θ
    have hc:Continuous Z:=by unfold Z;fun_prop
    have hz (a:Base) (h:Sun (body c a)):Z a=gauge (body c a):=by
      change (c.k-c.q*a.1)*a.2.1-c.k*(1+a.1)^2*c.θ=(c.k-c.q*a.1)*total (body c a)-c.k*(1+a.1)^2*c.θ
      rw [b_val h]
    have hp:0≤Z u:=by
      apply ge_of_tendsto (hc.continuousAt.tendsto.comp hlim)
      filter_upwards [hlim.fst_nhds.eventually (Iio_mem_nhds hs)] with n hn
      exact (hz _ (k n).toSun).trans_ge ((k n).slim.focal hn).2
    have hk:=w.k_pos
    have he:0<(c.k-c.q*u.1)*u.2.1:=(show 0<c.k*(1+u.1)^2*c.θ by positivity).trans_le (sub_nonneg.mp hp)
    exact ⟨pos_of_mul_pos_left he hd.2.1.1,(hz _ hS) ▸ hp⟩
  intro y hy
  rcases hy.2.eq_or_lt with rfl|he
  · rw [floor_end];exact mul_nonneg hH (sq_nonneg _)
  rw [←form_poly hS]
  apply ge_of_tendsto ((poly_smooth c i).continuous.continuousAt.tendsto.comp (hlim.prodMk_nhds tendsto_const_nhds))
  filter_upwards [hlim.fst_nhds.eventually (Ioi_mem_nhds he)] with n hn
  change 0≤poly c i (v n,y)
  rw [form_poly (k n).toSun]
  exact (hv n).2.2.1 y ⟨hy.1,hn.le⟩

end Stream.Rill
end Chambers.Ascend.Dune
