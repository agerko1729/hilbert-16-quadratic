import AscendDuneGraphSpeed261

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
variable {c : Params} {z : Plane} {b : Bool}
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
open Duets (Limits Free Stem)
variable {R : ℝ}
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

theorem upward (u:Flight c) (hx:0<x) (hy:x<y) (ha:r u x≤s) (hb:s≤r u y) :
    ∃v∈Icc x y,r u v=s ∧ 0≤V c s v:=by
  by_contra! he
  let f:=fun v=>s-r u v
  have hd (v) (hv:v∈Icc x y):HasDerivAt f (-rD u v) v:=(rate u (hx.trans_le hv.1)).const_sub s
  have hz (v) (hv:v∈Icc x y) (hf:f v=0):0<deriv f v:=by
    have hg:=he v hv (sub_eq_zero.mp hf).symm
    rw [sub_eq_zero.mp hf,←velocity u (hx.trans_le hv.1)] at hg
    rw [(hd v hv).deriv]
    exact neg_pos.mpr (neg_of_mul_neg_right hg (u.run_pos (hx.trans_le hv.1)).le)
  have hh:=Excursion.upcross hy (fun v hv=>(hd v hv).differentiableAt) hz (sub_nonneg.mpr ha)
  exact hb.not_gt (sub_pos.mp hh)
theorem downward (u:Flight c) (hx:0<x) (hy:x<y) (ha:s≤r u x) (hb:r u y≤s) :
    ∃v∈Icc x y,r u v=s ∧ V c s v≤0:=by
  by_contra! he
  let f:=fun v=>r u v-s
  have hd (v) (hv:v∈Icc x y):HasDerivAt f (rD u v) v:=(rate u (hx.trans_le hv.1)).sub_const s
  have hz (v) (hv:v∈Icc x y) (hf:f v=0):0<deriv f v:=by
    have hg:=he v hv (sub_eq_zero.mp hf)
    rw [←sub_eq_zero.mp hf,←velocity u (hx.trans_le hv.1)] at hg
    rw [(hd v hv).deriv]
    exact pos_of_mul_pos_right hg (u.run_pos (hx.trans_le hv.1)).le
  have hh:=Excursion.upcross hy (fun v hv=>(hd v hv).differentiableAt) hz (sub_nonneg.mpr ha)
  exact hb.not_gt (sub_pos.mp hh)
theorem valley (u:Flight c) (h:Rest c) (hy:0<y) : off c≤r u y:=by
  by_contra! he
  obtain ⟨x,hx,hx'⟩:=((show ∀ᶠx in 𝓝[>] (0:ℝ),x∈Ioo 0 y from Ioo_mem_nhdsGT hy).and (low u h)).exists
  obtain ⟨z,hz,hz'⟩:=((eventually_gt_atTop y).and ((high u).eventually (eventually_gt_atTop (off c)))).exists
  obtain ⟨l,hl,he',hd⟩:=downward u hx.1 hx.2 hx'.le he.le
  obtain ⟨n,hn,_,hu⟩:=upward u hy hz he.le hz'.le
  have hv:l<y:=hl.2.lt_of_ne (fun hh=>he.ne (hh ▸ he'))
  have hm:=hx.1.trans_le hl.1
  have hs:=hv.trans_le hn.1
  have hw:=positive h
  simp only [V,sub_self,mul_zero,zero_div,sub_zero] at hd hu
  have hw':0<B c (off c)-c.C*l*n:=by
    linarith only [hw,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.down hm) (hm.trans hs)]
  linarith only [mul_nonneg hm.le hu,mul_nonpos_of_nonneg_of_nonpos (hm.trans hs).le hd,mul_pos (sub_pos.mpr hs) hw']
theorem bridge (u:Flight c) (hs:off c≤s) (hx:0<x) (hy:x<y) (ht:y<t)
    (hl:0≤V c s x) (hr:0≤V c s t) : 0<V c s y:=by
  have he:=hx.trans hy
  have hv:=he.trans ht
  have hq:=u.good.positive
  have hg:=u.good.force
  have hC:=neg_pos.mpr u.good.endneg
  have ha:0<dip c:=by unfold Bautin.Sky.dip;positivity
  have h₀:(t-x)*V c s y-(t-y)*V c s x-(y-x)*V c s t=
      (y-x)*(t-y)*(t-x)*(-c.C+(1+2*c.q)*dip c*(s-off c)/(x*y*t)):=by
    unfold V;field_simp;ring
  have h₁:=sub_pos.mpr hy
  have h₂:=sub_pos.mpr ht
  have h₃:=sub_pos.mpr (hy.trans ht)
  have h₄:=sub_nonneg.mpr hs
  apply pos_of_mul_pos_right (a:=t-x) _ h₃.le
  linarith only [h₀,mul_nonneg h₁.le hr,mul_nonneg h₂.le hl,
    show 0<(y-x)*(t-y)*(t-x)*(-c.C+(1+2*c.q)*dip c*(s-off c)/(x*y*t)) by positivity]

theorem monotone (u:Flight c) (h:Rest c) : MonotoneOn (r u) (Ioi 0):=by
  intro x hx y hy ht
  by_contra! he
  obtain ⟨s,hl,hr⟩:=exists_between he
  have hs:off c<s:=(valley u h hy).trans_lt hl
  have hh:=ht.lt_of_ne (fun hn=>he.ne (congrArg (r u) hn.symm))
  obtain ⟨a,ha,hb⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 x from Ioo_mem_nhdsGT hx).and
    ((first u).eventually (Iio_mem_nhds hs))).exists
  obtain ⟨b,hb',hg⟩:=((eventually_gt_atTop y).and ((high u).eventually (eventually_gt_atTop s))).exists
  obtain ⟨v,hv,_,hv'⟩:=upward u ha.1 ha.2 hb.le hr.le
  obtain ⟨t,ht,h0,ht'⟩:=downward u hx hh hr.le hl.le
  obtain ⟨w,hw,_,hw'⟩:=upward u hy hb' hl.le hg.le
  have h₁:x<t:=ht.1.lt_of_ne (fun e=>hr.ne' (e.symm ▸ h0))
  have h₂:t<y:=ht.2.lt_of_ne (fun e=>hl.ne (e ▸ h0))
  exact (bridge u hs.le (ha.1.trans_le hv.1) (hv.2.trans_lt h₁) (h₂.trans_le hw.1) hv' hw').not_ge ht'
theorem nonneg (u:Flight c) (h:Rest c) (hy:0<y) : 0≤rD u y:=by
  by_contra! he
  have hd:0<deriv (fun x=>r u y-r u x) y:=by
    rw [((rate u hy).const_sub (r u y)).deriv];exact neg_pos.mpr he
  have hs:=eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_self (r u y))
  obtain ⟨x,hx,ht⟩:=((show ∀ᶠ x in 𝓝[>] y,y<x from eventually_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact (monotone u h hy (hy.trans hx) hx.le).not_gt
    (sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hx)))))
end Stream.Graph

end Chambers.Ascend.Dune
