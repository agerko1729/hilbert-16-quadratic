import ZephyrGlenPath261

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

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
variable (h:Sun p)
include h
theorem scoreD (ht:0≤t):
    HasDerivAt (S p) ((5-D p t)*b p t/(1+a p t)+(5/(1+a p t)-(2-p.q))*S p t) t:=by
  have ha:=aD h t
  have hv:=bD h t
  have hw:0<1+a p t:=add_pos zero_lt_one (zone_pos h (within h ht))
  apply (((((ha.const_mul p.q).sub_const p.k).fun_mul hv).fun_add
    (((((ha.const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ)))).congr_deriv
  unfold D S;field_simp;unfold Params.k;ring
def gain (p:Params) (t:ℝ):=Real.exp (2*t)*S p t
theorem gain_le (ht:0≤t) (hD:5≤D p t) (hs:S p t≤0) (hb:0<b p t):deriv (gain p) t≤0:=by
  have ha:=add_pos zero_lt_one (zone_pos h (within h ht))
  have hv:=(((hasDerivAt_id' t).const_mul 2).exp.fun_mul (scoreD h ht)).deriv
  unfold gain
  rw [hv]
  have hx:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hD) hb.le) ha.le
  have ht:0<5/(1+a p t)+p.q:=add_pos (div_pos (by norm_num) ha) h.left
  have hZ:=mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2*t)).le (add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos ht.le hs))
  linarith only [hZ]

theorem threshold (ht:0≤t) (hs:S p t≤0) (hb:0<b p t) (ha:0<p.θ) (hD:5≤D p t):
    ∀u,u≤t→5≤D p u:=by
  have hr:=zone_pos h (within h ht)
  have hk:=h.k_pos
  have hq:=h.left
  have hv:0<p.k*(1+a p t)^2*p.θ:=by positivity
  unfold S at hs
  have hj:p.q*a p t-p.k<0:=neg_of_mul_neg_left (by linarith only [hs,hv]) hb.le
  have hh:p.q*(1+a p t)<1:=by unfold Params.k at hj;linarith only [hj]
  unfold D at hD
  have hA:2<a p t:=by linarith only [hh,hD]
  have hstop:stop p<a p t:=(div_lt_iff₀ hk).mpr (by unfold Params.k;linarith only [hh,hA])
  have he:0<p.A-stop p:=pos_of_mul_pos_left (show 0<(p.A-stop p)*Real.exp (-p.k*t) by unfold a at hstop;linarith only [hstop]) (Real.exp_pos _).le
  intro u hu
  have hu':a p t≤a p u:=add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hk.le))) he.le) _
  exact hD.trans (mul_le_mul_of_nonneg_left (add_le_add_right hu' _) (by positivity))
theorem limit_size (ht:0<t) (he:S p t=0) (hs:∀u∈Ico 0 t,S p u<0) (hb:∀u∈Icc 0 t,0<b p u)
    (ha:0<p.θ):D p t<5:=by
  by_contra! hn
  have hk:=threshold h ht.le he.le (hb t ⟨ht.le,le_rfl⟩) ha hn
  have hR:Differentiable ℝ (gain p):=by unfold gain S a b;fun_prop
  have hN:AntitoneOn (gain p) (Icc 0 t):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hR.continuous.continuousOn hR.differentiableOn
    intro v hv
    rw [interior_Icc] at hv
    exact gain_le h hv.1.le (hk _ hv.2.le) (hs v (Ioo_subset_Ico_self hv)).le (hb v (Ioo_subset_Icc_self hv))
  have he':=hN ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht.le
  simp only [gain,he,mul_zero,Real.exp_zero,one_mul] at he'
  exact (hs _ ⟨le_rfl,ht⟩).not_ge he'

end Glen

end Zephyr
end Chambers.Ascend.Dune
