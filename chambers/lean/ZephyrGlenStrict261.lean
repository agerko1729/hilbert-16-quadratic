import ZephyrGlenSoil261
import ZephyrGlenGrowth261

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
theorem wetD (h:Sun p) (ht:0≤t) (hy:y≠0):
    HasDerivAt (fun v=>soilT p i (v,y))
    ((1+a p t)*(drift (run p t) (run p t).β-swing (run p t)*Stream.Rill.rate (run p t) y)*y^2) t:=by
  have hA:=zone_pos h (within h ht)
  have hv:=aD h t
  have he:=((((hv.const_sub 1).const_mul (1+p.q)).mul_const y).fun_sub (hv.const_mul p.q))
  have hb:=((((bD h t).sub_const (Stream.Rill.weight i y)).mul_const (y^2)).fun_sub
    (((he.const_mul (p.t^2)).const_add (p.C*y^2)).const_mul (1+y)))
  apply hb.congr_deriv
  rw [(places h ht).2]
  unfold drift swing Stream.Rill.rate
  rw [show (run p t).A=a p t from rfl,show (run p t).θ=p.θ from rfl,show (run p t).k=p.k from rfl,
      show (run p t).t=p.t from rfl,show (run p t).q=p.q from rfl]
  field_simp;ring
theorem stays_green (h:Air p) (ht:0<t) (hg:∀u∈Ico 0 t,Green (run p u) i) (hr:Rule (run p t) i B)
    (he:S p t≤0):Green (run p t) i:=by
  have hd:=limit_dry h.toSun ht hg
  intro y hy
  refine (hd _ hy).lt_of_ne' ?_
  intro hz
  obtain ⟨hn,ha,hs⟩:=active (sub h.toSun ht.le) (places h.toSun ht.le).1 h.angle
    ((score_eq h.toSun ht.le).trans_le he) hr hd hy hz
  have hP:=zone_pos h.toSun (within h.toSun ht.le)
  have hr:=wetD (i:=i) h.toSun ht.le hn
  have hL:∀ᶠu in 𝓝[<] t,soilT p i (t,y)≤soilT p i (u,y):=by
    filter_upwards [Ioo_mem_nhdsLT ht,((aD h.toSun t).continuousAt.eventually_mem (Ioi_mem_nhds ha)).filter_mono nhdsWithin_le_nhds] with u hu hA
    rw [←bed_eq h.toSun ht.le,←bed_eq h.toSun hu.1.le,hz]
    exact (hg u (Ioo_subset_Ico_self hu) y ⟨hy.1,le_of_lt hA⟩).le
  exact (mul_pos (mul_pos (add_pos zero_lt_one hP) hs) (sq_pos_of_ne_zero hn)).not_ge (left_deriv hr hL)
theorem falls (hp:Air p):∃t,0<t∧b p t<0:=by
  have hN:Tendsto (fun t:ℝ=> -p.k*t) atTop atBot:= (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hp.k_pos)).mpr tendsto_id
  have hv:Tendsto (fun t:ℝ=>Real.exp (-p.k*t)) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp hN
  have hu:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hh:Tendsto (b p) atTop (𝓝 (-2*p.θ)):=by
    unfold b
    simpa using ((hu.const_mul (p.β+2*p.θ+c₀ p)).sub_const (2*p.θ)).sub (hv.const_mul (c₀ p))
  exact ((eventually_gt_atTop 0).and (hh.eventually (Iio_mem_nhds (by linarith only [hp.angle])))).exists

end Glen

end Zephyr
end Chambers.Ascend.Dune
