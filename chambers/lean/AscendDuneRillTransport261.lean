import AscendDuneRillForbid261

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

variable {d:Shelf.Site}
def shift (d:Shelf.Site) (u:Row) (t:ℝ):Row:=u+t • (d,0)
theorem shift_reg (d:Shelf.Site):Continuous (fun z:Row×ℝ=>shift d z.1 z.2):=by unfold shift;fun_prop
@[simp] theorem shift_zero (d:Shelf.Site) (u:Row):shift d u 0=u:=by simp [shift]
@[simp] theorem shift_r (d:Shelf.Site) (u:Row) (t:ℝ):(shift d u t).2=u.2:=by simp [shift]
theorem shift_lim (d:Shelf.Site) (u:Row):Tendsto (fun z:Row×ℝ=>shift d z.1 z.2) (𝓝 (u,0)) (𝓝 u):=by
  simpa only [shift_zero] using (shift_reg d).tendsto (u,0)
theorem decrease_near {D:Row→ℝ} {u:Row} (h:ContDiffAt ℝ 2 D u) (hd:fderiv ℝ D u (d,0)<0):
    ∀ᶠz:Row×ℝ in 𝓝 (u,0),0<z.2→ D (shift d z.1 z.2)<D z.1:=by
  have hs:∀ᶠv in 𝓝 u,DifferentiableAt ℝ D v∧fderiv ℝ D v (d,0)<0:=by
    have hc:ContinuousAt (fun v=>fderiv ℝ D v (d,0)) u:=(h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (h.eventually (by norm_num)).mono (fun v hv=>hv.differentiableAt (by norm_num)) |>.and (hc.eventually_mem (Iio_mem_nhds hd))
  obtain ⟨r,hr,hR⟩:=prod_radius ((shift_lim d u).eventually hs)
  filter_upwards [continuousAt_fst.eventually hR,continuousAt_snd.eventually_mem (Iio_mem_nhds hr)] with z hz he ht
  have hV (s) (hs:s∈Icc 0 z.2):=hz s (by rw [abs_of_nonneg hs.1];exact hs.2.trans_lt he)
  have hF (s) (hs:s∈Icc 0 z.2):HasDerivAt (fun t=>D (shift d z.1 t)) (fderiv ℝ D (shift d z.1 s) (d,0)) s:=by
    have he:HasDerivAt (shift d z.1) (d,0) s:=by unfold shift;simpa only [one_smul] using ((hasDerivAt_id' s).smul_const ((d,0):Row)).const_add z.1
    exact (hV s hs).1.hasFDerivAt.comp_hasDerivAt s he
  have ha:StrictAntiOn (fun t=>D (shift d z.1 t)) (Icc 0 z.2):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs=>(hF _ hs).continuousAt.continuousWithinAt)
    intro s hs;have hs:=interior_subset hs
    rw [(hF _ hs).deriv];exact (hV _ hs).2
  simpa only [shift_zero] using ha (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht

def Pass (f:Coeff) (p:Params) (x:ℝ) (d:Shelf.Site):=
  ∀ᶠz:Row×ℝ in 𝓝 (pt p x,0),z.1∈flock f→0<z.2→Rig 2 false (param (shift d z.1 z.2).1)
theorem Pass.transport (h:Pass f p x d) (hb:bud f p x):∀ᶠt in 𝓝[>] (0:ℝ),Touch 2 false f (codeP p+t • d):=by
  obtain ⟨r,hr,hR⟩:=prod_radius h
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  let g:=fun u:Row=>(shift d u t).1
  have hc:Continuous g:=by unfold g shift;fun_prop
  change Touch 2 false f (g (pt p x))
  intro hn
  obtain ⟨u,hu,hv,hn⟩:=(hb.flock.and_eventually (hR.and (hc.continuousAt.eventually hn))).exists
  apply hn
  let k:=fun s=>(shift d u s).1
  have h₁:Continuous k:=by unfold k shift;fun_prop
  have h₀:Stays 2 false f (param (k 0)):=by simp only [k,shift_zero];exact hu.choose_spec.1
  exact follow h₀ (fun _ _=>h₁.continuousAt)
    (fun s hs _=>hv s (by rw [abs_of_pos hs.1];exact hs.2.trans_lt ht.2) hu hs.1) t ⟨ht.1.le,le_rfl⟩

end Stream.Rill
end Chambers.Ascend.Dune
