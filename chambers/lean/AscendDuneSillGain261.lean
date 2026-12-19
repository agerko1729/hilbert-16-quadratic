import AscendDuneSillCue261
import AscendDuneRillFlow261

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

def Deep (p:Params) (i:Plane) (u:Base):=∀ y∈Icc (-1:ℝ) 0,0<poly p i (u,y)
theorem Deep.gate (h:Deep p i u) (w:Sun (body p u)):Gate (body p u) i:=
  fun y hy=>by rw [←form_poly w];exact (h y hy).le
theorem Deep.near (h:Deep p i u):∀ᶠv in 𝓝 u,Deep p i v:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  exact (poly_smooth p i).continuous.continuousAt.eventually_mem (Ioi_mem_nhds (h y hy))
theorem Favor.grows (k:Favor p i d) (h:Sun p) (g:Gate p i):
    ∀ᶠz:Base×ℝ in 𝓝 (d,0),0<z.2→ Deep p i (line p z.1 z.2):=by
  have he:∀ᶠz:Base×ℝ in 𝓝 (d,0),∀y∈Icc (-1:ℝ) 0,y∈Icc (-1:ℝ) 0 → 0<z.2→0<poly p i (line p z.1 z.2,y):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    let F:=fun z:(Base×ℝ)×ℝ=>poly p i (line p z.1.1 z.1.2,z.2)
    have hc:Continuous F:=(poly_smooth p i).continuous.comp (by unfold line;fun_prop)
    have hv:F ((d,0),y)=floor p i y:=by simp [F,poly_base h]
    rcases (g y hy).eq_or_lt with hf|hf
    swap;exact (hc.continuousAt.eventually_mem (Ioi_mem_nhds (hv.trans_gt hf))).mono fun _ hz _ _=>hz
    have hn:y≠0:=fun hh=>(floor_zero h).ne (hh ▸ hf)
    let Q:=fun z:(Base×ℝ)×ℝ=>responseG p i z.1.1 z.2+z.1.2*z.1.1.1*(z.1.1.2.1-z.1.1.1*rate p z.2)
    have hQ:0<Q ((d,0),y):=by simp only [Q,zero_mul,add_zero];exact k y hy hf.symm
    have hC:ContinuousAt Q ((d,0),y):=by unfold Q responseG weight P Rock.L rate;fun_prop (disch:=positivity)
    filter_upwards [hC.eventually_mem (Ioi_mem_nhds hQ),continuousAt_snd.eventually_ne hn] with z hz he hy ht
    rw [poly_evol _ _ _ he]
    exact add_pos_of_nonneg_of_pos (g _ (by assumption)) (mul_pos (mul_pos ht (sq_pos_of_ne_zero he)) hz)
  exact he.mono fun _ ht hp y hy=>ht y hy hy hp
theorem Favor.follows {v:ℝ→Base} (k:Favor p i d) (h:Sun p) (g:Gate p i) (he:v 0=read p)
    (hd:HasDerivAt v d 0):∀ᶠt in 𝓝[>] (0:ℝ),Deep p i (v t):=by
  have ht:Tendsto (fun t:ℝ=>(t⁻¹ • (v t-v 0),t)) (𝓝[>] 0) (𝓝 (d,0)):=by
    refine Tendsto.prodMk_nhds ?_ (show Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    simpa only [zero_add] using hd.tendsto_slope_zero_right
  filter_upwards [ht.eventually (k.grows h g),eventually_mem_nhdsWithin] with t hv hT
  have hh:=hv hT
  simp only [line,←he,smul_smul,mul_inv_cancel₀ ((show 0<t from hT).ne'),one_smul] at hh
  simpa using hh

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
