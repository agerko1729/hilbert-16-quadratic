import AscendDuneSpurForm261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

variable {D:Point→ℝ}{d z:Point}
namespace Frame
variable (k:Frame D d z)
structure Step (u:Point):Prop where
  smooth:AnalyticAt ℝ D (k.pass u)
  hit:D (k.pass u)=0
  flat:slope D (k.pass u)=0
  light:0<col D bias (k.pass u)
  size:0<rank D d (k.pass u)
  falling:col (curve D) (k.vel u) (k.pass u)<0
  motion:∀{g:ℝ→Point}{t:ℝ},HasDerivAt g rad t→g t=u→HasDerivAt (k.x ∘ g) (k.rate u) t ∧
    HasDerivAt (k.pass ∘ g) (k.vel u) t

theorem step (h:AnalyticAt ℝ D z) (h₀:D z=0) (h₁:slope D z=0) (h₂:curve D z=0)
    (h₃:slope (curve D) z<0) (hb:0<col D bias z) (hk:0<rank D d z):∀ᶠu in 𝓝 z,k.Step u:=by
  have hi:=k.begins h₀ h₁
  have hp:Tendsto k.pass (𝓝 z) (𝓝 z):=by simpa [hi] using k.smooth.continuousAt.tendsto
  have ha:AnalyticAt ℝ (curve D) z:=Motion.col_reg (Motion.col_reg h _) _
  have hu:ContinuousAt k.pulse z:=(adj_reg h hb).continuousAt.comp_of_eq k.smooth.continuousAt hi
  have hm:ContinuousAt k.rate z:=((ha.neg.div (rank_reg h hb) hk.ne').continuousAt).comp_of_eq k.smooth.continuousAt hi
  have hw:ContinuousAt k.vel z:=continuousAt_const.add (hm.smul hu)
  have hd:ContinuousAt (fun u=>col (curve D) (k.vel u) (k.pass u)) z:=by
    have hS:ContinuousAt (fderiv ℝ (curve D)) z:=(ha.contDiffAt (n:=1)).continuousAt_fderiv one_ne_zero
    exact (hS.comp_of_eq k.smooth.continuousAt hi).clm_apply hw
  have he:col (curve D) (k.vel z) (k.pass z)<0:=by
    simpa only [vel,rate,hi,h₂,neg_zero,zero_div,zero_smul,add_zero,slope] using h₃
  filter_upwards [hp.eventually h.eventually_analyticAt,k.fixed.eventually_nhds,
      hp.eventually ((Motion.col_reg h _).continuousAt.eventually_mem (Ioi_mem_nhds hb)),
      hp.eventually ((rank_reg h hb).continuousAt.eventually_mem (Ioi_mem_nhds hk)),
      k.x_reg.eventually_analyticAt,k.y_reg.eventually_analyticAt,hd.eventually_mem (Iio_mem_nhds he)]
    with u hs hf hb hk hx hy he
  exact ⟨hs,hf.self_of_nhds.1,hf.self_of_nhds.2,hb,hk,he,
    fun ht hG=>k.derivative hs hx.differentiableAt hy.differentiableAt hf hb hk ht hG⟩
def ray (u:Point) (t:ℝ):Point:=(u.1+t,u.2)
@[simp] theorem ray₀ (u:Point):ray u 0=u:=by simp [ray]
theorem rayD (u:Point) (t:ℝ):HasDerivAt (ray u) rad t:=
  ((hasDerivAt_id' t).const_add u.1).prodMk (hasDerivAt_const _ _)
theorem flow {u:Point} (h:k.Step (ray u t)):
    HasDerivAt (k.turn ∘ ray u) (col (curve D) (k.vel (ray u t)) (k.pass (ray u t))) t:=by
  change HasDerivAt (curve D ∘ (k.pass ∘ ray u)) _ _
  exact (Motion.col_reg (Motion.col_reg h.smooth rad) rad).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (h.motion (rayD u _) rfl).2
theorem down {u:Point} (h:∀t∈Icc 0 T,k.Step (ray u t)):StrictAntiOn (k.turn ∘ ray u) (Icc 0 T):=
  strictAntiOn_of_deriv_neg (convex_Icc 0 T) (fun t ht=>(k.flow (h t ht)).continuousAt.continuousWithinAt)
    (fun t ht=>(k.flow (h t (interior_subset ht))).deriv.trans_lt (h t (interior_subset ht)).falling)

theorem rise {u:Point} (h:∀t∈Icc 0 T,k.Step (ray u t))
    (he:k.turn u≤0):StrictMonoOn (k.x ∘ ray u) (Icc 0 T):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) (fun _ ht=>((h _ ht).motion (rayD _ _) rfl).1.continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  have hT:=k.down h ⟨le_rfl,(ht.1.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) ht.1
  simp only [Function.comp_apply,ray₀] at hT
  have hu:=h t (Ioo_subset_Icc_self ht)
  rw [(hu.motion (rayD _ _) rfl).1.deriv]
  exact div_pos (neg_pos.mpr (hT.trans_le he)) hu.size
end Frame

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
