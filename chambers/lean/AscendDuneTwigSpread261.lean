import AscendDuneTwigLink261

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

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

open Design (pressure)
open Knit.Design (setR)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable {d:Plane} {u w:Shelf.Site}

theorem Region.grow {w₀:Shelf.Site} (hd:∀ᶠu in 𝓝 w₀,Region a H b L d u)
    (hL:0<L) (hh:w₀.2.2.2=0) (hZ:radial a H (w₀,0)=0) {S:Set Shelf.Site} (hS:S∈𝓝 w₀):
    ∃v∈S,v.2.2.2=0∧Nurture 2 b v:=by
  have hr:Tendsto (fun z:Shelf.Site×ℝ=>shift d z.1 z.2) (𝓝 (w₀,0)) (𝓝 (w₀)):=by
    simpa only [shift_zero] using (shift_reg d).tendsto (w₀,0)
  obtain ⟨r,hr,hR⟩:=FourCycles.Confinement.prod_radius (hr.eventually (hd.eventually_nhds.and hS))
  let g:=fun v:Shelf.Site=>shift d v (r/2)
  let v:=g (w₀)
  have hU:∀ᶠw in 𝓝 (w₀),Range a H b L d (r/2) w:=by
    filter_upwards [hR] with w hw t ht
    exact (hw t (by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt (half_lt_self hr))).1.self_of_nhds
  obtain ⟨he,hv⟩:=hR.self_of_nhds (r/2) (by rw [abs_of_pos (half_pos hr)];exact half_lt_self hr)
  have hz:v.2.2.2=0:=hh
  refine ⟨v,hv,hz,?_⟩
  have hk:radial a H (v,0)*sign b<0:=by
    have hD:=hU.self_of_nhds.falls (x:=0) ⟨le_rfl,hL⟩
    have hw:=hD (show (0:ℝ)∈Icc 0 (r/2) from ⟨le_rfl,(half_pos hr).le⟩) ⟨(half_pos hr).le,le_rfl⟩ (half_pos hr)
    simpa only [shift_zero,hZ,zero_mul] using hw
  have hY:ContinuousAt (fun t=>radial a H (v,t)*sign b) 0:=
    (((he.self_of_nhds.diff _ ⟨le_rfl,hL⟩).continuousAt.comp (f:=fun t=>(v,t))
      (continuousAt_const.prodMk continuousAt_id)).mul continuousAt_const)
  obtain ⟨t,ht,hu⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 L from Ioo_mem_nhdsGT hL).and
    ((hY.eventually_mem (Iio_mem_nhds hk)).filter_mono nhdsWithin_le_nhds)).exists
  have hl:ballot a H b v t<0:=by rw [ballot,hz,zero_mul,zero_add];exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) hu
  have hc:ContinuousAt (fun w=>ballot a H b w t) v:=by
    have hv:ContinuousAt (fun w=>radial a H (w,t)) v:=
      (he.self_of_nhds.diff _ (Ioo_subset_Ico_self ht)).continuousAt.comp (f:=fun w=>(w,t))
        (continuousAt_id.prodMk continuousAt_const)
    unfold ballot;fun_prop
  filter_upwards [he,hc.eventually_mem (Iio_mem_nhds hl)] with w hw hh hK
  exact hw.passed.mpr ⟨hK,t,ht,hh⟩

theorem Field.bush (h:Field p b) (hf:Touch 2 b f (codeP p)):
    ∀ᶠv in 𝓝 (codeP p),v.2.2.2=0→Shelf.grade (param v)=0→Touch 2 b f v:=by
  obtain ⟨a⟩:=exists_design h.toPole
  obtain ⟨H⟩:=h.zeroTrace.sectionFlow
  obtain ⟨L,hL,d,hd⟩:=region h a H
  have hk:Tendsto key (𝓝 (codeP p)) (𝓝 (stem p)):=(show Continuous key by unfold key;fun_prop).tendsto _
  filter_upwards [hd.eventually_nhds,hk.eventually (a.identity H),(h.together hf).eventually_nhds]
    with v hv he hh hz hG
  have hZ:radial a H (v,0)=0:=by
    unfold radial slopeTest
    rw [show setR v 0=origin (key v) from (by unfold setR;rw [hz];rfl),he]
    change Shelf.grade (param v)*_=0
    rw [hG,zero_mul]
  have hr:∃ᶠw in 𝓝 v,Rig 2 b (param w):=by
    intro hn
    obtain ⟨z,hz,ht,hu⟩:=Region.grow hv hL hz hZ hn.eventually_nhds
    obtain ⟨w,hw,hh,hn⟩:=((height_freq (b:=b) ht).and_eventually (hu.and hz)).exists
    exact hn (hh hw)
  exact (hr.and_eventually hh).mono fun _ hw=>hw.2 hw.1
end Twig
end Arch
end Chambers.Ascend.Dune
