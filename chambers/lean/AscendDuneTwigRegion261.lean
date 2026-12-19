import AscendDuneTwigDown261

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

def ballot (a:Design p) (H:Signed (field (model p)) (vertex p)) (b:Bool) (u:Shelf.Site) (x:ℝ):=
  u.2.2.2*sign b+x^2*(radial a H (u,x)*sign b)
structure Region (a:Design p) (H:Signed (field (model p)) (vertex p)) (b:Bool) (L:ℝ) (d:Plane)
    (u:Shelf.Site):Prop where
  passed:Rig 2 b (param u)↔side b u.2.2.2∧∃x∈Ioo 0 L,ballot a H b u x<0
  diff:∀r∈Ico 0 L,DifferentiableAt ℝ (radial a H) (u,r)
  drop:∀r∈Ico 0 L,fderiv ℝ (radial a H) (u,r) (needle d)*sign b<0
theorem region (h:Field p b) (a:Design p) (H:Signed (field (model p)) (vertex p)):
    ∃L>0,∃d,∀ᶠu in 𝓝 (codeP p),Region a H b L d u:=by
  obtain ⟨d,hd⟩:=h.descend a H
  obtain ⟨r,hr,hu⟩:=FourCycles.Confinement.prod_radius (hd.and (costs a H b))
  obtain ⟨L,hL,hv⟩:=h.near a hr
  refine ⟨L,hL.1,d,?_⟩
  filter_upwards [hu,hv] with w hh hw
  have hR (x:ℝ) (hx:x∈Ico 0 L):=hh x (by rw [abs_of_nonneg hx.1];exact hx.2.trans hL.2)
  refine ⟨?_,fun x hx=>(hR x hx).1.2,fun x hx=>(hR x hx).1.1⟩
  rw [hw];constructor
  · rintro ⟨hy,x,hx,hz⟩;exact ⟨hy,x,hx,((hR x (Ioo_subset_Ico_self hx)).2 hx.1).mp hz⟩
  rintro ⟨hy,x,hx,hz⟩;exact ⟨hy,x,hx,((hR x (Ioo_subset_Ico_self hx)).2 hx.1).mpr hz⟩
def Range (a:Design p) (H:Signed (field (model p)) (vertex p)) (b:Bool) (L:ℝ) (d:Plane) (T:ℝ) (u:Shelf.Site):=
  ∀t∈Icc 0 T,Region a H b L d (shift d u t)
theorem Range.falls (h:Range a H b L d T u) (hx:x∈Ico 0 L):
    StrictAntiOn (fun t=>radial a H (shift d u t,x)*sign b) (Icc 0 T):=by
  have hv {t:ℝ} (ht:t∈Icc 0 T):HasDerivAt (fun t=>radial a H (shift d u t,x)*sign b)
      (fderiv ℝ (radial a H) (shift d u t,x) (needle d)*sign b) t:=
    (((h _ ht).diff x hx).hasFDerivAt.comp_hasDerivAt t (step_D d (u,x) t)).mul_const (sign b)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun _ ht=>(hv ht).continuousAt.continuousWithinAt)
  intro t ht
  have ht:=interior_subset ht
  rw [(hv ht).deriv];exact (h _ ht).drop x hx
theorem Range.advance (h:Range a H b L d T u) (ht:t∈Icc 0 T) (hw:Rig 2 b (param u)):
    Rig 2 b (param (shift d u t)):=by
  have h₀:(0:ℝ)∈Icc 0 T:=⟨le_rfl,ht.1.trans ht.2⟩
  have hh:=h _ h₀
  rw [shift_zero] at hh
  obtain ⟨hs,x,hx,hy⟩:=hh.passed.mp hw
  refine (h _ ht).passed.mpr ⟨hs,x,hx,lt_of_le_of_lt ?_ hy⟩
  have he:radial a H (shift d u t,x)*sign b≤radial a H (shift d u 0,x)*sign b:=
    (h.falls (Ioo_subset_Ico_self hx)).antitoneOn h₀ ht ht.1
  rw [shift_zero] at he
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (sq_nonneg x)) _
theorem Range.stays (h:Range a H b L d T u) (ht:0≤T) (hw:Stays 2 b f (param u)):
    Stays 2 b f (param (shift d u T)):=by
  have hu:Continuous (shift d u):=by unfold shift put key walk;fun_prop
  exact Dune.follow (g:=shift d u) (by simpa using hw) (fun _ _=>hu.continuousAt)
    (fun _ ht _=>h.advance (Ioc_subset_Icc_self ht) hw.1) T ⟨ht,le_rfl⟩
end Twig
end Arch
end Chambers.Ascend.Dune
