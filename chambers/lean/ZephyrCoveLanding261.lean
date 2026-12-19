import ZephyrCoveAdvance261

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

namespace Cove
open Arch.Knit (Key Row Vars key stem tilt put put_stem raise frame W M yard Up Window PeakLevel rail rising solve Graph raise_deriv)
open Arch.Reel (Design Pole)
open FourCycles.Confinement (Signed)
local notation "DN" => Arch.Knit.D
local notation "base" => Arch.Reel.Design.base
local notation "origin" => Arch.Knit.origin
variable {t L R:ℝ} {Y:Row→ℝ}
open Arch.Knit (stand cap_reg capPath cap_zero tilt_zero)
variable {a:Design p} (c:Choice a)
theorem lift_peak (h:Touch 1 true f (codeP p)):
    (∃ᶠw in 𝓝 (codeP p),Stays 1 true f (param w) ∧ Cap c.Y w c.L) ∨
      ∃ᶠw in 𝓝 (codeP p,(0:ℝ)),TrackPeak f c.Y c.L w:=by
  by_contra! hn
  have hr:∀ᶠw in 𝓝 (codeP p),∀r∈Icc 0 c.L,¬TrackPeak f c.Y c.L (w,r):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    rcases hx.1.eq_or_lt with rfl|hP
    · exact hn.2
    have hQ:=c.hold.self_of_nhds
    have hp:raise c.Y (key (codeP p),x)≠ -(codeP p).2.2.2:=by
      intro he
      have hC:Cross (param (codeP p)) (a.mark (codeP p)) x:=(hQ.hit ⟨hP,hx.2⟩).mpr he
      exact c.none x ⟨hP,hx.2⟩ (by simpa [a.point] using hC)
    let g:=fun u:Shelf.Site×ℝ=>(key u.1,u.2)
    have hg:ContinuousAt g (codeP p,x):=by unfold g key;fun_prop
    have hY:ContinuousAt (fun u=>c.Y (g u)) (codeP p,x):=
      ((hQ.2 _ hx).1.2.2.continuousAt.comp (x:=(codeP p,x)) (f:=g) hg)
    have hv:ContinuousAt (fun u:Shelf.Site×ℝ=>u.2^2*c.Y (g u)-(-u.1.2.2.2)) (codeP p,x):=by fun_prop
    exact (hv.eventually_ne (sub_ne_zero.mpr hp)).mono (fun _ hh he=>hh (sub_eq_zero.mpr he.2.2))
  obtain ⟨v,hv,hH,hC,hN⟩:=(h.and_eventually (c.hold.and (hn.1.and hr))).exists
  rcases hH.options hv.1 with hs|⟨r,hr,he⟩
  · exact hC hv hs
  exact hN r (Ioc_subset_Icc_self hr.1) ⟨hv,hr,he⟩

theorem incidence {b:Type} [TopologicalSpace b] {w:b} {k:b→Shelf.Site}
    (hk:ContinuousAt k w) (hs:∃ᶠx in 𝓝 w,Stays 1 true f (param (k x))):Touch 1 true f (k w):=by
  intro hn;exact hs (hk.eventually hn)

theorem cap_hit (h:∃ᶠw in 𝓝 (codeP p),Stays 1 true f (param w) ∧ Cap c.Y w c.L):
    ∃t>0,∀x∈Ioc 0 t,Touch 1 true f (codeP (stand p (-x))):=by
  have he:=c.hold
  rw [←cap_zero (codeP p)] at he
  obtain ⟨t,ht,hT⟩:=Motion.duration ((cap_reg.continuousAt (x:=(codeP p,0))).eventually he)
  refine ⟨t,ht,fun x hx=>?_⟩
  have hf:ContinuousAt (fun w:Shelf.Site=>capPath w x) (codeP p):=by unfold capPath Arch.Knit.tilt put key;fun_prop
  have hg:codeP (stand p (-x))=capPath (codeP p) x:=by simp [stand,capPath,a.weak.rest.level]
  rw [hg]
  apply incidence hf
  exact (h.and_eventually hT).mono (fun _ hw=>cap_advance hw.1.1 hw.1.2 hx.1 (fun _ hy=>hw.2 _ ⟨hy.1,hy.2.trans hx.2⟩))

theorem peak_hit (h:∃ᶠw in 𝓝 (codeP p,(0:ℝ)),TrackPeak f c.Y c.L w):
    ∃t>0,∀x∈Ioc 0 t,Touch 1 true f (codeP (stand p x)):=by
  let v: Shelf.Site×ℝ:=(codeP p,0)
  have h₀:route c.Y v 0=codeP p:=by simp [v,route,raise,put_stem a.weak.rest]
  have hR:DifferentiableAt ℝ c.Y (tilt (key v.1) 0,v.2):=by
    rw [tilt_zero];exact (c.hold.self_of_nhds.2 0 ⟨le_rfl,c.pos.le⟩).1.2.2
  have he:=c.hold
  rw [←h₀] at he
  obtain ⟨t,ht,hT⟩:=Motion.duration ((route_reg hR).eventually he)
  refine ⟨t,ht,fun x hx=>?_⟩
  have hh:Holds a c.Y c.L (route c.Y v x):=hT.self_of_nhds x (Ioc_subset_Icc_self hx)
  have hC:=route_reg (w:=v) (t:=x) (hh.2 0 ⟨le_rfl,c.pos.le⟩).1.2.2
  have hf:ContinuousAt (fun w:Shelf.Site×ℝ=>route c.Y w x) v:=
    hC.comp (x:=v) (f:=fun w=>(w,x)) (continuousAt_id.prodMk continuousAt_const)
  have hg:codeP (stand p x)=route c.Y v x:=by simp [stand,route,v,raise]
  rw [hg];apply incidence hf
  exact (h.and_eventually hT).mono (fun _ hw=>peak_advance hw.1 hx.1 (fun _ hy=>hw.2 _ ⟨hy.1,hy.2.trans hx.2⟩))

end Cove

end Zephyr
end Chambers.Ascend.Dune
