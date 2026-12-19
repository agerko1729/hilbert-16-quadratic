import CrestCross261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}

theorem passageAux {X:Type*} [TopologicalSpace X] (a:X) (j:X→ℝ→Plane)
    (hc:Continuous (fun w:X×ℝ=>j w.1 w.2)) (hx:(j a 0).1∈Ioo 0 J) (hz:(j a 0).2=0)
    (hd:deriv (fun t=>(j a t).2) 0≠0):
    ∀ᶠ w:X in 𝓝 a,∃ t u:ℝ,u∈Ioo 0 J ∧ j w t=launch 0 u:=by
  have ht:∀ᶠ w:X×ℝ in 𝓝 (a,0),(j w.1 w.2).1∈Ioo 0 J:=
    hc.fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx)
  let y:=fun t=>(j a t).2
  have hy:y 0=0:=hz
  obtain ⟨V,hV,U,hU,hVU⟩:=mem_nhds_prod_iff.mp ht
  obtain ⟨c,b,hab,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp hU
  have hi:∃ t∈Ioo c b,y t<0:=by
    by_contra! hn
    have he:IsLocalMin y 0:=by filter_upwards [Ioo_mem_nhds hab.1 hab.2] with z h;rw [hy];exact hn _ h
    exact hd he.deriv_eq_zero
  have hj:∃ t∈Ioo c b,0<y t:=by
    by_contra! hn
    have he:IsLocalMax y 0:=by filter_upwards [Ioo_mem_nhds hab.1 hab.2] with z h;rw [hy];exact hn _ h
    exact hd he.deriv_eq_zero
  obtain ⟨k,hk,hk'⟩:=hi
  obtain ⟨l,hl,hl'⟩:=hj
  have h₀ (t:ℝ):ContinuousAt (fun w:X=>(j w t).2) a:=
    (hc.comp (continuous_id.prodMk continuous_const)).snd.continuousAt
  filter_upwards [hV,(h₀ k).eventually_lt_const hk',(h₀ l).eventually_const_lt hl'] with w hw he he'
  have hcont:Continuous (fun t:ℝ=>(j w t).2):=(hc.comp (continuous_const.prodMk continuous_id)).snd
  obtain ⟨t,ht,hu⟩:=isPreconnected_Ioo.intermediate_value hk hl hcont.continuousOn ⟨he.le,he'.le⟩
  refine ⟨t,(j w t).1,hVU (show (w,t)∈V×ˢU from ⟨hw,hh ht⟩),?_⟩
  change (j w t).2=0 at hu
  exact Prod.ext (by simp [launch]) (by simpa [launch] using hu)
theorem passage (hv:0<(vel f x).2) (hz:x.2=0) (hx:x.1∈Ioo 0 J):
    ∀ᶠ w:Coeff×Plane in 𝓝 (f,x),∃ t u:ℝ,u∈Ioo 0 J ∧ go w.1 w.2 t=launch 0 u:=by
  let y:=fun t=>(go f x t).2
  have hd:deriv y 0≠0:=by
    have h:=ode f x 0
    rw [zero] at h
    have hu:HasDerivAt y (rate x*(vel f x).2) 0:=h.snd
    rw [hu.deriv]
    exact mul_ne_zero (Wheel.up_pos x).ne' hv.ne'
  have hx':(go f x 0).1∈Ioo 0 J:=by rw [zero];exact hx
  have hz':(go f x 0).2=0:=by rw [zero];exact hz
  exact passageAux (f,x) (fun v=>go v.1 v.2) Strand.March.regular hx' hz' hd
end Chambers.Crest