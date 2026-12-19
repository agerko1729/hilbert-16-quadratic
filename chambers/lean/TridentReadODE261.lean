import TridentRead261
import WheelTrap261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

private theorem reverse_local {u v : ℝ → ℝ} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt u (v t) t)
    (hc : ContinuousAt v 0) (hv : v 0 ≠ 0) :
    ∃ T : ℝ → ℝ, T (u 0) = 0 ∧ Tendsto T (𝓝 (u 0)) (𝓝 0) ∧
      ∀ᶠ s in 𝓝 (u 0), u (T s) = s ∧ HasDerivAt T (v (T s))⁻¹ s := by
  have h := (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd hc).hasStrictFDerivAt_equiv hv
  let e := h.toOpenPartialHomeomorph u
  let T := h.localInverse u _ _
  have hs := h.localInverse_tendsto
  have he : ∀ᶠ s in 𝓝 (u 0), s ∈ e.target := e.open_target.mem_nhds h.image_mem_toOpenPartialHomeomorph_target
  refine ⟨T,h.localInverse_apply_image,hs,?_⟩
  filter_upwards [he,hs.eventually hd,hs.eventually (hc.eventually_ne hv),
    eventually_eventually_nhds.mpr h.eventually_right_inverse] with s hs hd hv he
  exact ⟨he.self_of_nhds,HasDerivAt.of_local_left_inverse (e.continuousAt_symm hs) hd hv he⟩


namespace Boundary
variable {h:Boundary f K m} (hs:h.deep) (he:e^2=1) {y:ℝ}
theorem readD (hy:y∈Ioo 0 h.cap):HasDerivAt (fun u=>(read hs he u).1)
    ((vel f (read hs he y)).1/((read hs he y).1*y)) y:=by
  let p:=read hs he y
  obtain ⟨⟨hp,_⟩,hh⟩:=read_spec hs he (Ioo_subset_Ioc_self hy)
  have hv:(vel f p).2=p.1*y:=by rw [h.speed,show p.2=y-m from hh];ring
  have hn:(vel f p).2≠0:=by rw [hv];exact mul_ne_zero (right_ne_zero_of_mul (signed hs he hy).ne') hy.1.ne'
  obtain ⟨z,hz,hw,h₀,hK⟩:=h.toGuard.rim_through hp (fun ht=>hn (congrArg Prod.snd ht))
  let q:=affine ∘ z
  let u:=fun t=>m+(q t).2
  let v:=fun t=>(z t).2*(vel f (q t)).2
  have hr:q 0=p:=h₀
  have hu:u 0=y:=by unfold u;rw [hr,show p.2=y-m from hh];ring
  have hj:v 0≠0:=by unfold v;rw [hr];exact mul_ne_zero hw.ne' hn
  have hq:HasDerivAt q ((z 0).2 • vel f p) 0:=by rw [←hr];exact hz.affine_rate hw.ne'
  have hw':ContinuousAt (fun t=>(z t).2) 0:=hz.cont.snd.continuousAt
  have cv:ContinuousAt v 0:=by
    have hc:Continuous (vel f):=by unfold vel hom;fun_prop
    exact hw'.mul (hc.continuousAt.comp hq.continuousAt).snd
  have hd:∀ᶠ t in 𝓝 0,HasDerivAt u (v t) t:=by
    filter_upwards [hw'.eventually_ne hw.ne'] with t ht
    have ha:HasDerivAt (fun t=>(q t).2) (v t) t:=(hz.affine_rate ht).snd
    exact ha.const_add m
  obtain ⟨T,ht,ht',hs'⟩:=reverse_local hd cv hj
  rw [hu] at ht ht' hs'
  have hsx:∀ᶠ t in 𝓝 0,0<e*(q t).1:=(continuousAt_const.mul hq.continuousAt.fst).eventually_const_lt
    (show 0<e*(q 0).1 by rw [hr];exact signed hs he hy)
  have heq:(fun v=>(read hs he v).1)=ᶠ[𝓝 y] (fun v=>(q (T v)).1):=by
    filter_upwards [hs',ht'.eventually hsx,isOpen_Ioo.mem_nhds hy] with a ha hx hj
    have hu':m+(q (T a)).2=a:=ha.1
    exact congrArg Prod.fst (read_eq hs he (Ioo_subset_Ioc_self hj) ⟨hK _,hx.le⟩ (by linarith only [hu']))
  have h₁:HasDerivAt (fun a=>(q a).1) ((z 0).2*(vel f p).1) (T y):=by rw [ht];exact hq.fst
  apply ((h₁.comp y hs'.self_of_nhds.2).congr_of_eventuallyEq heq).congr_deriv
  change (z 0).2*(vel f p).1*(v (T y))⁻¹=(vel f p).1/(p.1*y)
  rw [ht,show v 0=(z 0).2*(p.1*y) by unfold v;rw [hr,hv],←div_eq_mul_inv,mul_div_mul_left _ _ hw.ne']
end Boundary
end Chambers.Trident.Edge