import PorticoMount261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V W:Plane→Plane} {d:Coeff} {Z:Plane→ℝ} {k:Key} {R:ℝ}
lemma unwind (h:ContDiff ℝ 1 V) (p:Plane):∃j:ℝ→Plane,Tendsto j (𝓝 0) (𝓝 p) ∧ ∀ᶠt in 𝓝 0,warp V t (j t)=p:=by
  let G:=fun a:ℝ×Plane=>warp V a.1 a.2
  have hc:ContDiff ℝ 1 G:=by unfold G warp;fun_prop
  let L:=ContinuousLinearMap.inr ℝ ℝ Plane
  have hh:G ∘ L=id:=by funext u;exact stand
  have hg: (fderiv ℝ G (0,p)).comp L=ContinuousLinearMap.id ℝ Plane:=by
    have hv:=((hc.differentiable one_ne_zero (L p)).hasFDerivAt.comp p L.hasFDerivAt)
    rw [hh] at hv
    exact hv.unique (hasFDerivAt_id p)
  have hi: ((fderiv ℝ G (0,p)).comp L).IsInvertible:=by
    rw [hg]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g:=ContinuousLinearMap.id ℝ Plane) <;> ext <;>rfl
  let H:=hc.contDiffAt (x:=((0:ℝ),p))
  refine ⟨_,?_,(H.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ hh=>hh.trans stand⟩
  simpa only [H.implicitFunction_apply_self one_ne_zero hi] using (H.contDiffAt_implicitFunction one_ne_zero hi).continuousAt.tendsto
lemma Wing.trip (h:Wing f d K W) (e:Guard f K) (hw:closure (inner K)⊆Metric.ball (0:Plane) R)
    (hp:p∈rim K) (hz:vel f p=0):
    ∀ᶠk in 𝓝 ((0,d):Key),0<k.1→¬Radial (path f k) K (warp W k.1) R:=by
  obtain ⟨j,ht,hj⟩:=unwind h.smooth p
  have hs:Tendsto (fun k:Key=>j k.1) (𝓝 (0,d)) (𝓝 p):=ht.comp (continuous_fst.tendsto _)
  have hc:Continuous (fun x:Key×Plane=>wedge x.2 (pull f W x.1 x.2)):=by
    have ha:=h.smooth.continuous;unfold wedge pull jac act vel hom;fun_prop
  have ha:0<wedge p (pull f W (0,d) p):=by simpa [force,drag,pull,hz] using h.knot p hp hz
  have hb:=Guard.rim_closure hp
  filter_upwards [(continuous_fst.tendsto ((0,d):Key)).eventually hj,hs.eventually_ne (e.nonzero hp.1),
    hs.eventually (Metric.isOpen_ball.mem_nhds (hw hb)),(hc.tendsto ((0,d),p) |>.comp (tendsto_id.prodMk_nhds hs)).eventually_const_lt ha] with k hh hn hm he hk hrad
  have hv:=hrad _ ⟨Metric.ball_subset_closedBall hm,show warp W k.1 (j k.1)∈closure (inner K) from hh.symm ▸ hb⟩ hn
  rw [Wheel.spin,pull_eq (V:=W),hh,hz,zero_sub] at hv
  have hu:0<k.1*wedge (j k.1) (pull f W k (j k.1)):=mul_pos hk he
  simp [wedge] at hu hv;linarith only [hu,hv]
theorem Current.obstacle (h:Current f d Z K) (e:Guard f K) (hr:Corners.Room f 0) (hp:p∈rim K) (hz:vel f p=0):
    ∀ᶠk in 𝓝 ((0,d):Key),0<k.1→¬Alone (path f k):=by
  have hf:=Zeros.finite (leading_of_good_infinity hr.inf) hr.simple
  obtain ⟨R,hR⟩:=e.compact_inner.isBounded.subset_ball (0:Plane)
  obtain ⟨V,hV⟩:=h.lift e hr.simple hf
  obtain ⟨W,hW⟩:=h.wing e hr.simple hf
  let H:Glide f d K V W:=⟨hV,hW⟩
  filter_upwards [H.mount e hf hR,hV.raised e hR hf,hW.trip e hR hp hz] with k hm hv hw ht ha
  have hc:Continuous (uncurry (winged V W k)):=H.cp.comp (continuous_const.prodMk continuous_id)
  have h₀:winged V W k 0=warp V k.1:=by unfold winged;rw [show flight V W 0=V by funext p;simp [flight]]
  have h₁:winged V W k 1=warp W k.1:=by unfold winged;rw [show flight V W 1=W by funext p;simp [flight]]
  have hs:Radial (path f k) K (winged V W k 0) R:=by rw [h₀];exact (hv ht ha.room.zero).spin
  have hh:=ha.thread hc (hm ht) hs 1 ⟨zero_le_one,le_rfl⟩
  rw [h₁] at hh;exact hw ht hh
end Chambers.Portico
