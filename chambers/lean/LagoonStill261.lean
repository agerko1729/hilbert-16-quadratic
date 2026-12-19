import LagoonPiece261

/-! On every short moving arc the continuous potential increases.
    This excludes a closed graph even at an invariant saddle connection. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Straight
open Chambers.Sct.Inlet.Hit (Y Q)
variable {a:Sheet} (h:a.Straight)
include h
theorem clear_wall (hk:Guard (a.F 0) K):False:=by
  have hY {p:Plane} (hp:p∈rim K):0<Y p:=above hk _ (Guard.rim_closure hp)
  obtain ⟨r,_,hr⟩:=hk.point (p:=(1,0)) (by simp)
  obtain ⟨p,hp,hm⟩:=hk.compact_rim.exists_isMaxOn ⟨_,hr⟩ (fun _ hx=>(h.contX (hY hx)).continuousWithinAt)
  let B:Wheel.Face:=⟨p,hk.nonzero hp.1⟩
  let z:=B.boundary hk
  have hc:Continuous z:=B.continuous_boundary hk
  have hz (t:ℝ):z t∈rim K:=B.mem hk t
  have he:z 0=p:=B.boundary_start hk hp
  have avoid {S:Set Plane} (hf:S.Finite):∀ᶠ t in 𝓝 (0:ℝ),t≠0 → z t∉S:=by
    have ha:(z ⁻¹' S).Finite:=hf.preimage (B.boundary_injective hk).injOn
    filter_upwards [(ha.sdiff (t:={0})).isClosed.isOpen_compl.mem_nhds
      (show (0:ℝ)∈((z ⁻¹' S) \ {0})ᶜ by simp)] with t ht hn he
    exact ht ⟨he,hn⟩
  have hr:∀ᶠ t in 𝓝 (0:ℝ),0<t → 0<spin (a.F 0) (z t) ∧ (z t).2≠0 ∧ a.drift (z t)≠0:=by
    filter_upwards [avoid (h.valid.finite 0),avoid (hk.line_finite (v:=(1,0)) (by simp)),
      avoid (hk.line_finite (v:=(a.w,1)) (by simp))] with t ht hi hj ht'
    refine ⟨(hk.moving (hz _)).resolve_right (ht ht'.ne'),fun he=>hi ht'.ne' ⟨hz _,by simp [wedge,he]⟩,?_⟩
    intro he
    have hv:=(mul_eq_zero.mp he).resolve_left h.valid.1.1.ne'
    exact hj ht'.ne' ⟨hz _,by unfold wedge;linarith only [hv]⟩
  obtain ⟨s,hs,hs'⟩:=Metric.eventually_nhds_iff.mp hr
  have ha (t:ℝ) (ht:t∈Ioo 0 s):0<spin (a.F 0) (z t) ∧ (z t).2≠0 ∧ a.drift (z t)≠0:=
    hs' (by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2) ht.1
  have hrate (t:ℝ) (ht:t∈Ioo 0 s):∃ k>(0:ℝ),HasDerivAt z (k • vel (a.F 0) (z t)) t:=B.boundary_d hk t (ha _ ht).1
  obtain ⟨u,hu,hpiece⟩:=h.piece hc hs hrate (fun t ht=>(ha _ ht).2.2)
  let V:=a.totalX ∘ z
  have hV:Continuous V:=continuous_iff_continuousAt.mpr fun t=>(h.contX (hY (hz _))).comp hc.continuousAt
  have hd (t:ℝ) (ht:t∈Ioo 0 u):∃k>(0:ℝ),HasDerivAt V (k*a.riseX (z t)) t:=by
    obtain ⟨k,hk,hd⟩:=hrate _ ⟨ht.1,ht.2.trans_le hu.2⟩
    exact ⟨k,hk,h.derivative (hY (hz _)) (hpiece _ ht) hd⟩
  have hmono:MonotoneOn V (Icc 0 u):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hV.continuousOn
    · rw [interior_Icc];exact fun t ht=>(hd t ht).choose_spec.2.differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨k,hk,hd⟩:=hd _ ht
    rw [hd.deriv]
    exact mul_nonneg hk.le (h.rising (hY (hz _)) (ha _ ⟨ht.1,ht.2.trans_le hu.2⟩).2.1)
  have hflat (t:ℝ) (ht:t∈Ioo 0 u):V t=V 0:=le_antisymm (by
    change a.totalX (z t)≤a.totalX (z 0);rw [he];exact hm (hz t))
    (hmono ⟨le_rfl,hu.1.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1.le)
  have hzero (t:ℝ) (ht:t∈Ioo 0 u):Q (z t)=0:=by
    by_contra hn
    obtain ⟨k,hk,hd⟩:=hd _ ht
    have he:V =ᶠ[𝓝 t] fun _=>V 0:=(isOpen_Ioo.eventually_mem ht).mono hflat
    exact (mul_pos hk (h.upward (hY (hz _)) (ha _ ⟨ht.1,ht.2.trans_le hu.2⟩).2.1 hn)).ne'
      (hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he))
  obtain ⟨t,h₁,h₂⟩:=exists_between hu.1
  have ht:t∈Ioo 0 u:=⟨h₁,h₂⟩
  have hv:t∈Ioo 0 s:=⟨h₁,h₂.trans_le hu.2⟩
  obtain ⟨k,hk,hd⟩:=hrate t hv
  have hdY:=h.dY hd
  have hv₁:HasDerivAt (fun s=>(z s).1) (k*(vel (a.F 0) (z t)).1) t:=hd.fst
  have hdQ:HasDerivAt (Q ∘ z) (k*(vel (a.F 0) (z t)).1*Y (z t)) t:=by
    rw [hzero _ ht,mul_zero] at hdY
    refine (((hv₁.const_sub 1).fun_mul hdY).const_sub 1).congr_deriv ?_;simp
  have he:Q ∘ z =ᶠ[𝓝 t] fun _=>0:=(isOpen_Ioo.eventually_mem ht).mono hzero
  have hj:=hdQ.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  have hm:=(mul_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (hY (hz t)).ne')).resolve_left hk.ne'
  exact spin_move (ha _ hv).1 (Prod.ext hm ((a.transverse _ _).trans (hzero _ ht)))
theorem clear:a.clear:=⟨h.valid,h.inner,(h.valid.harbor h.inner.1).clean (a.mark _).2.1 (fun _=>h.clear_wall),h.negative⟩
end Sheet.Straight
end Chambers.Sct.Inlet
