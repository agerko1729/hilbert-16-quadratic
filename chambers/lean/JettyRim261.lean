import JettyEarlier261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
theorem drift (hz:Trajectory f z) (hw:0<(z 0).2) (hk:IsCompact K) (hr:∀ t,affine (z t)∈K):
    Speed (fun t=>(z t).2):=by
  obtain ⟨q,_,hq⟩:=hk.exists_isMaxOn ⟨_,hr 0⟩ Lift.continuous_speed.continuousOn
  refine ⟨hz.cont.snd,(Lift.speed q)⁻¹,inv_pos.mpr (Lift.speed_pos q),fun t=>?_⟩
  conv_rhs=>rw [←Lift.up_affine (hz.mem t) (hz.height_pos hw t),Lift.height]
  exact inv_anti₀ (Lift.speed_pos _) (hq (hr t))
theorem follow (hk:IsCompact K) {x:Plane} (ha:localArc f K x):
    ∃ w,(field f).Solution w ∧ w 0=x ∧ ∀ t,w t∈K:=by
  obtain ⟨z,hz,hw,he,hr⟩:=ha
  let h:=drift hz hw hk hr
  let w:=(affine ∘ z) ∘ h.iso.symm
  refine ⟨w,fun t=>?_,by simpa [w,h.zero_inv] using he,fun _=>hr _⟩
  rw [field_eval]
  have hu:=(hz.height_pos hw (h.iso.symm t)).ne'
  have hh:=(hz.affine_rate hu).scomp t (h.backwards t)
  rw [smul_smul,inv_mul_cancel₀ hu,one_smul] at hh
  exact hh
theorem scale_launch (s t:ℝ):s • launch 0 t=launch 0 (s*t):=by
  ext <;>simp [launch]
theorem miss (h:Guard f K) (hs:Separate f K) {x:ℝ} (hx:HasRay (field f) 0 x):
    launch 0 x∉rim K:=by
  intro hp
  have hv:vel f (launch 0 x)≠0:=by
    intro he;apply hx.start;rw [field_eval,he];rfl
  obtain ⟨w,hw,h₀,hk⟩:=follow h.compact_rim (h.rim_through hp hv)
  obtain ⟨T,hT,a,ha,hb,hh,_⟩:=hx.hit
  have hc:=FourCycles.Field.segment_unique hh (fun t _=>hw t) (ha.trans h₀.symm) ⟨hT.le,le_rfl⟩
  have he:w T=w 0:=by
    apply rim_ray (hk 0) (hk T)
    rw [h₀,←hc,hb]
    refine ⟨rayReturn (field f) 0 x / x,div_pos hx.pos' hx.pos,?_⟩
    rw [scale_launch,div_mul_cancel₀ _ hx.pos.ne']
  have hw':Function.Periodic w T:=by
    have hv:=(hw.shift T).unique hw (a:=0) (by simpa using he)
    exact fun t=>congrFun hv t
  have hm:∃ s t,w s≠w t:=by
    by_contra! hh
    have he:w=fun _=>w 0:=funext fun t=>hh t 0
    have hu:deriv w 0=0:=by rw [he,deriv_const]
    rw [(hw 0).deriv,field_eval,h₀] at hu
    exact hv hu
  exact Set.disjoint_left.mp (hs _ ⟨w,hw,hm,⟨T,hT,hw'⟩,rfl⟩) (hk 0).1 (mem_range_self 0)

theorem beyond (h:Guard f K) (hs:Separate f K) (_hJ:0<J) (hr:∀ t∈Ioc 0 J,HasRay (field f) 0 t):
    ∃ R>J,∀ t∈Icc 0 R,launch 0 t∈Wheel.inner K:=by
  obtain ⟨r,h₁,h₂⟩:=h.point (show launch 0 1≠0 by simp [launch])
  rw [scale_launch,mul_one] at h₂
  have hh:J<r:=lt_of_not_ge fun hn=>miss h hs (hr _ ⟨h₁,hn⟩) h₂
  obtain ⟨u,h₃,h₄⟩:=exists_between hh
  refine ⟨u,h₃,fun t ht=>?_⟩
  have he:t/r∈Ico 0 1:=⟨div_nonneg ht.1 h₁.le,(div_lt_one h₁).mpr (ht.2.trans_lt h₄)⟩
  simpa only [scale_launch,div_mul_cancel₀ _ h₁.ne'] using rim_inner h₂ he
end Chambers.Jetty