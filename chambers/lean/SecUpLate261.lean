import SecUpFence261

/-! A strict inward disk at positive trace forces a
return at a slightly larger angle. For a rising saddle
trace this gives the two-orbit rotation criterion. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Wheel Chambers.Affine Gauge
variable {w : Slice} {t : ℝ}

theorem Slice.Valid.rising (h : w.Valid) (ht : 0<tr w.f 0) (hk : 0<w.slope)
    (hm : 0≤tr w.f (peg 1)) (hlo : w.atTime<t) (hhi : t≤1) :
    0<tr (w.model.F t) (peg 1) := by
  have hw : 1≤determinant w.matrix := by
    rw [Slice.matrix,Gauge.value]
    apply le_add_of_nonneg_right
    exact mul_nonneg (sq_nonneg _) (by unfold H;linarith only [h.hd])
  have hh : 0<tr (w.model.F 1) (peg 1) := by
    have hc : 0<w.duration := div_pos ht h.hz
    have hp := mul_pos (mul_pos (sub_pos.mpr h.edge) h.frame.1)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw) hm) (mul_pos hc hk))
    have he := h.position
    rw [w.model.flow,Slice.weight] at he
    rw [w.model.flow]
    apply pos_of_mul_pos_right _ (h.when ht).le
    linarith only [hp,he,congrArg ((1-w.atTime)*·) h.start]
  have hp : 0≤tr (w.model.F w.atTime) (peg 1) := by rw [h.position];exact mul_nonneg h.clock.le hm
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr h.edge.le)
  rw [w.model.flow] at hp hh ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr hhi) hp,mul_pos (sub_pos.mpr hlo) hh]

theorem Slice.Valid.rotor (h : w.Valid) (ht : tr w.f 0^2<4*det w.f 0) : Rotor w.f := by
  have hf : Node.Focus (jac w.f 0) := by rwa [Node.Focus,trace_jac,determinant_jac]
  exact ⟨h.sole.1,fun _ hp => pos_of_mul_pos_right (hf.sign hp) h.height.le⟩

theorem Slice.Valid.fence (h : w.Valid) (hf : tr w.f 0^2<4*det w.f 0)
    (hm : 0<tr w.f 0) (h₀ : Up.Holds w.f) : ∃ t∈h.decode.1.path.seen,w.atTime<t := by
  let P:=w.model
  let a:=w.atTime
  let g:=fun t => leftPair w.f (steer w.A Id2 P a t)
  have hz : g a=w.f := by unfold g;rw [steer_eq h.decode.1 h.direct.ne',Node.left_id]
  have hc : Continuous g := SaddleForm.left_cont continuous_const (steer_cont ..)
  have hlim : Tendsto g (𝓝[>] a) (𝓝 w.f) := by
    simpa only [hz] using (hc.tendsto a).mono_left (nhdsWithin_le_nhds (s:=Ioi a))
  have hr := h.rotor hf
  have htr : Continuous (fun f : Coeff => tr f 0) := by unfold tr;fun_prop
  have hd : Continuous (fun f : Coeff => det f 0) := by unfold det;fun_prop
  have he : ∀ᶠ t in 𝓝[>] a,t∈Ioo a P.stop ∧ ∃ H,(field (g t)).PeriodicOrbit H := by
    filter_upwards [Ioo_mem_nhdsGT (h.live hm hf).2,hlim.eventually (h₀.near hr),hlim.eventually hr.near,
      hlim.eventually (htr.continuousAt.eventually_const_lt hm),hlim.eventually (hd.continuousAt.eventually_const_lt h.sole.2.1),
      hlim.eventually (Zeros.leading_persists h.inf),hlim.eventually (h.sole.near h.inf)] with t ht hh hr htr hd hl hs
    have hz : vel (g t) 0=0 := by unfold g;rw [SaddleForm.vel_left,h.sole.1,act_zero]
    obtain ⟨G,hG,_⟩ := (hh hz).choose_spec.disk (hr hz) htr hd (Zeros.finite hl.1 (hs hz).simple)
    exact ⟨ht,G,hG⟩
  obtain ⟨t,ht,G,hG⟩ := he.exists
  have hh : Pushes w.A 0 (w.weight • leftPair w.f Id2) (P.F a) := by rw [Node.left_id];exact h.forward
  have hk := (steer_push h.decode.1 hh t).conjugacy.periodic ((clockChange _ _ h.clock.ne').periodic hG)
  obtain ⟨x,hx⟩ := h.decode.1.path.crossing ⟨(h.when hm).trans ht.1,ht.2⟩ hk
  exact ⟨t,⟨_,_,hx⟩,ht.1⟩

theorem Slice.Valid.late (h : w.Valid) (hf : tr w.f 0^2<4*det w.f 0)
    (ht : 0<tr w.f 0) (hk : 0<w.slope) (hm : 0≤tr w.f (peg 1)) (he : Up.Holds w.f) :
    w.model.Ready := by
  let b:=h.decode.1
  let L:=b.path
  obtain ⟨u,hu,hh⟩ := h.fence hf ht he
  have hsub : L.seen⊆Icc 0 L.top := by rintro _ ⟨x,K,h⟩;exact ⟨h.ht.1.le,h.ht.2.le⟩
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  obtain ⟨E,hE,hmax⟩ := hc.exists_isGreatest ⟨u,subset_closure hu⟩
  have hp := hh.trans_le (hmax (subset_closure hu))
  have hv : E∈L.interval := ⟨(h.when ht).trans hp,b.bounded hE⟩
  have h₁ : E<1 := Base.before_one (P:=w.model) ⟨hv.1.le,hv.2⟩
  exact ⟨b,Route.projection hv (h.rising ht hk hm hp h₁.le) hE (fun _ h => hmax (subset_closure h))⟩

end Chambers.SecPair
