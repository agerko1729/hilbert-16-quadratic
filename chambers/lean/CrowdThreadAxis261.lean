import CrowdThreadCollar261
/-! On the reversed crowded side a shrinking cycle
forces the sign of the tilt, even at zero tilt. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {P : SecPair.Base}

theorem Lobe.reverse_sign (w : Lobe P) (hr : 0<P.r) (hd : P.d≤0) : P.first<0 := by
  have h := w.twin.negative_root (by rw [twin_d];exact neg_nonneg.mpr hd) (neg_neg_of_pos hr)
  rwa [twin_first,neg_pos] at h
theorem Lobe.offset_neg (w : Lobe P) (hr : 0<P.r) (ha : 0<landing P) :
    (seen (1/P.u) P.W).g<0 := by
  apply neg_of_mul_neg_left _ w.dp.le
  rw [w.chart.offset_g]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos one_pos w.chart.high)) hr) ha
theorem Lobe.intense (w : Lobe P) (hf : P.first<0) (hg : (seen (1/P.u) P.W).g<0) :
    0≤(seen (1/P.u) P.W).B := by
  let a:=1/P.u
  let R:=fun t=>seen a (P.F t)
  have hc : Tendsto P.F (𝓝[>] (0:ℝ)) (𝓝 P.W) := by
    rw [←P.begin];exact (w.path.cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have he (i : Fin 12) := (continuous_apply i).continuousAt.tendsto.comp
    (w.at_zero.continuous_temp.tendsto.comp hc)
  have hB : Tendsto (fun t=>(R t).B) (𝓝[>] (0:ℝ)) (𝓝 (seen a P.W).B) := he 4
  have hG : Tendsto (fun t=>(R t).g) (𝓝[>] (0:ℝ)) (𝓝 (seen a P.W).g) := he 6
  obtain ⟨s,x,G,h⟩ := w.starts hf
  apply ge_of_tendsto hB
  filter_upwards [Ioo_mem_nhdsGT h.ht.1,hG.eventually (eventually_lt_nhds hg)] with t ht hg
  obtain ⟨y,J,k⟩ := CrowdPair.Route.before (show s∈w.path.seen from ⟨x,G,h⟩) ht.1 ht.2
  let b := w.base t
  have hr := w.path.rotor _ k.ht
  have hm : Tests.At (P.F t) 0 := ⟨hr.base,w.source_index t,.inr ⟨J,k.periodic,k.marked⟩⟩
  exact reversed_tilt b.model hg ((w.filled t).push b.push) (hm.push b.push) (rotor_high b.push b.direct hr)
    ((w.path.trace _ k.ht).trans_eq (b.push.eigenvalues 0).1.symm)
theorem Lobe.reverse_clear (w : Lobe P) (hr : 0<P.r) (ha : 0<landing P) (hf : P.first<0) : Clear P.W 0 := by
  let k:=w.at_zero.push
  have hg := w.offset_neg hr ha
  have hb := w.intense hf hg
  apply Clear.pull k
  refine w.at_zero.model.reversed_clear (Wheel.simple_push k w.simple) hg hb (w.mark.push k)
    (rotor_high k w.at_zero.direct (SecWeak.rotor ..)) (s:=act _ (1,0)+_) ?_
    ((k.eigenvalues (1,0)).2.trans_lt w.post.2) ?_
  · rw [k.forward,w.post.1,act_zero]
  exact pos_of_mul_pos_left (w.chart.depth_peg.symm ▸ mul_pos (neg_pos.mpr w.chart.down) ha) w.dp.le

theorem Map.axis {p : Offset.Raw} {A : Matrix2} {m : Plane} (k : Map P p 1 A m)
    (hr : 0<P.r) (ha : landing P=0) : p.g=0 ∧ m.1=0 ∧ act A (1,0)+m=(P.r,0) ∧ 0<p.B := by
  let w:=k.lobe
  have g : Pushes A m P.W p.make := by simpa only [one_smul] using k.send
  have hg : p.g=0 := mul_eq_zero.mp (by rw [k.offset_g,ha,mul_zero]) |>.resolve_right w.dp.ne'
  have hy : m.1=0 := mul_eq_zero.mp (by rw [k.xcoord,ha,mul_zero]) |>.resolve_right w.dp.ne'
  have he : act A (1,0)+m=(P.r,0) := by
    refine Prod.ext (by simp [act,hy,k.xl]) ?_
    exact (mul_eq_zero.mp (by rw [k.depth_peg,ha,mul_zero])).resolve_right w.dp.ne'
  refine ⟨hg,hy,he,?_⟩
  have hs : Chambers.det p.make (P.r,0)<0 := by rw [←he,(g.eigenvalues _).2];exact w.post.2
  have hd : p.d<0 := by
    simp [Chambers.det,Offset.Raw.make] at hs
    have hh : 0<p.q:=k.model.lo
    apply neg_of_mul_neg_left _ hr.le
    linarith only [hs,mul_pos hh (sq_pos_of_pos hr)]
  have ht : tr p.make m=0 := by
    have hv := (g.eigenvalues 0).1
    simpa only [act_zero,zero_add] using hv.trans (SecWeak.origin ..).2.1
  rw [axis_trace hg k.pin k.high.ne'] at ht
  exact pos_of_mul_pos_left (by linarith only [ht,hd]) k.high.le

theorem Lobe.clear_axis (w : Lobe P) (hr : 0<P.r) (ha : landing P=0) :
    let p:=seen (1/P.u) P.W
    let m:=startAt (1/P.u) P.W
    let A:=frame (1/P.u) P.W
    p.g=0 ∧ m.1=0 ∧ act A (1,0)+m=(P.r,0) ∧ 0<p.B := w.chart.axis hr ha

theorem Lobe.axis_available (w : Lobe P) (hr : 0<P.r) (ha : landing P=0) (hd : P.d<0) :
    Hopf.available P.W := by
  obtain ⟨hg,_,he,hb⟩:=w.clear_axis hr ha
  let k:=w.at_zero.push
  have hm := w.mark.push k
  have h₀ : Only P.W 0 := Only.pull k (fun _=>line_only hg hm (rotor_high k w.at_zero.direct (SecWeak.rotor ..)) hb.ne')
  have hi : ¬circuit P.W := by
    apply mt k.orbital.carry_circuit
    apply line_free (mt k.inverse.infinity w.inf) ((Node.Elliptic.direct_tags k w.inf w.at_zero.direct).2.symm.trans w.dir)
      (Wheel.simple_push k w.simple) (w.full.push k) hg (congrArg Prod.snd he) ((k.eigenvalues (1,0)).2.trans_lt w.post.2)
    intro z hz hd
    obtain ⟨q,rfl⟩ := Wheel.surj_frame k z
    rw [(k.eigenvalues q).2] at hd
    rw [w.solo q ((Wheel.frame_zeros k q).mp hz) hd.le]
  have hf:=w.reverse_sign hr hd.le
  apply Node.Elliptic.clean_available _ (P.value.trans_lt hf)
  refine ⟨w.mark.zero,w.mark.det,(SecWeak.origin ..).2.1,w.simple,w.inf,hi,?_,?_⟩
  · intro z T hz
    exact w.silent hd hf _ (Wheel.periodic_guard (SecWeak.rotor ..) w.mark.det hz.projects (h₀.around _ hz.projects))
  intro z hz hd ht
  exact h₀ z ⟨hz,hd,.inl ((field_trace _ _).trans ht)⟩
end Chambers.Fence.Crowd
