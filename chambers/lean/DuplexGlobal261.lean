import DuplexCap261

/-! No finite violation, no saddle circuit, and no neutral
period in the simultaneous strict-return region. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
variable {p : Params} {m : Plane}

theorem Bay.off (h : Bay p) (he : p.field.eval m=0) : m.2≠0 := by
  intro hn
  have hv := congrArg Prod.snd he
  rw [p.field_eval] at hv
  change m.1*m.2+p.A/(1+2*p.q)=0 at hv
  rw [hn,mul_zero,zero_add] at hv
  exact (div_ne_zero h.A.ne' (by linarith only [h.q])) hv

theorem Hub.lower (h : Hub p) (he : p.field.eval m=0) (hm : m.2<0) :
    0<det (model p) m ∧ p.field.trace m<0 := by
  let u := p.flipConjugacy h.A.ne'
  have hy : 0<(u.map m).2 := div_pos (neg_pos.mpr hm) h.A
  obtain ⟨hd,ht⟩ := h.flip.upper (u.equilibrium he) hy
  have ha : det (model p.flipped) (u.map m)=det (model p) m/p.A^2 := by
    change det (model p.flipped) (p.flipPoint m)=_
    simp [det,model,asRaw,Offset.Raw.make,Params.flipped,Params.flipPoint]
    field_simp [h.A.ne'];ring
  rw [ha] at hd
  rw [Tests.flip_trace h.A] at ht
  exact ⟨(div_pos_iff_of_pos_right (sq_pos_of_pos h.A)).mp hd,
    neg_of_mul_pos_right ht (inv_nonpos.mpr (neg_nonpos.mpr h.A.le))⟩

theorem Hub.finite_reg (h : Hub p) {m : Plane} (he : vel (model p) m=0) :
    0<det (model p) m ∧ tr (model p) m≠0 := by
  rw [←field_eval,spec] at he
  rw [←field_trace,spec]
  rcases lt_or_gt_of_ne (h.toBay.off he) with hm|hm
  · obtain ⟨ha,hb⟩ := h.lower he hm
    exact ⟨ha,hb.ne⟩
  obtain ⟨ha,hb⟩ := h.upper he hm
  exact ⟨ha,hb.ne'⟩

theorem Hub.no_circuit (h : Hub p) : ¬circuit (model p) :=
  h.toBay.oval.free (fun _ he => (h.finite_reg he).1)
theorem Hub.no_finite (h : Hub p) : ¬badFinite (model p) := by
  rintro ⟨m,he,hd|⟨_,ht⟩⟩
  · exact (h.finite_reg he).1.ne' hd
  exact (h.finite_reg he).2 ht

structure OpenBay (p : Params) : Prop extends Hub p where
  high : Clear p
  low : Clear p.flipped

theorem OpenBay.test (h : OpenBay p) (he : p.field.eval m=0) : Tests.Clean p.field m := by
  rcases lt_or_gt_of_ne (h.toHub.toBay.off he) with hm|hm
  · let u := p.flipConjugacy h.A.ne'
    have hy : 0<(u.map m).2 := div_pos (neg_pos.mpr hm) h.A
    have hx : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint;unfold Params.flipPoint;fun_prop
    exact Tests.Clean.pull u hx (h.toHub.flip.strict h.low (u.equilibrium he) hy).clean
  exact (h.toHub.strict h.high he hm).clean

theorem OpenBay.regular (h : OpenBay p) : model p∈U := by
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · exact h.toHub.no_finite he
  · exact h.toHub.toBay.oval.infinity he
  · obtain ⟨G,P,x,hP,ha⟩ := (Return.neutral_iff_return _).mp he
    rw [spec] at hP
    obtain ⟨m,⟨hv,_⟩,hm,_⟩ := FourCycles.periodic_orbit_mark hP.1
    exact h.test hv _ hm _ _ hP ha
  exact h.toHub.no_circuit he
end Chambers.Fence.Two
