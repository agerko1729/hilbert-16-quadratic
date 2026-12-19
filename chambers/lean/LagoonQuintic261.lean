import LagoonShelter261

/-! On the vanishing first-quantity hypersurface the second
    coefficient factors over the damping at the three other poles. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open FourCycles.Focus.General (mode factor twist phase original poly wave back R)
open FourCycles.Confinement (freq)
def pulse (a:Sheet):=(a.P*a.u+a.B)*(a.P*a.v+a.B)*(a.P*a.w+a.B)
namespace Valid
variable {a:Sheet} (h:a.Valid)
include h
theorem pulse_val (he:a.sign=0):a.q*a.pulse=a.Z*(-(1+a.q)*a.Z^2+2*a.P*a.Z+(1-a.q)*a.Δ*a.P^2):=by
  have hc:a.Δ*(a.V+1)=a.q*((1-a.u)*(1-a.v)+(1-a.u)*(1-a.w)+(1-a.v)*(1-a.w)):=by
    unfold V Δ
    field_simp [sub_ne_zero.mpr h.one.1.symm,sub_ne_zero.mpr h.one.2.1.symm,sub_ne_zero.mpr h.one.2.2.symm];ring
  unfold sign at he
  have ht:a.q*a.pulse=a.q*a.Z^3+a.P*(2-a.Z)*a.Z^2+a.P^2*a.Δ*((a.V+1)*a.Z-a.P):=by
    unfold pulse Z P B Δ at *;linear_combination -(1+2*a.q)^2*(2+3*a.q-a.q*(a.u+a.v+a.w))*hc
  rw [ht];unfold P at *;linear_combination (1+2*a.q)^2*a.Δ*he
theorem pulse_pos (hi:a.Inner) (he:0≤a.sign):0<a.pulse:=by
  have hh:a.P*a.u+a.B<a.P*a.v+a.B:=by linarith only [mul_lt_mul_of_pos_left h.sorted.1 h.leading]
  refine mul_pos ?_ (a.highW h hi)
  rcases le_or_gt 0 (a.σ 0) with hs|hs
  · have hk:a.Frame:=⟨h.1,hi,hs⟩
    have ht:a.W<a.w:=by
      by_contra! hw
      rcases hw.eq_or_lt with hw|hw
      · exact (hk.weak hw).not_ge he
      exact (((hk.level a.W).climb (hi.2.2.trans h.sorted.2.1) hw).trans ((hk.level a.W).weak rfl)).not_ge he
    have hv:0<a.atTrace a.v 0:=by
      rw [a.lift_trace h.1.1.ne'];exact mul_pos (mul_pos (sub_pos.mpr hi.2.2) h.1.1) (sub_pos.mpr ht)
    rw [atTrace,add_zero] at hv
    have hc:a.P*a.v+a.B<0:=neg_of_mul_pos_right hv (sub_nonpos.mpr hi.2.2.le)
    exact mul_pos_of_neg_of_neg (hh.trans hc) hc
  have hb:=hi.blaze h hs he
  have hu:0<a.Ux:=by rw [hb.1.rate];exact mul_pos hb.1.hn (sub_pos.mpr ((le_max_left ..).trans_lt hb.2.1))
  have hc:0<a.P*a.u+a.B:=by unfold Ux at hu;unfold P B;linarith only [hu]
  exact mul_pos hc (hc.trans hh)
theorem ash_mode:mode (field a.ash) 0=⟨-a.q,(a.Z-2)/a.ω,-a.V,0,-1,1/a.ω⟩:=by
  let f:=field a.ash
  have hh:freq f 0=a.ω:=by
    unfold freq;rw [field_det,ash,←flipY_zero,Hold.reverse_area,(a.mark 0).2.2];rfl
  have hr:R f 0=1:=by simp [R,f,field,ash,reverse,reflect,F,FourCycles.Poly.dx]
  have hb:FourCycles.Focus.General.K f 0=a.ω:=by
    rw [FourCycles.Focus.General.K,hh];simp [f,field,ash,reverse,reflect,F,FourCycles.Poly.dx]
  change mode f 0=_
  have hc:a.V=(a.q+a.B+a.C-1)/a.ω^2:=by rw [h.sum_val,h.sqω,mul_div_cancel_left₀ _ h.pos.ne']
  rw [hc]
  unfold FourCycles.Focus.General.mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,FourCycles.Focus.General.frame,hr,hb]
  simp [original,f,field,ash,reverse,reflect,F,Z,P]
  field_simp [h.frequency.ne'];ring_nf;simp
theorem ash_quintic (hi:a.Inner) (hs:a.sign=0):Hopf.Steps (-1) 2 (a.ash,0):=by
  have he:a.Z*(a.V+a.q)=a.P:=sub_eq_zero.mp hs
  obtain ⟨hz,hn⟩:=mul_ne_zero_iff.mp (he.trans_ne h.leading.ne')
  have hV:a.V=a.P/a.Z-a.q:=by field_simp;linarith only [he]
  have hp:Hopf.first a.ash 0=0:=by
    rw [ash,Lagoon.flip_first,(mul_eq_zero.mp (h.first.trans hs)).resolve_right h.frequency.ne',neg_zero]
  let m:=mode (field a.ash) 0
  have hf:factor m=a.Z:=by
    have ht: -a.q+ -a.V≠0:=by intro e;apply hn;linarith only [e]
    simp only [m,h.ash_mode,factor,ite_eq_right ht]
    apply (div_eq_iff ht).mpr;unfold P at he;linarith only [he]
  have ht:a.Z*twist m= -4*a.q*a.pulse/(a.ω^3*a.Z^2):=by
    have ha: -4*a.q*a.pulse= -4*(a.q*a.pulse):=by ring
    rw [ha,h.pulse_val hs,←h.sqω]
    simp only [m,h.ash_mode,twist,phase,hV]
    field_simp [h.frequency.ne'];unfold P;ring
  have hh:0<5-a.Z:=by
    have hv:0<a.u+a.v+a.w-2:=by linarith only [hi.1,hi.2.2,h.sorted.2.1]
    unfold Z P B;linarith only [mul_pos h.1.1 hv,h.1.2]
  have hj:a.Z*twist m<0:=by
    rw [ht];have hm:=h.frequency
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h.1.1) (h.pulse_pos hi hs.ge)) (by positivity)
  have hd:Hopf.second a.ash 0<0:=by
    rw [(Hopf.higher_formula hp).1]
    change factor m*(5-factor m)*twist m/192<0
    rw [hf,mul_right_comm];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hj hh) (by norm_num)
  have hv:Lagoon.Port a.ash:=(h.harbor hi.1).flip
  exact Hopf.quintic hv.rotor.base a.ash_mark hv.positive hp (by linarith only [hd])
theorem glow (hi:a.Inner) (hs:0≤a.sign):a.ashore:=by
  rcases hs.eq_or_lt with hs|hs
  · have hv:Lagoon.Port a.ash:=(h.harbor hi.1).flip
    exact h.secure hi.1 ((hv.rotor.early (h.ash_quintic hi hs.symm)).self_of_nhds hv.rotor.base)
  exact (show a.Ember from ⟨h,hi.1,hs⟩).ashore
end Valid
end Sheet
end Chambers.Sct.Inlet
