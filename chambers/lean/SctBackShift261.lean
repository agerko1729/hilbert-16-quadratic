import SctHigh261

/-! The strict one-third boundary can be crossed
    locally by opening the radial gap, without
    changing the component of the marked field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
variable {f g : Coeff}

theorem keep_size (hf : f∈U) (hz : vel f 0=0) :
    ∀ᶠ g in 𝓝 f, vel g 0=0 → JoinedIn U f g ∧ sizes g 0=sizes f 0 := by
  have hh := (Capture.upper _ hf).mark hf hz
  have hv : Continuous (fun g : Coeff => (g,(0:Plane))) := by fun_prop
  filter_upwards [(hv.tendsto f).eventually hh,Duet.Hyper.near_join hf] with g hg hj hz
  exact ⟨hj,hg hz⟩

theorem small_size (h : Wheel.noPair g) : (sizes g 0).2≤1 := by
  apply encard_le_one_iff_subsingleton.mpr
  intro G hG H hH
  exact h ⟨hG.1.1,hG.2.2⟩ ⟨hH.1.1,hH.2.2⟩

theorem Constrict.Route.small (h : Constrict.Route f) (hf : f∈U) (ht : 0<tr f 0) : (sizes f 0).2≤1 := by
  have hv : Tendsto (Wheel.tilt f) (𝓝 0) (𝓝 f) := by
    simpa only [Wheel.tilt_base] using (Wheel.tilt_cont f).tendsto 0
  obtain ⟨v,hn,hh⟩ := ((h.excluded.freq h.sole h.inf ht).and_eventually (hv.eventually (keep_size hf h.sole.1))).exists
  rw [←(hh (h.rotor.tilted v).base).2]
  exact small_size hn

namespace Base
variable {P : Base} {t s : ℝ}
def backShift (P : Base) (t : ℝ) := (P.op.displace t).op

theorem shift_frames (P : Base) (s : ℝ) :
    (P.backShift s).z=P.z ∧ (P.backShift s).d=P.d ∧ (P.backShift s).w=P.w+s ∧ (P.backShift s).k=P.k := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [backShift,op,displace,z,d,a,b,w,k];ring

theorem enterBack (v : P.Loose) (hz : P.z<0) (ht : t∈Ioo 0 (P.stop 0)) (hj : JoinedIn U f (P.F 0 t))
    (he : sizes f 0=sizes (P.F 0 t) 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (P.backShift s).Loose ∧ t∈Ioo 0 ((P.backShift s).stop 0) ∧
      JoinedIn U f ((P.backShift s).F 0 t) ∧ sizes f 0=sizes ((P.backShift s).F 0 t) 0 := by
  have hc : Continuous (fun Q : Base => Q.op.F 0 t) := by
    have hi : Continuous op := by unfold op a b h d z;fun_prop
    have hh : Continuous (fun Q : Base=>(Q.op,((0:ℝ),t))) := hi.prodMk continuous_const
    simpa only [Function.comp_def] using contF.comp hh
  have hm : Tendsto ((fun Q : Base => Q.op.F 0 t) ∘ P.op.displace) (𝓝[>] (0:ℝ)) (𝓝 (P.F 0 t)) := by
    simpa only [op_op] using (hc.tendsto P.op).comp P.op.shift
  have hv:=v.op.valid (neg_pos.mpr hz)
  filter_upwards [hv.shift,hm.eventually (keep_size hj.target_mem (P.origin 0 t))] with s hs hh
  have hk:=hh ((P.backShift s).origin 0 t)
  have ht' : (P.backShift s).stop 0=P.stop 0 := by rw [stop,stop,normC,normC,(P.shift_frames s).1]
  exact ⟨hs.1.loose.op,ht' ▸ ht,hj.trans hk.1,he.trans hk.2.symm⟩

theorem backCarry.above (h : P.backCarry f) (hq : 1/3≤P.index)
    (ho : (field f).cycles.encard=1) : negativeAccess f := by
  obtain ⟨v,hz,t,ht,hj,he⟩ := h
  obtain ⟨s,hs,v',ht',hj',he'⟩ := (eventually_mem_nhdsWithin.and (enterBack v hz ht hj he)).exists
  obtain ⟨hh,_,hw,hk⟩ := P.shift_frames s
  have h':(P.backShift s).backCarry f:=⟨v',hh.trans_lt hz,t,ht',hj',he'⟩
  have hk₀ : 0<P.k := P.op_k ▸ (v.op.valid (neg_pos.mpr hz)).slope
  apply h'.high (hq.trans_lt ?_) ho
  rw [index,index,hw,hk]
  exact div_lt_div_of_pos_right (lt_add_of_pos_right P.w hs) hk₀

theorem Loose.multiple (v : P.Loose) (hz : P.z<0) (ht : t∈Ioo 0 (P.stop 0))
    (hu : P.F 0 t∈U) (he : 1<(sizes (P.F 0 t) 0).2) :
    P.index<1/3 ∧ 0<(project (P.op.prepared (-t))).B := by
  have hp:=v.op.valid (neg_pos.mpr hz)
  have hk : 0<P.k := P.op_k ▸ hp.slope
  obtain ⟨s,hs,hv,hh,hj,he'⟩ := (eventually_mem_nhdsWithin.and (enterBack v hz ht (JoinedIn.refl hu) rfl)).exists
  let Q:=P.backShift s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.shift_frames s
  have hn := h₁.trans_lt hz
  have hneg : ¬ OpenShallow (Q.op.prepared (-t)) := by
    intro h
    have h' := hv.back hn ⟨hh.1.le,hh.2⟩ h
    have hu := h'.small hj.target_mem (by rw [mark];have := ht.1;positivity)
    rw [←he'] at hu;exact he.not_ge hu
  constructor
  · by_contra! hq
    apply hneg
    apply OpenShallow.high (hv.op.valid (neg_pos.mpr hn)).slope
    change Q.op.k<3*Q.op.w
    rw [op_k,op_w,h₄,h₃]
    rw [index,le_div_iff₀ hk] at hq;linarith only [hq,show 0<s from hs]
  have hc := hp.backFace (t:= -t) (by rw [op_stop,abs_neg,abs_of_pos ht.1];exact ht.2)
  rw [hc.coefs.2.1,div_pos_iff_of_pos_right (sq_pos_of_ne_zero hc.mixed)]
  by_contra! hq
  apply hneg
  apply OpenShallow.negative
  have h (R : Base) : mixed (R.op.prepared (-t)) = (R.z-R.d-t*R.k)*R.k+2*R.z*R.w := by
    unfold mixed; simp [prepared,R.op_w,R.op_k,show R.op.z= -R.z from rfl,show R.op.d= -R.d from rfl];ring
  rw [h,h₁,h₂,h₃,h₄];rw [h] at hq
  linarith only [hq,mul_neg_of_neg_of_pos hz (show 0<s from hs)]

end Base
end Chambers.Sct
