import CrowdKept261

/-! The high-ordinate test also excludes circuits whose
anchor is the unoccupied lone focus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
open Tests (Normal)
variable {p : Raw} {m : Plane} {f : Coeff} {w : Binest.Data} {t : ℝ}
def Cold (p : Raw) (m : Plane) : Prop := Oval p ∧ p.B≤0 ∧
  (p.d<0 ∨ (p.B<0 ∧ p.d*m.2<(1+2*p.q)*p.g))

theorem Cold.forbid (h : Cold p m) (hz : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m<0) : ¬Carries p m := by
  intro hg
  rcases h.2.2 with ha|⟨hb,ha⟩
  · exact ha.not_gt (h.1.damping h.2.1 hy hg)
  have hw : Wing p m := ⟨h.1,hb,hy,by rwa [←Tests.spec,field_eval],by rwa [←Tests.spec,field_trace],hg⟩
  obtain ⟨r⟩ := hw.roots
  have hu := r.sum
  have hv := r.prod
  change p.d= -p.B*(r.r+r.s) at hu
  change (1+2*p.q)*p.g= -p.B*r.r*r.s at hv
  rw [hu,hv] at ha
  linarith only [ha,mul_lt_mul_of_pos_left (hw.right r) (mul_pos (neg_pos.mpr hb) r.hr),
    mul_pos (mul_pos (neg_pos.mpr hb) (r.hr.trans r.hrs)) hy]

theorem Cold.near (h : Cold (Tests.unpack f) (Tests.shift f)) :
    ∀ᶠ g in 𝓝 f,g 4=f 4 → Cold (Tests.unpack g) (Tests.shift g) := by
  let v := Tests.unpack
  have hq : Continuous (fun g=>(v g).q) := by simp only [v,Tests.unpack];fun_prop
  have hb : Continuous (fun g=>(v g).d) := by simp only [v,Tests.unpack];fun_prop
  have hg : Continuous (fun g=>(v g).g) := by simp only [v,Tests.unpack];fun_prop
  have hd : Continuous (fun g=>(v g).B^2+4*(1-(v g).q)*(v g).C) := by simp only [v,Tests.unpack];fun_prop
  have he : ∀ᶠ g in 𝓝 f,(v g).d<0 ∨ ((v f).B<0 ∧ (v g).d*(Tests.shift g).2<(1+2*(v g).q)*(v g).g) := by
    rcases h.2.2 with hh|⟨hm,hh⟩
    · exact ((hb.tendsto f).eventually (Iio_mem_nhds hh)).mono (fun _ h=>.inl h)
    have hu : Continuous (fun g=>(v g).d*(Tests.shift g).2) := by unfold Tests.shift;fun_prop
    have hv : Continuous (fun g=>(1+2*(v g).q)*(v g).g) := by fun_prop
    exact (hu.continuousAt.eventually_lt hv.continuousAt hh).mono (fun _ h=>.inr ⟨hm,h⟩)
  filter_upwards [(hq.tendsto f).eventually (Ioo_mem_nhds h.1.lo h.1.hi),
    (hg.tendsto f).eventually (Ioi_mem_nhds h.1.offset),
    (hd.tendsto f).eventually (Iio_mem_nhds h.1.gap),he] with g hq hg hd he hh
  have hk : (v g).B=(v f).B := hh
  exact ⟨⟨hq.1,hq.2,hd,hg⟩,hk.le.trans h.2.1,by rwa [←hk] at he⟩

theorem Cold.barrier (hc : Cold (Tests.unpack f) (Tests.shift f)) (h : Normal f)
    (hs : SimpleZeros f) (hi : ¬badInfinity f) (ht : tr f 0<0)
    (hf : Node.Focus (jac f 0)) : Wheel.Safe f 0 := by
  have hd : 0<det f 0 := by rw [Node.Focus,trace_jac,determinant_jac] at hf;linarith only [hf,sq_nonneg (tr f 0)]
  have hr : Wheel.Rotor f := by
    refine ⟨h.zero,fun u hu=>pos_of_mul_pos_right (hf.sign hu) ?_⟩
    simpa [jac] using h.pole.le
  have ha : ∀ᶠ g in 𝓝 f,tr g 0<0 := by
    have hu : Continuous (fun g : Coeff=>tr g 0) := by unfold tr;fun_prop
    exact hu.continuousAt.eventually_lt_const ht
  have he := (Wheel.bias_limit f 1).eventually (ha.and (hc.near.and (Wheel.nearby (leading_of_good_infinity hi) hs hd)))
  simp only [one_mul] at he
  obtain ⟨d,hd',ht',hc',hh,hv⟩ := (eventually_mem_nhdsWithin.and he).exists
  intro K hK _
  obtain ⟨G,hG,_,hm⟩ := (hK.guard hr hd).inner_orbit hd' ht' hv hh
  have v := h.biased d
  have k := v.push
  have hz := k.forward 0
  have h₁ := (k.eigenvalues 0).1
  simp only [act_zero,zero_add,v.zero] at hz h₁
  apply (hc' rfl).forbid hz v.pole (h₁.trans_lt ht')
  have he : k.conjugacy.map 0=Tests.shift (Wheel.bias f d) := by change act _ 0+_= _;rw [act_zero,zero_add]
  have hm' := FourCycles.Conjugacy.surrounds_map k.conjugacy.map hm
  rw [he] at hm'
  exact carries_iff.mpr ⟨_,k.conjugacy.periodic hG,hm'⟩
end Chambers.Fence.Crowd
