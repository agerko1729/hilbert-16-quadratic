import SctBendTangent261

/-! Compact descent domain on the simultaneous
    wall. The weak focus coefficient cannot reach
    zero when both coefficients decrease. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend.Knob
variable (x : Knob)
def box : Set Knob:=Icc 1 x.t ×ˢ Icc (1/2) x.V
def seats := x.box∩{u | 1+u.V≤u.t^2}∩{u | 0≤u.m.τ}
def reaches (f : Coeff) := x.seats∩{u | u.m.ratio≤x.m.ratio}∩{u | Cut.adheres u.P f}

variable {x y : Knob} {f : Coeff}
theorem seats_iff : y∈x.seats ↔ y.area ∧ y.t≤x.t ∧ y.V≤x.V := by
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
    exact ⟨⟨ha.1,by change 1≤2*y.2;linarith only [hb.1],hc,hd⟩,ha.2,hb.2⟩
  rintro ⟨⟨ha,hb,hc,hd⟩,he,hf⟩
  exact ⟨⟨⟨⟨ha,he⟩,⟨by change 1/2≤y.V;linarith only [hb],hf⟩⟩,hc⟩,hd⟩

theorem closed_seats : IsClosed x.seats := by
  let S:=x.box∩{u:Knob|1+u.V≤u.t^2}
  have hs : IsClosed S := (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le (continuous_const.add cV) (ct.pow 2))
  have hc : ContinuousOn (fun u:Knob=>u.m.τ) S := by
    intro u hu; exact (u.cτ (zero_lt_one.trans_le hu.1.1.1).ne').continuousWithinAt
  exact hc.preimage_isClosed_of_isClosed hs isClosed_Ici

theorem area.Dneg (h : x.area) : x.D<0 :=
  h.common.2.2.2.trans (neg_neg_of_pos (zero_lt_one.trans h.common.1))

theorem compact_reaches : IsCompact (x.reaches f) := by
  have hr : ContinuousOn (fun u:Knob=>u.m.ratio) x.seats := by
    intro u hu
    have hv:=(seats_iff.mp hu).1
    exact (cA.continuousAt.div (u.cD (zero_lt_one.trans hv.common.1).ne') hv.Dneg.ne).continuousWithinAt
  let S:=x.seats∩{u:Knob|u.m.ratio≤x.m.ratio}
  have hS : IsClosed S:=hr.preimage_isClosed_of_isClosed closed_seats isClosed_Iic
  have hP : ContinuousOn P S:=fun u hu=>(seats_iff.mp hu.1).1.smooth.continuousAt.continuousWithinAt
  have hc : IsClosed (x.reaches f):=hP.preimage_isClosed_of_isClosed hS isClosed_closure
  exact ((show IsCompact x.box from isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hc
    (fun _ h=>h.1.1.1.1)

theorem area.amp (h : y.area) (hx : x.area) (hf : 0<x.m.amp)
    (hV : y.V≤x.V) (hu : y.m.ratio≤x.m.ratio) : 0<y.m.amp := by
  rw [Data.Basic.amp_id (m:=y.m) h.Dneg.ne]
  rw [Data.Basic.amp_id (m:=x.m) hx.Dneg.ne] at hf
  have he:=pos_of_mul_pos_right hf (neg_pos.mpr hx.Dneg).le
  apply mul_pos (neg_pos.mpr h.Dneg)
  change 0<1+y.V-(2*y.V-1)*y.m.ratio
  change 0<1+x.V-(2*x.V-1)*x.m.ratio at he
  have hg:=mul_le_mul_of_nonneg_left hu (sub_pos.mpr h.common.2.1).le
  rcases le_total (2*x.m.ratio) 1 with ht|ht
  · linarith only [hg,mul_le_mul_of_nonneg_left ht (sub_pos.mpr h.common.2.1).le]
  linarith only [hg,he,mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr ht)]

theorem area.trace (h : x.area) : 0<x.m.V+x.m.A*(x.m.A+x.m.D) :=
  add_pos_of_pos_of_nonneg (by change 0<x.V;linarith only [h.2.1])
    (mul_nonneg_of_nonpos_of_nonpos h.common.2.2.1 h.factors.2.1.1.le)
theorem area.stop (h : x.area) (hc : Cut.adheres x.P f) :
    Base.negativeAccess f ∨ x.interior := by
  obtain ⟨hz,_,_,_,hp,hw⟩:=h.layout
  rcases h.2.2.1.eq_or_lt with ha|ha
  · exact .inl (hc.large (h.enough ha) hp hw hz)
  rcases h.2.2.2.eq_or_lt with hb|hb
  · have hd : x.P.d=0:=(mul_eq_zero.mp (h.factors.2.1.trace_id.trans hb.symm)).resolve_right h.trace.ne'
    exact .inl (hc.resonance (h.far ha) hp hz hd)
  exact .inr ⟨h.common.1,h.common.2.1,ha,hb⟩
end Chambers.Sct.Bend.Knob