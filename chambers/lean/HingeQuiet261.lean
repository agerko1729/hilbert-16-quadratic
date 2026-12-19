import HingeKeep261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
def Quiet (f:Coeff):=∀ᶠg in 𝓝 f,Land g → 0<tr g 0 → ¬Down g 0
theorem nodal (h:Corners.Room f 0) (ht:0<tr f 0) (hh:4*det f 0≤tr f 0^2):Quiet f:=by
  have hn:¬Node.Focus (jac f 0):=by rwa [Node.Focus,trace_jac,determinant_jac,not_lt]
  have hu:f∈U:=((h.source ht).node hn).nonfocal.regular_nonpositive h.inf h.simple (by rw [h.low];norm_num)
  have ha:(sizes f 0).2=0:=by
    apply encard_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    exact fun hw=>hn (Wheel.Wash.focus (occupied_good hw))
  have hc:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) f:=by fun_prop
  filter_upwards [hc.eventually (Capture.mark_constant hu h.zero)] with g hg hl ht hv
  obtain ⟨x,hx,_⟩:=hv.hit hl.axis.zero
  have he: (Ascend.hits (field g) 0).encard≤(sizes g 0).2:=(hl.guide ht).bound
  rw [hg hl.axis.zero,ha] at he
  exact (encard_pos.mpr ⟨_,hx⟩).not_ge he
def summit (f:Coeff):=(rangeF f-tr f 0)/rate f 0 (vec f 1) 0
theorem rise (h:Land f) (hd:0≤d):0<rate f 0 (vec f k) d:=gain h.direct hd (vec_ne h.axis k)
theorem summit_pos (h:Land f):0<summit f:=div_pos (sub_pos.mpr (sizesF h).2.2) (rise h le_rfl)
theorem top_tr (h:Land f):tr (leg f 1 0 (summit f)) 0=rangeF f:=by
  rw [leg,tr_eq,summit,div_mul_cancel₀ _ (rise h le_rfl).ne']
  ring
theorem upper (h:Land f) (ht:0≤tr f 0) (hu:t∈Ico 0 (summit f)):Land (leg f 1 0 t):=by
  apply still h isPreconnected_Ico ⟨le_rfl,summit_pos h⟩ (by norm_num) _ hu
  intro u hu
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hu.1 (signs h).2.le,?_,?_⟩
  · rw [leg,tr_eq];exact add_nonneg ht (mul_nonneg hu.1 (rise h le_rfl).le)
  rw [←top_tr h,leg,leg,tr_eq,tr_eq]
  linarith only [mul_lt_mul_of_pos_right hu.2 (rise h (k:=(1:ℝ)) (d:=0) le_rfl)]
theorem end_quiet (h:Land f):Quiet (leg f 1 0 (summit f)):=by
  let g:=leg f 1 0 (summit f)
  have hj:det g 0=det f 0:=det_flat ..
  have hr:Corners.Room g 0:=⟨(degree _ _ le_rfl _).trans h.low,persists h.axis.zero _ _ _,h.room.det.trans_eq hj.symm⟩
  exact nodal hr ((sizesF h).1.trans_eq (top_tr h).symm) (by rw [hj,show tr g 0=rangeF f from top_tr h,(sizesF h).2.1])
theorem lower_stop (h:Land f):∃T∈Ioo 0 (summit f),Quiet (leg f 1 0 T):=by
  have hc:Continuous (leg f 1 0):=leg_cont continuous_const 1 continuous_const continuous_id
  have he:∀ᶠt in 𝓝 (summit f),Quiet (leg f 1 0 t):=
    (hc.tendsto _).eventually (eventually_eventually_nhds.mpr (end_quiet h))
  obtain ⟨t,ht,hk⟩:=((he.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (summit_pos h))).exists
  exact ⟨_,hk,ht⟩

end Chambers.Hinge
