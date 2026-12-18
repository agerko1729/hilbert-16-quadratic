import SctWeakPressure261

/-! At zero trace the residue pressure has the sign
    of the first weak-focus coefficient. The formula
    uses the middle angular root of the secant chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine
open FourCycles (Params)
variable (P : Base)
def index := P.w/P.k
def cx := -P.z*(1+P.z^2+P.k)/P.k
def cy := 1+P.z^2
def mixedBack := (P.d-(1+2*P.index)*P.z)/P.k
def flux := (P.a-1+P.index*P.z^2)/P.k^2
def lag := (P.d-(1+2*P.index)*P.z)*P.cy/((1+2*P.index)*(P.cy+P.k)*P.z)
def model := project (P.prepared 0)

variable {P}
namespace Valid
variable (v : P.Valid)
include v
theorem index_pos : 0<P.index := div_pos v.width v.slope
theorem index_lt : P.index<1 := (div_lt_one v.slope).mpr v.middle
theorem coefs (t : ℝ) (ht : |t|<P.stop 0) :
    let c := project (P.prepared t)
    c.q=P.index ∧ c.B=P.mixedBack+t ∧ c.C=P.flux := by
  obtain ⟨h₁,h₂,h₃⟩ := (v.backFace ht).coefs
  refine ⟨h₁,h₂.trans ?_,h₃.trans ?_⟩
  · change ((P.d-2*P.z+t*P.k)*P.k+P.z*(P.k-2*P.w))/P.k^2=P.mixedBack+t
    unfold mixedBack index;field_simp [v.slope.ne'];ring
  change (P.w*P.z^2-(P.d-2*P.z+t*P.k)*P.z*P.k+(1+t*P.z)*P.k^2)/P.k^3=P.flux
  unfold flux index;field_simp [v.slope.ne'];unfold k;ring

theorem spec : P.model.q=P.index ∧ P.model.B=P.mixedBack ∧ P.model.C=P.flux := by
  simpa only [add_zero,model] using v.coefs 0 (by rw [abs_zero];exact v.size 0)

theorem offset (t : ℝ) : Chart.offset (P.prepared t)=(P.cx,P.cy) := by
  refine Prod.ext ?_ rfl
  change -P.z-(1+P.z^2)*P.z/P.k=P.cx
  unfold cx;field_simp [v.slope.ne'];ring

theorem centered : Center P.model (P.cx,P.cy) := by
  have hc := v.face (t:=0) le_rfl
  have hp := (v.shears 0).comp hc.pushes
  rw [act_zero,zero_add,P.start,v.offset] at hp
  have he := hp.eigenvalues 0
  rw [act_zero,zero_add,W,(SecWeak.origin ..).2.1,(SecWeak.origin ..).2.2] at he
  have hh := hp.forward 0
  simp only [act_zero,zero_add,W,(SecWeak.origin ..).1] at hh
  refine ⟨?_,?_,?_,show 0<1+P.z^2 by positivity⟩
  · rw [model,←hc.spec,field_eval];exact hh
  · rw [model,←hc.spec,field_trace];exact he.1
  rw [model,←hc.spec,field_det];exact he.2

theorem delay (w : P.model.Roots) : w.params.A=P.lag := by
  obtain ⟨hy,hx⟩ := v.centered.root w
  change P.cy=w.r at hy
  change P.cx= -P.model.B*w.s/(1+2*P.model.q) at hx
  rw [v.spec.1,v.spec.2.1] at hx
  have hi := v.index_pos;have hk := v.slope;have hz:=v.pos
  have hY : 0<P.cy := by unfold cy;positivity
  have hs:=w.hs
  change w.r/w.s=P.lag
  rw [←hy]
  unfold lag
  unfold cx mixedBack at hx
  field_simp at hx ⊢
  unfold cy
  linarith only [hx]

theorem shifted :
    shiftScore P.index P.flux P.cx P.cy P.lag * (P.k*P.z*(1+2*P.index)*(P.k+P.cy))=
    P.cy*P.first := by
  have hi := v.index_pos;have hk:=v.slope;have hz:=v.pos
  have hY : 0<P.cy := by unfold cy;positivity
  have hW : P.w=P.index*P.k := (div_mul_cancel₀ _ hk.ne').symm
  have hA : P.a=1+P.k-P.d*P.z+2*P.z^2 := by unfold k;ring
  have hB : P.b=P.index*P.k+P.d*P.z-P.z^2 := by rw [←hW];unfold Base.w;ring
  have hH : P.h=P.d+P.z*((1-P.index)*P.k-(P.d-2*P.z)*P.z) := by
    have hv := v.zero;unfold cubic at hv;rw [hA,hB] at hv
    linear_combination hv
  unfold shiftScore flux lag cx first SecWeak.ell
  rw [hA,hB,hH]
  field_simp
  unfold cy
  ring

theorem pressure_neg (w : P.model.Roots) (h : P.first<0) : pressure w.params<0 := by
  have hv := v.centered.weight (v.face le_rfl).positive w
  have hi := v.index_pos;have hk:=v.slope;have hz:=v.pos
  have hY : 0<P.cy := by unfold cy;positivity
  have hs := neg_of_mul_neg_left (v.shifted.trans_lt (mul_neg_of_pos_of_neg hY h)) (by positivity)
  have ha : 0<w.params.A := div_pos w.hr w.hs
  have ht : shiftScore P.model.q P.model.C P.cx P.cy w.params.A<0 := by
    rw [v.spec.1,v.spec.2.2,v.delay w];exact hs
  have hb := hv.trans_lt (mul_neg_of_pos_of_neg ha ht)
  by_contra! hh
  have hm : 0<1-P.model.q := sub_pos.mpr ((v.face le_rfl).positive.small)
  exact hb.not_ge (by positivity)

end Valid
end Chambers.Sct.Base
