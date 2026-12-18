import SctBendAngle261
import SctJetSeam261

/-! The passive and strict parts of the
    simultaneous-collision parameter domain. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Bend
abbrev Knob := Plane
namespace Knob
variable (x : Knob)
def t:=x.1
def V:=x.2
def A:= -x.t*(x.t^2-1-x.V)/2
def D:= -(3*x.t^2+1+x.V)/(2*x.t)
def η:= (1+x.A/(x.D*x.t^2))/2
def m : Data:= ⟨x.A,x.D,x.V,x.η⟩
def z:=x.m.angular x.t
def P:=x.m.sec x.z
def area := 1≤x.t ∧ 1≤2*x.V ∧ 1+x.V≤x.t^2 ∧ 0≤x.m.τ
def interior := 1<x.t ∧ 1<2*x.V ∧ 1+x.V<x.t^2 ∧ 0<x.m.τ

theorem pair (ht : x.t≠0) : x.m.pairZero x.t := by
  unfold Data.pairZero Data.value Data.slope Data.M m A D
  constructor <;>field_simp <;>ring

variable {x}
theorem area.common (h : x.area) : 1<x.t ∧ 1<2*x.V ∧ x.A≤0 ∧ x.D< -x.t := by
  obtain ⟨ha,hb,hc,hd⟩:=h
  have ht:=(zero_lt_one.trans_le ha)
  have he : 1<x.t:=by nlinarith only [ha,hb,hc]
  have hu : x.A≤0:=by
    unfold A;linarith only [mul_nonneg ht.le (sub_nonneg.mpr hc)]
  have hv : x.D< -x.t:=by
    apply (div_lt_iff₀ (mul_pos two_pos ht)).mpr
    linarith only [hb,sq_nonneg x.t]
  refine ⟨he,hb.lt_of_ne ?_,hu,hv⟩
  intro e
  have he : x.V=1/2:=by linarith only [e]
  change 0≤(1-x.V)*x.D+(1-2*x.V)*x.A at hd
  rw [he] at hd;linarith only [hd,hv,ht]

theorem area.factors (h : x.area) : 0<x.m.r ∧ x.m.Basic ∧ x.m.r<x.t := by
  obtain ⟨ht,hv,ha,hd⟩:=h.common
  have hn : x.A+x.D<0:=by linarith only [ha,hd,ht]
  have hm : 0<x.m.r:=div_pos_of_neg_of_neg (by change -x.V<0;linarith only [hv]) hn
  have he : x.m.Basic:=⟨hn,ha.trans_lt hm⟩
  refine ⟨hm,he,?_⟩
  apply (div_lt_iff_of_neg hn).mpr
  change x.t*(x.A+x.D)< -x.V
  linarith only [h.2.2.1,mul_lt_mul_of_pos_left hd (zero_lt_one.trans ht),
    mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans ht).le ha]

theorem area.layout (h : x.area) :
    0<x.z ∧ 1<x.P.a ∧ 0≤x.P.d ∧ x.P.d<x.P.h ∧ x.P.cubic x.P.z=0 ∧ x.P.k=x.P.w := by
  obtain ⟨ht,hv,ha,hd⟩:=h.common
  obtain ⟨hr,hB,hu⟩:=h.factors
  have he:=hB.v
  change x.V= -x.m.r*(x.A+x.D) at he
  have hm : 0<x.m.V+x.m.A*(x.m.A+x.m.D):=add_pos_of_pos_of_nonneg (by change 0<x.V;linarith only [hv])
    (mul_nonneg_of_nonpos_of_nonpos ha hB.1.le)
  refine ⟨div_pos (by have:=zero_lt_one.trans ht;positivity) (sub_pos.mpr hu),?_,?_,?_,
    (hB.both hu).mpr (x.pair (zero_lt_one.trans ht).ne')⟩
  · change 1< -(x.A+x.D)*x.m.c
    have he : x.m.c*(x.m.r-x.A)=1:=hB.value
    linarith only [he,mul_lt_mul_of_pos_left (show x.m.r< -x.D by linarith only [hu,hd]) hB.pos]
  · exact nonneg_of_mul_nonneg_left (hB.trace_id.symm ▸ h.2.2.2) hm
  change x.m.c*(x.V-1-x.A*x.m.r)<2*(-(x.A+x.D)*x.m.c)*x.m.r
  have hk : 0<1-x.D*x.m.r:=by linarith only [mul_neg_of_neg_of_pos (show x.D<0 by linarith only [ht,hd]) hr]
  linarith only [congrArg (x.m.c*·) he,mul_pos hB.pos hk]

theorem area.seam (h : x.area) : Cut.seam x.P := by
  apply Cut.at_seam (zero_lt_one.trans h.layout.2.1) _ h.layout.2.2.2.2.1
  change (2*x.m.a*x.m.r)^2=4*x.m.a*(x.m.a*x.m.r^2);ring

theorem area.far (h : x.area) (ha : 1+x.V<x.t^2) : Cut.Far x.P x.m.r := by
  obtain ⟨hz,hh,hd,hd',hc,hw⟩:=h.layout
  obtain ⟨hr,hB,h₁⟩:=h.factors
  have he:=hB.loaded x.z
  have hn : 0<Cut.reach x.P x.m.r:=he.1.symm ▸ mul_pos hB.pos (by positivity)
  refine ⟨hh,rfl,rfl,hd,hd',hr,?_,hn⟩
  have hv : Cut.bend x.P x.m.r<0:=he.2.2.1.trans_lt (show x.A<0 by
    unfold A;linarith only [mul_pos (zero_lt_one.trans h.common.1) (sub_pos.mpr ha)])
  linarith only [(div_lt_iff₀ hn).mp hv]

theorem area.enough (h : x.area) (ha : 1+x.V=x.t^2) : Cut.Large x.P x.m.r := by
  obtain ⟨hz,hh,hd,hd',hc,hw⟩:=h.layout
  obtain ⟨hr,hB,h₁⟩:=h.factors
  have he:=hB.loaded x.z
  have hn : 0<Cut.reach x.P x.m.r:=he.1.symm ▸ mul_pos hB.pos (by positivity)
  refine ⟨zero_lt_one.trans hh,rfl,rfl,hd,hr,?_⟩
  have hv : Cut.bend x.P x.m.r=0:=he.2.2.1.trans (show x.A=0 by unfold A;rw [←ha];ring)
  linarith only [(div_eq_iff hn.ne').mp hv]

theorem area.weight (h : x.area) : x.m.η∈Ioo (0:ℝ) 1 := by
  obtain ⟨ht,hv,ha,hd⟩:=h.common
  have hn : x.D*x.t^2<0:=mul_neg_of_neg_of_pos (by linarith only [ht,hd]) (pow_pos (zero_lt_one.trans ht) _)
  have he : x.D*x.t^2<x.A:=by
    have hi:=(x.pair (zero_lt_one.trans ht).ne').1
    change -x.t^3-x.D*x.t^2-(1+x.V)*x.t+x.A=0 at hi
    linarith only [hi,pow_pos (zero_lt_one.trans ht) 3,mul_pos (show 0<1+x.V by linarith only [hv]) (zero_lt_one.trans ht)]
  have hl:=div_nonneg_of_nonpos ha hn.le
  have hu : x.A/(x.D*x.t^2)<1:=(div_lt_iff_of_neg hn).mpr (by simpa using he)
  change 0<(1+x.A/(x.D*x.t^2))/2 ∧ (1+x.A/(x.D*x.t^2))/2<1
  constructor <;>linarith only [hl,hu]
end Knob
end Chambers.Sct.Bend