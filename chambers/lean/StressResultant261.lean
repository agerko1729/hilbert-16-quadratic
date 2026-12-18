import StressSecure261
/-! Positivity of the trace resultant on the weak
repelling side, without any return hypotheses. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias lamp cone Lit)
variable (P : SecPair.Base)
def gap := 4*P.u-P.x^2
def root := P.r^2-P.x*P.r+P.u
def mid := P.x/2
def L := lamp P P.r
def J := bias P^2+P.x*P.d*bias P+P.u*P.d^2
def D := P.a*bias P^2+(P.d-P.r*P.u)*P.d*bias P+P.v*P.d^2
def M := (1/2-P.u)*bias P+(1-P.a)/2
theorem gap_eq : gap P=4*root P-(2*P.r-P.x)^2 := by unfold gap root;ring
theorem identity : bias P=P.u+3*W₀ P-2*P.x*P.r := by unfold bias W₀ a SecWeak.A;ring
theorem bias_eq : bias P=2-P.u+W₀ P-2*landing P := by rw [identity];unfold W₀ landing;ring
theorem first_eq : P.first=(P.u+landing P)*P.d-P.r*P.u*bias P := by rw [first_product,identity]
theorem D_first : D P=P.a*bias P^2+(bias P-1)*P.d^2+P.d*P.first := by
  rw [first_eq];unfold D landing;rw [Inject.vval];ring
theorem D_eq : D P=P.a*bias P^2+P.u*P.x*P.d*bias P+P.d^2*M P := by
  unfold D M bias d;ring
structure Box (P : SecPair.Base) : Prop where
  up : 0≤P.a
  width : 0≤W₀ P
  angle : 0≤gap P
  seat : 0≤landing P
  trace : P.d≤0
  other : P.r≤0
  first : 0≤P.first
  hot : 0<bias P
  top : bias P<3

structure Panel (P : SecPair.Base) : Prop extends Lobe P where
  side : P.r<0
  seat : 0<landing P
  trace : P.d<0
  first : 0<P.first
variable {P}
theorem quarter_panel (h : Quarter P) : Panel (twin P) :=
  ⟨h.toLobe.twin,neg_neg_of_pos h.real,by rw [twin_seat];exact h.seat,by rw [twin_d];exact neg_neg_of_pos h.trace,
    by rw [twin_first];exact neg_pos.mpr h.sign⟩
theorem Panel.box (h : Panel P) : Box P := by
  have hu := h.toLobe.up
  have ht : 0<bias P := by
    by_contra! hn
    have hh:=h.first
    rw [first_eq] at hh
    linarith only [hh,mul_neg_of_pos_of_neg (add_pos hu h.seat) h.trace,
      mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos h.side hu).le hn]
  refine ⟨h.peg.le,h.toLobe.wp.le,(sub_pos.mpr h.definite).le,h.seat.le,h.trace.le,h.side.le,h.first.le,ht,?_⟩
  rw [bias_eq];unfold W₀;linarith only [h.peg,h.seat,hu]

namespace Box
variable (h : Box P)
include h
theorem low : 0≤P.u := by have ht:=h.angle;unfold gap at ht;linarith only [ht,sq_nonneg P.x]
theorem high : P.u≤1 := by have ht:=h.width;unfold W₀ at ht;linarith only [ht,h.up]
theorem xi_range : P.x∈Icc (-2:ℝ) 2 := by
  have ht:=h.angle
  unfold gap at ht;constructor <;> nlinarith only [ht,h.high]
theorem I_pos : 0<L P := add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos h.trace h.other) h.hot

theorem other_neg (hs : P.d<0 ∨ 0<P.first) : P.r<0 := by
  refine h.other.lt_of_ne ?_
  intro he
  have hh:=h.first
  have ho:=h.trace
  have he' : P.first=(P.u+landing P)*P.d := by rw [first_eq,he];ring
  rcases hs with hs|hs
  · have hv:=h.angle;unfold gap at hv
    have hj : P.x<0:=by unfold d at hs;linarith only [hs,he]
    have hu : 0<P.u:=by linarith only [hv,sq_pos_of_ne_zero hj.ne]
    rw [he'] at hh
    exact (mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg hu h.seat) hs).not_ge hh
  rw [he'] at hs
  exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos (add_nonneg h.low h.seat) h.trace)

theorem wall_right (hs : P.r<0) (ha : 0<P.a) (hw : gap P=0 ∨ W₀ P=0 ∨ landing P=0) : 0<P.x := by
  by_contra! hn
  have h₀:=mul_nonneg_of_nonpos_of_nonpos hn h.other
  have hp:=h.low
  have hv : 0<(1+P.u)*P.a-2*P.u*W₀ P+P.x^2 := by
    obtain he|he|he:=hw
    · have hh : W₀ P≤1:=by unfold W₀;linarith only [ha,hp]
      unfold gap at he
      linarith only [he,hp,mul_pos (add_pos_of_pos_of_nonneg one_pos hp) ha,mul_le_mul_of_nonneg_left hh hp]
    · rw [he,mul_zero,sub_zero];positivity
    unfold landing at he;linarith only [ha,he,h₀]
  have hh:=h.first
  rw [first_formula] at hh
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hs hv)
    (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))).not_ge hh

theorem peg_wall (hr : P.r<0) (ha : gap P=0) : 0<P.a := by
  rcases h.up.eq_or_lt with he|he
  swap;exact he
  exfalso
  have hs:=h.seat;unfold landing at hs
  have hx := nonpos_of_mul_nonneg_left (show 0≤P.x*P.r by linarith only [he,hs]) hr
  have hv : P.x<0 := by
    refine hx.lt_of_ne ?_
    intro hv
    have hu : P.u=0:=by unfold gap at ha;rw [hv] at ha;linarith only [ha]
    have hh:=h.top
    rw [identity,W₀,←he,hv,hu] at hh
    linarith only [hh]
  have hu:=h.low
  have hh:=h.first
  rw [first_formula,coef,←he] at hh
  unfold gap at ha
  have ha' : 0≤(1+P.u)*0-2*P.u*(1-0-P.u)+P.x^2:=by nlinarith only [ha,hu,sq_nonneg P.u]
  have ht : 0<(1+2*P.u)*P.r^2+P.u+0:=by have hh:=sq_pos_of_ne_zero hr.ne;positivity
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hr.le ha')
    (mul_neg_of_neg_of_pos hv ht)).not_ge hh

theorem angular (hr : P.r<0) (ha : gap P=0) : P.r<mid P ∧ 0<lamp P (mid P) := by
  have hx:=h.wall_right hr (h.peg_wall hr ha) (.inl ha)
  unfold mid lamp
  rw [identity]
  unfold d gap at *
  constructor
  · linarith only [hr,hx]
  linarith only [sq_pos_of_pos hx,h.width,ha,mul_neg_of_pos_of_neg hx hr]

theorem root_pos (hr : P.r<0) : 0<root P := by
  rcases h.angle.eq_or_lt with ha|ha
  · have hx:=(h.angular hr ha.symm).1
    unfold mid at hx
    linarith only [ha,gap_eq P,sq_pos_of_ne_zero (show 2*P.r-P.x<0 by linarith only [hx]).ne]
  linarith only [ha,gap_eq P,sq_nonneg (2*P.r-P.x)]

theorem J_pos (hd : P.d<0) : 0<J P := by
  have he : J P=lamp P (mid P)^2+P.d^2*gap P/4:=by unfold J lamp mid gap;ring
  rw [he]
  rcases h.angle.eq_or_lt with ha|ha
  · rw [←ha,mul_zero,zero_div,add_zero]
    exact sq_pos_of_pos (h.angular (h.other_neg (.inl hd)) ha.symm).2
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (mul_pos (sq_pos_of_ne_zero hd.ne) ha) (by norm_num))

theorem M_nonneg : 0≤M P := by
  rcases le_total P.u (1/2) with hu|hu
  · have hw:=h.width;unfold W₀ at hw
    unfold M;linarith only [hw,h.low,mul_nonneg (sub_nonneg.mpr hu) h.hot.le]
  rw [show M P=(1-P.u)^2+(1-P.u)*W₀ P+2*(P.u-1/2)*landing P by
    unfold M;rw [bias_eq];unfold W₀;ring]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h.high) h.width))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) h.seat)

theorem D_pos (ha : 0<P.a) : 0<D P := by
  rw [D_eq]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg (sq_nonneg _) h.M_nonneg)
  have ht:=h.hot
  have hu:=h.low
  rcases le_or_gt P.x 0 with hx|hx
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_pos ht))
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) h.trace) ht.le)
  have hr : P.r<0 := by have hv:=h.trace;unfold d at hv;linarith only [hx,hv]
  have hs : P.u<bias P:=by rw [identity];linarith only [mul_neg_of_pos_of_neg hx hr,h.width]
  have hp : 0≤P.x*P.d+P.a:=by have he:=h.seat;unfold landing d at *;linarith only [he,sq_nonneg P.x]
  linarith only [mul_pos (mul_pos ha (sub_pos.mpr hs)) ht,mul_nonneg (mul_nonneg hu hp) ht.le]
end Box
end Chambers.Fence.Crowd.Stress
