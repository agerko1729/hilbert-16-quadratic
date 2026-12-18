import StressRates261
import StressWalk261
/-! Outward directions for a bare weak repeller.
The unperturbed square is tangent to the radial wall
and points inwards on the angular wall. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable {P : SecPair.Base} {t : ℝ}

theorem Box.positive_D (h : Box P) (hf : 0<P.first) : 0<D P := by
  rcases h.up.eq_or_lt with ha|ha
  swap;exact h.D_pos ha
  have hs:=h.seat
  have hr:=h.other_neg (.inr hf)
  unfold landing at hs
  have hx:=nonpos_of_mul_nonneg_left (show 0≤P.x*P.r by linarith only [ha,hs]) hr
  have hd : P.d<0 := add_neg_of_nonpos_of_neg hx hr
  rw [D_eq,←ha,zero_mul,zero_add]
  rcases hx.lt_or_eq with hx|hx
  · have hu : 0<P.u:=by
      have ht:=h.angle;unfold gap at ht;linarith only [ht,sq_pos_of_ne_zero hx.ne]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hu hx) hd) h.hot)
      (mul_nonneg (sq_nonneg _) h.M_nonneg)
  have hu : P.u<1 := by
    refine h.high.lt_of_ne ?_;intro hu
    rw [first_formula,coef,←ha,hx,hu] at hf
    linarith only [hf]
  have hM : 0<M P := by
    rw [show M P=2*(1-P.u)^2 by unfold M;rw [identity,W₀,hx,←ha];ring]
    exact mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hu))
  rw [hx,mul_zero,zero_mul,zero_mul,zero_add]
  exact mul_pos (sq_pos_of_ne_zero hd.ne) hM

def force (P : SecPair.Base) (t : ℝ) := D P/(L P^2+t*P.d^2)
def stride (P : SecPair.Base) (t : ℝ) :=
  prescribe P (-2*P.r*force P t) ((P.r^2+t)*force P t)
theorem Box.foot (h : Box P) (ht : 0≤t) : 0<L P^2+t*P.d^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos h.I_pos) (mul_nonneg ht (sq_nonneg _))
theorem Box.force_pos (h : Box P) (hf : 0<P.first) (ht : 0≤t) : 0<force P t :=
  div_pos (h.positive_D hf) (h.foot ht)
theorem Box.out_step (h : Box P) (ht : 0≤t) :
    lead P (stride P t)=force P t ∧ mix P (stride P t)=-2*P.r*force P t ∧
    tail P (stride P t)=(P.r^2+t)*force P t := by
  apply prescribed _ _ _ _ h.hot.ne'
  have he:=div_mul_cancel₀ (D P) (h.foot ht).ne'
  change force P t*(L P^2+t*P.d^2)=D P at he
  unfold L Bench.lamp at he
  linear_combination he
theorem Box.strict (h : Box P) (hf : 0<P.first) (ht : 0<t) : pos P (stride P t) := by
  obtain ⟨ha,hb,hc⟩:=h.out_step ht.le
  intro z hz
  rw [ha,hb,hc,show force P t*z.1^2+-2*P.r*force P t*z.1*z.2+(P.r^2+t)*force P t*z.2^2=
     force P t*((z.1-P.r*z.2)^2+t*z.2^2) by ring]
  apply mul_pos (h.force_pos hf ht.le)
  by_cases he : z.2=0
  · have hv : z.1≠0:=fun hu=>hz (Prod.ext hu he)
    simpa [he] using sq_pos_of_ne_zero hv
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (sq_pos_of_ne_zero he))
theorem Box.fwd (h : Box P) (hf : 0<P.first) (ht : 0≤t) : 0<f' P (stride P t) := by
  obtain ⟨ha,_,hc⟩:=h.out_step ht
  rw [f',ha,hc]
  have hp:=h.force_pos hf ht;positivity
theorem Box.at_square (h : Box P) (z : ℝ) :
    sample P (stride P 0) z=force P 0*(z-P.r)^2 := by
  obtain ⟨ha,hb,hc⟩:=h.out_step (le_rfl : (0:ℝ)≤0)
  rw [sample,ha,hb,hc];ring

theorem Box.slope (h : Box P) (hf : 0<P.first) :
    r' P (stride P 0)=(1+P.r^2)/L P := by
  have hr := (h.root_pos (h.other_neg (.inr hf))).ne'
  have he:=movement P (stride P 0) hr
  rw [h.at_square,show (stride P 0).C=1 from rfl] at he
  rw [eq_div_iff h.I_pos.ne']
  apply mul_left_cancel₀ hr
  linear_combination he

def stretch (P : SecPair.Base) := (-P.a*P.r+P.x+2*P.r^3+2*P.r*W₀ P+2*P.r)/(L P)^2
theorem Box.radial (h : Box P) (hf : 0<P.first) : w' P (stride P 0)=W₀ P*stretch P := by
  have hl:=h.I_pos.ne'
  have ht:=h.hot.ne'
  unfold w' u';rw [h.slope hf,show (stride P 0).C=1 from rfl]
  simp only [stride,prescribe,Diff.H,force,zero_mul,add_zero,stretch]
  field_simp
  unfold W₀ D L Bench.lamp bias a SecWeak.A d;ring

theorem Box.lifts (h : Box P) (hf : 0<P.first) (ha : P.a=0) : 0<a' P (stride P 0) := by
  have hv:=(h.out_step (le_rfl : (0:ℝ)≤0)).1
  unfold lead at hv
  rw [ha,zero_mul,zero_add] at hv
  have he:=neg_of_mul_pos_right (hv.symm ▸ h.force_pos hf le_rfl) h.trace
  exact mul_pos_of_neg_of_neg (by norm_num) he
theorem Box.opens (h : Box P) (hf : 0<P.first) (hg : gap P=0) : 0<g' P (stride P 0) := by
  have hr:=h.other_neg (.inr hf)
  obtain ⟨hx,hy⟩:=h.angular hr hg
  have hn : 0<N P := mul_pos hy (sub_pos.mpr hx)
  apply pos_of_mul_pos_right (a:=N P) _ hn.le
  rw [transfer _ _ (h.root_pos hr).ne',hg,zero_mul,add_zero,h.at_square]
  exact mul_pos (by norm_num) (mul_pos (h.force_pos hf le_rfl) (sq_pos_of_pos (sub_pos.mpr hx)))
end Chambers.Fence.Crowd.Stress
