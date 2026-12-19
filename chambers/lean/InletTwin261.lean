import InletSide261
import SpokeAhead261
import BinestRoll261

/-! Secant coordinates on the sheet with the lower
    saddle active. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable (a:Sheet)
def spread:=a.w-a.u*a.v
def half:=(a.w-1)/(2*a.w)
def skew (t:ℝ):=a.u*a.v+a.σ t
def incline (t:ℝ):= -a.σ t/a.spread
def twin (t:ℝ):Twin.Pair:={
  g:=a.q*a.half*a.spread
  v:=a.w*a.half
  ρ:=1-(1-a.u)*(a.v-1)/(a.half*a.spread)
  μ:=a.incline t
  β:=a.half*(a.w+a.skew t)+a.q*a.half*a.spread
  c:=a.half*(a.skew t+a.q*a.σ t) }
def axes (t:ℝ):Matrix2:=((a.half*a.w,a.half),(a.half*a.skew t,a.half))
def bias (t s:ℝ):=(s-t)/(a.w-a.skew t)
def slide (t s:ℝ):Coeff:=![0,1+t-a.skew t*a.bias t s,-1-t-a.Δ+a.skew t*a.w*a.bias t s,a.q,a.B+t,a.C,
  0,1-a.bias t s,a.w*a.bias t s-1,0,1,0]
def Seat (t:ℝ):=a.Valid ∧ a.Inner ∧ 0≤t ∧ a.σ t<0
theorem skew_eq (t:ℝ):a.skew t=1+t-a.q*(1-a.u)*(a.v-1):=by unfold skew σ B;ring
theorem base_slide (t:ℝ):a.slide t t=a.F t:=by simp [slide,bias,F]
theorem motion (t s:ℝ) (p:Plane):vel (a.slide t s) p=vel (a.F t) p+
    (a.bias t s*(a.w*p.2-p.1)) • (a.skew t,1):=by ext<;>simp [slide,F,vel,hom]<;>ring
theorem splits (p:Plane):(vel (a.slide t s) p).1-a.skew t*(vel (a.slide t s) p).2=a.drift p*a.wall p:=by
  rw [motion];have h:=a.flow_wall t p
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one]
  unfold side at h;unfold skew;linear_combination h
namespace Seat
variable {a} (h:a.Seat t)
include h
theorem hi:1<a.w:=h.2.1.2.2.trans h.1.2.2.1
theorem hp:0<a.half:=div_pos (sub_pos.mpr h.hi) (mul_pos two_pos (one_pos.trans h.hi))
theorem width:0<a.spread:=by
  unfold spread
  linarith only [h.1.2.2.1,mul_pos (sub_pos.mpr h.2.1.2.1) (one_pos.trans h.2.1.2.2)]
theorem span:a.skew t<a.w:=by
  have he:=h.width
  unfold skew spread at *;linarith only [he,h.2.2.2]
theorem direct:0<determinant (a.axes t):=by
  unfold determinant wedge axes
  linarith only [mul_pos (sq_pos_of_pos h.hp) (sub_pos.mpr h.span)]
theorem twice:2*a.half*a.w=a.w-1:=by unfold half;field_simp [(one_pos.trans h.hi).ne']
theorem inc:0<(a.twin t).μ:=div_pos (neg_pos.mpr h.2.2.2) h.width
theorem term:a.incline t*a.spread= -a.σ t:=div_mul_cancel₀ _ h.width.ne'
theorem shape:a.half*a.spread*(1-(a.twin t).ρ)=(1-a.u)*(a.v-1):=by
  dsimp [twin];field_simp [h.hp.ne',h.width.ne'];ring
theorem good:(a.twin t).Good:=by
  have hξ:=mul_pos h.hp h.width
  have hc:=mul_pos (sub_pos.mpr h.2.1.2.1) (sub_pos.mpr h.2.1.2.2)
  have hm:(a.twin t).ρ<1:=sub_pos.mp (pos_of_mul_pos_right (hc.trans_eq h.shape.symm) hξ.le)
  have he:a.w*(2*a.half*a.spread-(1-a.u)*(a.v-1))=(a.w-a.u)*(a.w-a.v):=by
    unfold spread;linear_combination (a.w-a.u*a.v)*h.twice
  have hd:=pos_of_mul_pos_right ((mul_pos (sub_pos.mpr h.1.sorted.2.2) (sub_pos.mpr h.1.sorted.2.1)).trans_eq he.symm)
    (one_pos.trans h.hi).le
  have hn:0<1+(a.twin t).ρ:=pos_of_mul_pos_right (by linarith only [hd,h.shape]) hξ.le
  exact ⟨mul_pos (mul_pos h.1.1.1 h.hp) h.width,mul_pos (one_pos.trans h.hi) h.hp,
    by linarith only [mul_pos (sub_pos.mpr hm) hn]⟩
theorem cross:0<(a.twin t).cross:=by
  have hp:=h.term
  have he:(a.twin t).cross=a.half*a.u*a.v*(1+(a.twin t).μ)^2:=by
    unfold Twin.Pair.cross twin skew spread at *
    linear_combination a.half*(1+a.q+a.incline t)*hp
  rw [he];exact mul_pos (mul_pos (mul_pos h.hp h.2.1.1) (one_pos.trans h.2.1.2.2)) (pow_pos (add_pos one_pos h.inc) _)
theorem favourite:(a.twin t).Favourable:=by
  have hD:a.q*(1-a.u)<1:=by linarith only [h.1.1.2,mul_pos h.1.1.1 h.2.1.1]
  have he:0<a.w+a.skew t:=by
    rw [skew_eq];linarith only [h.2.2.1,h.1.sorted.2.1,mul_lt_mul_of_pos_right hD (sub_pos.mpr h.2.1.2.2)]
  exact .inr ⟨h.inc,(add_pos (mul_pos h.hp he) h.good.1).le⟩
end Seat
end Sheet
end Chambers.Sct.Inlet
