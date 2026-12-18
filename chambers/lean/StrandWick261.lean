import StrandPower261

/-! The normal velocity is strictly negative
    everywhere on the graph up to its roof. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
namespace Wing
variable {r q C A e j H y k T J N : ℝ}
def loss (r q:ℝ):=min (r-q) (1/4)
def big (C:ℝ):=3*C+8
def rest (C N:ℝ):=big C*N+3*N+N^2

theorem large {C q N r:ℝ} (hq:q<r):∃ J:ℝ,1≤J ∧ rest C N<loss r q*J^2:=by
  have hl : 0<loss r q:=lt_min (sub_pos.mpr hq) (by norm_num)
  obtain ⟨J,h₁,h₂⟩:=((eventually_gt_atTop (1:ℝ)).and (eventually_gt_atTop (rest C N/loss r q))).exists
  refine ⟨J,h₁.le,?_⟩
  have hh : J≤J^2:=by nlinarith
  exact ((div_lt_iff₀ hl).mp h₂).trans_le (by nlinarith only [mul_le_mul_of_nonneg_left hh hl.le])

structure Ready (C q r N J H:ℝ):Prop where
  pos:0<C
  right:0<q
  between:q<r
  small:r<1/3
  one:1≤J
  enough:rest C N<loss r q*J^2
  up:2<N
  high:N<H
  either:∀ y>0,∀ D:ℝ,1/4≤D → J*H≤K r H y ∨ J*H≤D/y

namespace Ready
variable (h:Ready C q r N J H)
include h
theorem lev : N < H^2:=by nlinarith only [h.high,h.up]
theorem hpos : 0<H:=by linarith only [h.high,h.up]
theorem gain (hh:J*H≤k ∨ J*H≤T):rest C N*H^2 < (r-q)*k^2+T^2/4:=by
  have h₀ : 0≤loss r q:=le_min (sub_nonneg.mpr h.between.le) (by norm_num)
  have h₁:0≤J*H:=mul_nonneg (by linarith only [h.one]) h.hpos.le
  have h₂:(J*H)^2≤k^2+T^2:=by
    rcases hh with hh|hh
    · exact (pow_le_pow_left₀ h₁ hh 2).trans (le_add_of_nonneg_right (sq_nonneg T))
    exact (pow_le_pow_left₀ h₁ hh 2).trans (le_add_of_nonneg_left (sq_nonneg k))
  have h₃:=mul_lt_mul_of_pos_right h.enough (sq_pos_of_pos h.hpos)
  have h₄:=mul_le_mul_of_nonneg_right (show loss r q≤r-q from min_le_left ..) (sq_nonneg k)
  have h₅:=mul_le_mul_of_nonneg_right (show loss r q≤1/4 from min_le_right ..) (sq_nonneg T)
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_left h₂ h₀]
theorem normal (ha:1<A) (hA:A≤N) (he:e= -big C*H^2)
    (hj:j≤big C*N*H^2+N) (hy:0<y) (hy':y≤H^2) (hk:0<k) (hk':k≤H^2/2)
    (ht:0<T) (ht':y*T≤N) (hh:J*H≤k ∨ J*H≤T) :
    let x:=k-y-T
    q*x^2+(1-A+y)*x+C*y^2+e*y+j-(r*k-y+T)*(x+2*T)<0:=by
  have hq:=h.right
  have hr:=h.right.trans h.between
  have hq' := h.between.trans h.small
  have hu:e+(2+r-2*q)*k+(C+q-2)*y+(A-1)≤0:=by
    have hf:=mul_le_mul_of_nonneg_right (show 2+r-2*q≤3 by linarith only [h.small,hq]) hk.le
    have hg:=mul_le_mul_of_nonneg_right (show C+q-2≤C by linarith only [hq']) hy.le
    rw [he,big]
    linarith only [hf,hg,hk',hA,h.lev,sq_nonneg H,
      mul_nonneg h.pos.le (sq_nonneg H),mul_le_mul_of_nonneg_left hy' h.pos.le]
  have hb:(1-A-(2*q+r+1)*T)*k≤0:=by
    apply mul_nonpos_of_nonpos_of_nonneg _ hk.le
    exact sub_nonpos.mpr ((sub_neg.mpr ha).le.trans (by positivity))
  have ht₀:(q-1)*T^2+(A-1)*T≤N^2-T^2/4:=by
    nlinarith only [sq_nonneg (N-T/2),mul_nonneg (by linarith only [hq']:0≤1/2-q) (sq_nonneg T),
      mul_le_mul_of_nonneg_right (show A-1≤N by linarith only [hA]) ht.le]
  have hd:(2*q+1)*y*T≤2*N:=by
    linarith only [ht',mul_le_mul_of_nonneg_right (show 2*q+1≤2 by linarith only [hq']) (mul_pos hy ht).le]
  have hp:3*N+N^2≤(3*N+N^2)*H^2:=by
    have hN:=h.up
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hN,h.lev])
  have hl:=h.gain hh
  unfold rest at hl
  dsimp only
  linarith only [hl,hp,hd,ht₀,hb,hj,mul_nonpos_of_nonpos_of_nonneg hu hy.le]
end Ready
end Wing
end Chambers.Sct.Jump.Wire