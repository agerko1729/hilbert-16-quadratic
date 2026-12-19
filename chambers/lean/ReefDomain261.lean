import ReefWall261
import RockSimple261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
inductive Kind where
  | low
  | left
  | right
  deriving DecidableEq
def Kind.s:Kind→ℝ
  | .low | .left => 1
  | .right => -1
def Kind.band:Kind→Set Space
  | .low => {z|T z<5*V z ∧ 0<W z}
  | .left => {z|V z≤Q z ∧ W z<0}
  | .right => {z|Q z≤V z ∧ V z<0 ∧ 0<W z}
def Domain (i:Kind):Set Space:={z| -(1/2)<Q z ∧ Q z<0 ∧ 0<W z+1+Q z-2*V z ∧ z∈i.band}
variable {z:Space} {i:Kind}
theorem Kind.unit (i:Kind):i.s^2=1:=by cases i <;> norm_num [Kind.s]
theorem Kind.nz (i:Kind):i.s≠0:=by cases i <;> norm_num [Kind.s]
namespace Domain
variable (hz:z∈Domain i)
include hz
theorem basic:0<T z ∧ V z≠0 ∧ W z≠0 ∧ 0≤(V z-Q z)*W z ∧ 0<(5*V z-T z)*W z*i.s:=by
  have ht:0<T z:=by unfold T;linarith only [hz.1]
  have hq:=hz.2.1
  have h:=hz.2.2.2
  cases i with
  | low =>
    have hv:0<V z:=by linarith only [h.1,ht]
    exact ⟨ht,hv.ne',h.2.ne',(mul_pos (sub_pos.mpr (hq.trans hv)) h.2).le,
      mul_pos (mul_pos (sub_pos.mpr h.1) h.2) one_pos⟩
  | left =>
    have hv:=h.1.trans_lt hq
    exact ⟨ht,hv.ne,h.2.ne,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.1) h.2.le,
      mul_pos (mul_pos_of_neg_of_neg (by linarith only [ht,hv]) h.2) one_pos⟩
  | right =>
    exact ⟨ht,h.2.1.ne,h.2.2.ne',mul_nonneg (sub_nonneg.mpr h.1) h.2.2.le,
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith only [ht,h.2.1]) h.2.2) neg_one_lt_zero⟩
theorem home:Home z:=⟨hz.1,hz.2.1,by rw [up];exact (basic hz).2.1,by unfold size;rw [up];exact hz.2.2.1⟩
theorem second:0<Hopf.second (G (axis z)) mark*i.s:=by
  obtain ⟨ht,hv,_,_,hg⟩:=basic hz
  have h:=home hz
  rw [h.second,div_mul_eq_mul_div,mul_assoc (T z*(5*V z-T z)),mul_assoc (T z),←mul_assoc (5*V z-T z)]
  have ha:=h.large
  exact div_pos (mul_pos ht hg) (by positivity)
theorem positive:0<rise (axis z):=by
  have h:=home hz
  have hv:0≤(Tests.chart (place (axis z))).score:=by
    rw [h.score];exact mul_nonneg (basic hz).2.2.2.1 (sq_nonneg _)
  have hn:Q z*(1+Q z)<0:=mul_neg_of_neg_of_pos hz.2.1 (by linarith only [hz.1])
  by_cases he:bend (axis z)=0
  · have ho:V z=1:=by
      unfold bend at he
      rw [up,sub_eq_zero,div_eq_iff h.branch] at he
      change T z=T z*V z at he
      exact mul_left_cancel₀ h.speed.ne' (by rw [mul_one];exact he.symm)
    unfold rise
    rw [he,up,ho]
    change 0<1-Q z-0+height (axis z)*(1-Q z)-W z*0/scale (axis z)
    simp only [sub_zero,mul_zero,zero_div]
    exact add_pos h.k (mul_pos h.large h.k)
  change 0≤(1-Q z)*T z^2*rise (axis z)+Q z*(1+Q z)*bend (axis z)^2 at hv
  have hu:=mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero he)
  exact pos_of_mul_pos_right (by linarith only [hv,hu]) (mul_nonneg (show 0≤1-Q z from h.k.le) (sq_nonneg (T z)))
end Domain
end Chambers.Rock.Reef