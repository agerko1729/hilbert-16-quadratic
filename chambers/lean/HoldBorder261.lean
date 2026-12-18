import HoldReach261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (m u w L cap pressure surplus R X D Box)
open Glide (K)
variable {P:Base} {r:ℝ}
def meter (P:Base):=R P (X P)
theorem reading (hd:P.d≠0) : meter P=P.a*(X P)^2-(K P+1)+P.first/P.d:=by
  rw [Glide.ell];unfold meter R X K Glide.c;field_simp;ring
theorem scale_mark (hr:P.cubic r=0):P.h=P.d-r*u P r:=by
  unfold Base.cubic at hr
  unfold u w;linear_combination hr
theorem clock (hr:P.cubic r=0) : P.first=P.d*cap P r-Rich.pressure P r*u P r:=by
  rw [Glide.ell,Rich.pressure_eq];unfold Glide.c
  rw [scale_mark hr]; unfold cap L u w K; ring
structure Shut (P:Base) (r:ℝ) : Prop where
  pos:0≤P.a
  time:0<P.d
  merit:P.first≤0
  root:P.cubic r=0
  surplus:0≤Rich.surplus P r
  width:0≤w P r
  axis:0≤L P r
  active:0≤cap P r
  amplitude:0≤Rich.pressure P r
  disc:0≤D P
  ticks:0≤meter P
theorem shut (h:Box P r):Shut P r:=⟨h.pos.le,h.time,h.merit.le,h.root,h.surplus.le,
  h.width.le,h.axis.le,h.active.le,h.amplitude.le,h.disc.le,h.ticks.le⟩
namespace Shut
variable (h:Shut P r)
include h
theorem split : K P*r≤ -P.d:=by
  have he:=h.amplitude;rw [Rich.pressure_eq] at he;linarith only [he]
theorem slope : r≠0:=fun e=>by have he:=h.split;rw [e,mul_zero] at he;linarith only [h.time,he]
theorem angle : r*X P<0 := by
  apply neg_of_mul_neg_right _ h.time.le
  rw [mul_left_comm,Rich.X_eq P h.time.ne',mul_comm]
  exact h.split.trans_lt (neg_neg_of_pos h.time)
theorem seat : 0≤u P r:=by
  have he:=h.surplus
  unfold Rich.surplus at he
  linarith only [he,sq_nonneg (m P r)]
theorem cap_eq : r^2-P.d*r≤P.a:=by have ht:=h.active;unfold cap L at ht;linarith only [ht]
theorem high : P.a≤K P+3:=by
  have hp:=h.seat
  unfold u w at hp
  unfold K;linarith only [hp,h.cap_eq]
theorem positive (hk:K P≠ -1):0<P.a:=by
  rcases h.pos.eq_or_lt with e|e
  swap;exact e
  have hx:=h.cap_eq
  rw [←e] at hx
  have hr:0<r:=by
    by_contra! he
    linarith only [hx,mul_nonpos_of_nonneg_of_nonpos h.time.le he,sq_pos_of_ne_zero h.slope]
  have hb:=h.width
  unfold w at hb
  have hj: -1≤K P:=by unfold K;linarith only [hb,hx,e]
  have he: -1<K P:=lt_of_le_of_ne hj (Ne.symm hk)
  have hd:P.d<r:=by linarith only [h.split,mul_lt_mul_of_pos_right he hr]
  linarith only [mul_lt_mul_of_pos_right hd hr,hx]
theorem contrary (ha:0<P.a) : r*m P r<0 := by
  rcases lt_or_gt_of_ne h.slope with hr|hr
  · exact mul_neg_of_neg_of_pos hr (by unfold m;linarith only [h.time,hr])
  apply mul_neg_of_pos_of_neg hr
  by_contra! he
  have ht:r≤P.d:=by unfold m at he;linarith only [he]
  have hv:=h.width
  unfold w at hv
  have hk: -1<K P:=by unfold K;linarith only [ha,hv,mul_le_mul_of_nonneg_right ht hr.le]
  linarith only [ht,h.split,mul_lt_mul_of_pos_right hk hr]
theorem rigid (ha:0<P.a) : 0<L P r+w P r := by
  rw [←Rich.derivative]
  have hn:r≠m P r:=by
    intro e
    have hh:=h.contrary ha
    rw [←e] at hh
    exact hh.not_ge (mul_self_nonneg _)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) h.surplus
theorem pressure_pos (ht:0<meter P):0<Rich.pressure P r:=by
  rcases h.amplitude.eq_or_lt with e|hp
  swap;exact hp
  have he:=Rich.jump P r h.root e.symm
  have hv:cap P r=0:=by
    rcases h.active.eq_or_lt with h₀|h₀
    · exact h₀.symm
    exact (h.merit.not_gt (he.symm ▸ mul_pos h.time h₀)).elim
  have ha:P.a=r^2-P.d*r:=by unfold cap L at hv;linarith only [hv]
  have hk:K P= -P.d/r:=(eq_div_iff h.slope).mpr (by rw [Rich.pressure_eq] at e;linarith only [e])
  have hj:meter P=0:=by
    rw [reading h.time.ne',X,hk,he,hv,ha];field_simp [h.slope,h.time.ne'];ring
  exact (ht.ne' hj).elim
end Shut
end Chambers.Sct.Hold