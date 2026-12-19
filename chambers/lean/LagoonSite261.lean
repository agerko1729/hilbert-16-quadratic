import LagoonSpin261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable {c:Sec}
set_option maxHeartbeats 1600000 in
theorem Live.first (h:c.Live):c.model.first=c.m^2*(1+c.α^2)/c.ω*
    ((1+2*c.q+c.β)*((c.q+c.β+c.last-1)/c.ω^2+c.q)-(1+2*c.q)):=by
  have hr:=h.1.ne'
  have hw:=h.2.2.ne'
  have hn:=sub_ne_zero.mpr h.2.1.symm
  simp only [Base.first,SecWeak.ell,model,Base.a,Base.b,Base.d,Base.h,Sec.last,C,A,B,d,idx,α,m]
  field_simp;ring
end Lagoon.Sec
namespace Sheet
open Lagoon (Sec swirl)
variable {a:Sheet} {r i:ℝ}
structure Site (a:Sheet) (r i:ℝ):Prop where
  good:a.Valid
  pos:a.Inner
  side:(r=a.v ∧ i=a.u ∧ 0<a.σ 0) ∨ (r=a.u ∧ i=a.v ∧ a.σ 0<0)
namespace Site
variable (h:a.Site r i)
include h
theorem rates:0<r ∧ 0 < i ∧ r<a.w ∧ i<a.w ∧ r≠i ∧ r≠1:=by
  rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact ⟨one_pos.trans h.pos.2.2,h.pos.1,h.good.sorted.2.1,h.good.sorted.2.2,h.good.sorted.1.ne',h.good.one.2.1⟩
  exact ⟨h.pos.1,one_pos.trans h.pos.2.2,h.good.sorted.2.2,h.good.sorted.2.1,h.good.sorted.1.ne,h.good.one.1⟩
theorem poles:a.poles={1,r,i,a.w}:=by
  rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · ext; simp [Sheet.poles,or_left_comm]
  rfl
theorem coefs:a.B=1+a.q-a.q*(r+i+a.w) ∧ a.C=a.q*r*i*a.w:=by
  rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold B C <;> constructor <;> ring
theorem live:(a.arm r).Live:=h.good.arm h.rates.1 h.rates.2.2.2.2.2
theorem rect:(a.arm r).rect=a.F 0:=h.good.rect h.rates.1 h.rates.2.2.2.2.2 (by simp [h.poles])
theorem push:Pushes (a.arm r).mat 0 (a.ω • (a.arm r).model.W) (a.F 0):=h.rect ▸ h.live.push
theorem sec:(a.arm r).model.first=(a.arm r).m^2*(1+(a.arm r).α^2)/a.ω*a.sign:=by
  have hc:=congrFun h.rect 5
  change (a.arm r).last=a.C at hc
  rw [h.live.first,hc]
  change _*((a.P+a.B)*((a.q+a.B+a.C-1)/a.ω^2+a.q)-a.P)=_
  rw [h.good.sum_val,h.good.sqω,mul_div_cancel_left₀ _ h.good.pos.ne'];rfl
theorem sign:(a.arm r).model.first<0 ↔ a.sign<0:=by
  rw [h.sec]
  have hm:=h.live.nm;have hn:=h.good.frequency
  have he:0<(a.arm r).m^2*(1+(a.arm r).α^2)/a.ω:=by positivity
  exact ⟨fun hh=>neg_of_mul_neg_right hh he.le,mul_neg_of_pos_of_neg he⟩
theorem determinant:det (a.F 0) (point r)<0:=by
  have hm:=a.det_at (x:=r) (by simp [h.poles]) h.rates.1.ne' 0
  have hp:a.slope r<0:=by
    have he:a.slope r=(r-1)*(r-i)*(r-a.w):=by
      rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold slope <;>ring
    rw [he]
    refine mul_neg_of_pos_of_neg ?_ (sub_neg.mpr h.rates.2.2.1)
    rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact mul_pos (sub_pos.mpr h.pos.2.2) (sub_pos.mpr h.good.sorted.1)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h.pos.2.1) (sub_neg.mpr h.good.sorted.1)
  exact neg_of_mul_neg_left (hm.trans_lt (mul_neg_of_pos_of_neg h.good.1.1 hp)) h.rates.1.le
theorem index:0<(a.arm r).model.a:=by
  have ht:=(h.push.eigenvalues (1,0)).2
  rw [add_zero,h.live.peg,smul_det,Base.W,(SecWeak.other ..).2.2] at ht
  exact neg_neg_iff_pos.mp (neg_of_mul_neg_right (ht.symm.trans_lt h.determinant) (sq_nonneg _))
end Site
end Sheet
end Chambers.Sct.Inlet
