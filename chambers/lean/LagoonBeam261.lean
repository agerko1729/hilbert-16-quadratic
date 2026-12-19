import LagoonScreen261

/-! A secant arc preserving the horizontal index has a
    perfect-square projective comparison form. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
variable (c:Sec)
def P:=1+2*c.q
def κ:=Glide.K c.model
def T:=(c.P*c.r+c.β)/c.r
def z':= -1/(c.P*c.m)
def l':=(c.α+c.d*c.z')/c.P
def b':= -2*c.α*c.z'+(1+c.q)*c.l'
def h':=1+c.z'*(c.A-1+c.q*c.idx)+c.α*(c.q*c.l'-2*c.b')
def steer:Plane:=(c.b',c.h'/3)
def strength:=c.A+c.d*c.b'
theorem key:c.κ=c.d*c.α-c.P*c.idx:=by unfold κ Glide.K model Base.a Base.b A B P;ring
theorem trace:c.d=c.α*c.T:=by unfold d T P;ring
variable {c}
theorem Live.spin (h:c.Live) (hp:c.P≠0):c.z'*(c.d*c.α-c.κ)=1+c.α^2:=by
  rw [key];unfold z' idx;field_simp [h.nm];ring
theorem Live.square (h:c.Live) (hp:c.P≠0) (p:Plane):
    Hold.form c.model c.steer p=c.strength*(Hold.axis c.α p)^2:=by
  change c.A*p.1^2+ -(c.C+c.d)*p.1*p.2+c.B*p.2^2+(c.d*p.1-c.κ*p.2)*(c.b'*p.1+c.h'/3*p.2)=_
  rw [key]
  unfold strength Hold.axis C h' b' l' z' B A idx
  field_simp [h.nm];unfold P;ring
theorem Live.pass (h:c.Live) (hp:c.P≠0) (hs:0<c.strength):Hold.Pass c.model c.steer c.α:=by
  refine ⟨fun p=>?_,fun p hn=>?_⟩
  · rw [h.square hp];exact mul_nonneg hs.le (sq_nonneg _)
  rw [h.square hp];exact mul_pos hs (sq_pos_of_ne_zero hn)
theorem Live.gain (h:c.Live) (hp:c.P≠0):Hold.gain c.model c.steer=c.strength*(1+3*c.α^2):=by
  have he:=h.square hp (0,1)
  change c.A+c.d*c.b'+3*(c.B-c.κ*(c.h'/3))=_
  change c.A*0^2+ -(c.C+c.d)*0*1+c.B*1^2+(c.d*0-c.κ*1)*(c.b'*0+c.h'/3*1)=c.strength*(c.α*1-0)^2 at he
  unfold strength at *;linear_combination 3*he
theorem Live.go (h:c.Live) (hp:c.P≠0):
    c.strength=1+c.m+c.α^2*(2+c.m-c.T+2*c.T/(c.P*c.m)+(1+c.q)*c.T/c.P*(1-c.T/(c.P*c.m))):=by
  unfold strength A idx b' l' z'
  rw [trace];field_simp [h.nm];ring
end Lagoon.Sec
namespace Sheet.Site
open Lagoon (Sec)
variable {a:Sheet} {r i:ℝ} (h:a.Site r i)
include h
theorem root_prod:a.Δ=a.q*(1-r)*(i-1)*(a.w-1):=by
  rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold Δ <;>ring
theorem ratio:(a.arm r).α^2=(1-r)/(a.q*(i-1)*(a.w-1)):=by
  have he:=h.good.pos.ne'
  rw [root_prod h] at he
  have ht:=sub_ne_zero.mpr h.rates.2.2.2.2.2.symm
  change ((1-r)/a.ω)^2=_
  rw [div_pow,h.good.sqω,h.root_prod]
  field_simp
theorem strength:(a.arm r).strength=((a.P*i+a.B)*(a.P*a.w+a.B))/(r*(i-1)*(a.w-1)*a.P^2):=by
  have he:=h.good.pos.ne'
  rw [root_prod h,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at he
  obtain ⟨⟨⟨hq,hm⟩,hi⟩,hw⟩:=he
  have hp:=h.good.leading.ne'
  have hr:=h.rates.1.ne'
  rw [h.live.go hp,h.ratio]
  change 1+(1-r)/r+(1-r)/(a.q*(i-1)*(a.w-1))*(2+(1-r)/r-(a.P*r+a.B)/r+
    2*((a.P*r+a.B)/r)/(a.P*((1-r)/r))+(1+a.q)*((a.P*r+a.B)/r)/a.P*(1-((a.P*r+a.B)/r)/(a.P*((1-r)/r))))=_
  field_simp
  rw [h.coefs.1];unfold P;ring
theorem strong (ht:0≤a.atTrace r 0):0<(a.arm r).strength:=by
  rw [h.strength]
  have hw:=sub_pos.mpr (h.pos.2.2.trans h.good.sorted.2.1)
  have hp:=h.good.leading
  have hk:=a.highW h.good h.pos
  rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · have hv: a.P*a.v+a.B≤0:=by
      rw [atTrace,add_zero] at ht
      exact nonpos_of_mul_nonneg_right ht (sub_neg.mpr h.pos.2.2)
    have hu:a.P*a.u+a.B<0:=by linarith only [hv,mul_lt_mul_of_pos_left h.good.sorted.1 hp]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hu hk)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.rates.1 (sub_neg.mpr h.pos.2.1)) hw) (sq_pos_of_pos hp))
  have hu:0≤a.P*a.u+a.B:=by
    rw [atTrace,add_zero] at ht
    exact nonneg_of_mul_nonneg_right ht (sub_pos.mpr h.pos.2.1)
  have hv:0<a.P*a.v+a.B:=by linarith only [hu,mul_lt_mul_of_pos_left h.good.sorted.1 hp]
  exact div_pos (mul_pos hv hk) (mul_pos (mul_pos (mul_pos h.rates.1 (sub_pos.mpr h.pos.2.2)) hw) (sq_pos_of_pos hp))
end Sheet.Site
end Chambers.Sct.Inlet
