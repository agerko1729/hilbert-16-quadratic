import SctSmallPeg261
import SctFamily261

/-! A constant-mass secant path decreases the excess of
    the saddle parameter a over the threshold 3b+6.
    Its rates are -2, 1, -4, 3 in (a,b,h,d). -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open SecWeak.Contact (Variation)
variable (P : Base)

def excess := (P.a-3*P.b-6)/5
def stripe (t : ℝ) : Base := (((P.a-2*t,P.b+t),(P.h-4*t,P.d+3*t)),P.z)
def change : Variation := ⟨P.mass,fun t=>P.b+t,fun t=>P.d+3*t,fun t=>P.h-4*t,
  by fun_prop,by fun_prop,by fun_prop⟩

theorem stripe_zero : P.stripe 0=P := by simp [stripe,a,b,h,d,z]
theorem stripe_cont : Continuous P.stripe := by unfold stripe;fun_prop
theorem stripe_mass (t : ℝ) : (P.stripe t).mass=P.mass := by unfold mass stripe a b;ring
theorem change_A (t : ℝ) : P.change.A t=(P.stripe t).a := by
  change 1+(P.a+2*P.b-1)-2*(P.b+t)=P.a-2*t;ring

def affordable := 6*P.d+38*P.excess<5*P.h

variable {P} {t : ℝ}
theorem Valid.budget (v : P.Valid) (hd : 0≤P.d) (ha : 3*P.b+6≤P.a) (hk : P.k<3*P.w) :
    P.affordable := by
  have hu : 0≤P.excess := by unfold excess;linarith only [ha]
  have hp : 0<1+P.excess := by positivity
  have hz : 1+P.excess<P.z^2 := by
    unfold k w at hk
    unfold excess;linarith only [hk,mul_nonneg hd v.pos.le]
  have hx : 25*P.excess^2≤4*(1+P.excess)^3 := by
    linarith only [mul_nonneg (sq_nonneg (2-P.excess)) (show 0≤4*P.excess+1 by positivity),sq_nonneg P.excess]
  have hz' : 5*P.excess<2*P.z*(1+P.excess) := by
    apply (sq_lt_sq₀ (by positivity) (by have:=v.pos;positivity)).mp
    linarith only [hx,mul_lt_mul_of_pos_right hz (sq_pos_of_pos hp)]
  have he := v.zero
  have hm:=v.middle
  unfold cubic at he
  unfold w k at hm
  have hY : 10*P.z*(1+P.excess)+4*P.d < 3*P.h := by
    unfold excess
    linarith only [he,mul_lt_mul_of_pos_right hm v.pos,mul_pos v.pos v.gap.bpos,
      mul_le_mul_of_nonneg_left (show 1≤P.z^2 by linarith only [hz,hu]) hd]
  unfold affordable
  linarith only [hd,hu,hY,hz']

theorem affordable.arrive (h : P.affordable) (hd : 0≤P.d) (ht : t∈Icc 0 P.excess) :
    0≤(P.stripe t).d ∧ 6*(P.stripe t).d < 5*(P.stripe t).h ∧ 3*(P.stripe t).b+6≤(P.stripe t).a := by
  change 0≤P.d+3*t ∧ 6*(P.d+3*t)<5*(P.h-4*t) ∧ 3*(P.b+t)+6≤P.a-2*t
  unfold affordable excess at h
  have he:=ht.2;unfold excess at he
  exact ⟨by linarith only [hd,ht.1],by linarith only [he,h],by linarith only [he]⟩

theorem affordable.behaves (h : P.affordable) (v : P.Valid) (hd : 0≤P.d) (ht : t∈Icc 0 P.excess) :
    let Q := P.stripe t
    SecWeak.Gap Q.a Q.b Q.h ∧ Q.first<0 ∧ Q.d<Q.h := by
  let Q:=P.stripe t
  obtain ⟨h₁,h₂,h₃⟩ := h.arrive hd ht
  have hb : 0<Q.b := add_pos_of_pos_of_nonneg v.gap.bpos ht.1
  have ha : 0<Q.a := by linarith only [h₃,hb]
  have hh : Q.d<Q.h := by linarith only [h₁,h₂]
  have hs : P.a*P.b≤Q.a*Q.b := by
    change P.a*P.b≤(P.a-2*t)*(P.b+t)
    have hv : 0≤P.a-2*t-2*P.b := by
      change 3*(P.b+t)+6≤P.a-2*t at h₃
      linarith only [h₃,ht.1,v.gap.bpos]
    linarith only [mul_nonneg ht.1 hv]
  have hk : Q.h≤P.h := by change P.h-4*t≤P.h;linarith only [ht.1]
  have hg : Q.h^2<4*Q.a*Q.b := by
    linarith only [v.gap.2,hs,pow_le_pow_left₀ (h₁.trans hh.le) hk 2]
  refine ⟨⟨ha,hg⟩,?_,hh⟩
  have hm : 0<Q.a+2*Q.b-1 := by linarith only [hb,h₃]
  change SecWeak.ell Q.a Q.b Q.h Q.d<0
  unfold SecWeak.ell
  linarith only [mul_lt_mul_of_pos_right h₂ hm,mul_le_mul_of_nonneg_right h₃ h₁]

end Chambers.Sct.Base
