import LagoonTrade261

/-! The angular index at the last root detects the loss of
    the inactive equilibrium through infinity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
variable (X:Keel)
def rayD (l:ℝ):=X.d*l-X.κ
def rad (l:ℝ):=l^2-X.d*l+X.B
def der (l:ℝ):=3*l^2-2*X.d*l+3*X.B-X.κ
def cost (l:ℝ):=X.rad l/X.rayD l
def widthP:=X.κ-3*X.B+X.d*X.z-X.z^2
def arena:=(X.d-X.z)^2+4*X.widthP
def γ:=(X.d-X.z+Real.sqrt X.arena)/2
def η:=(X.d-X.z-Real.sqrt X.arena)/2
def credit:=(X.cost X.γ)^2
theorem degree (x:ℝ):X.der x=X.rayD x+3*X.rad x:=by unfold der rayD rad;ring
theorem cubic (x:ℝ):X.base.cubic x=x^3-X.d*x^2+(3*X.B-X.κ)*x+X.C:=by
  unfold base Base.cubic Base.a Base.b Base.h Base.d A;ring
theorem factors (x:ℝ):X.base.cubic x=(x-X.z)*(x^2-(X.d-X.z)*x-X.widthP):=by
  rw [cubic];unfold widthP C;ring
theorem total:X.z+X.η+X.γ=X.d:=by unfold η γ;ring
theorem pair (he:0≤X.arena):X.γ*X.η= -X.widthP:=by
  have ht:=Real.sq_sqrt he
  unfold γ η arena at *;linear_combination -ht/4
theorem linear (he:0≤X.arena) (x:ℝ):X.base.cubic x=(x-X.z)*(x-X.η)*(x-X.γ):=by
  rw [factors,←X.total,←neg_eq_iff_eq_neg.mpr (X.pair he)];ring
theorem middle (he:0≤X.arena):X.der X.z=(X.z-X.η)*(X.z-X.γ):=by
  have hv:=X.pair he
  unfold widthP at hv
  unfold der;linear_combination X.z*X.total-hv
theorem biggest (he:0≤X.arena):X.der X.γ=(X.γ-X.η)*(X.γ-X.z):=by
  have hv:=X.pair he
  unfold widthP at hv
  unfold der;linear_combination (2*X.γ-X.z)*X.total-hv
@[fun_prop] theorem carena:Continuous arena:=by unfold arena widthP;fun_prop
@[fun_prop] theorem cg:Continuous γ:=by unfold γ;fun_prop
variable {X}
namespace Sound
variable (h:X.Sound)
include h
theorem radial:X.rad X.z= -X.Q*X.L:=by unfold rad;linarith only [h.B_eq]
theorem ray:X.rayD X.z=(1+2*X.Q)*X.L:=by unfold rayD;linarith only [h.K_eq]
theorem delta:X.der X.z=(1-X.Q)*X.L:=by rw [degree,h.radial,h.ray];ring
theorem mantle:X.widthP=X.width:=by unfold widthP width A;linarith only [h.B_eq]
end Sound
namespace North
variable (h:X.North)
include h
theorem disc:0<X.arena:=by rw [arena,h.sound.mantle];linarith only [h.width,sq_nonneg (X.d-X.z)]
theorem far:0<X.γ:=by unfold γ;linarith only [h.d,h.hz,Real.sqrt_nonneg X.arena]
theorem middle_neg:X.η<0:=by
  have he:=X.pair h.disc.le
  rw [h.sound.mantle] at he
  exact neg_of_mul_neg_right (he.trans_lt (neg_neg_of_pos h.width)) h.far.le
theorem dz:0<X.der X.z:=h.sound.delta.symm ▸ mul_pos (sub_pos.mpr h.q.2) h.hL
theorem dg:0<X.der X.γ:=(X.biggest h.disc.le).symm ▸ mul_pos (sub_pos.mpr (h.middle_neg.trans h.far)) (sub_pos.mpr (h.hz.trans h.far))
theorem front:X.z<X.η:=by
  exact sub_neg.mp (neg_of_mul_pos_left (X.middle h.disc.le ▸ h.dz) (sub_nonpos.mpr (h.hz.trans h.far).le))
theorem ray:0<X.rayD X.γ:=sub_pos.mpr (h.hk.trans (mul_pos h.d h.far))
theorem gray:0<X.rayD X.z:=by rw [h.sound.ray];have:=h.q.1;exact mul_pos (by positivity) h.hL
theorem ccredit:ContinuousAt credit X:=by
  have hn:=h.ray.ne'
  unfold credit cost rad rayD at *;fun_prop
theorem gamma:X.base.cubic X.γ=0:=by rw [X.linear h.disc.le,sub_self,mul_zero]
theorem escape (he:X.i=0):X.credit=0:=by
  let v:=X.z-X.L/X.z
  have ha:X.L>X.z^2:=by
    have hx:=h.width
    rw [Keel.width,h.at_zero he] at hx
    exact sub_pos.mp (pos_of_mul_pos_right (by linarith only [hx] : 0<X.Q*(X.L-X.z^2)) h.q.1.le)
  have hv:0<v:=sub_pos.mpr ((div_lt_iff_of_neg h.hz).mpr (by linarith only [ha]))
  have hd:X.d*X.z=(2+X.Q)*X.z^2-X.L:=by rw [L,h.at_zero he];ring
  have hp:X.rad v=0:=by
    unfold rad v;rw [h.sound.B_eq]
    field_simp [h.sound.z]
    linear_combination X.L*hd
  have ht:X.C=(X.A-1)*v:=by rw [h.sound.C_eq,Keel.width,h.at_zero he];unfold v;field_simp [h.sound.z];ring
  have hh:X.base.cubic v=0:=by rw [X.cubic,ht];unfold A rad at *;linear_combination v*hp
  rw [X.linear h.disc.le] at hh
  have hj: v=X.γ:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (sub_pos.mpr (h.hz.trans hv)).ne' (sub_pos.mpr (h.middle_neg.trans hv)).ne'))
  rw [credit,cost,←hj,hp,zero_div,zero_pow (by norm_num)]
end North
theorem Valid.credit (h:X.Valid true):0<X.credit:=by
  have hp:=h.north
  apply sq_pos_of_ne_zero (div_ne_zero _ hp.ray.ne')
  intro he
  have hh:=hp.gamma
  rw [X.cubic] at hh
  have hv:LeadingRegular X.base.W:=h.base_eq ▸ h.2.1.harbor.hl
  apply hv (X.γ,1) (by simp)
  unfold rad at he
  ext <;>simp [hom,base,Base.W,SecWeak.S,Base.a,Base.b,Base.h,Base.d,A]
  · linear_combination hh-X.γ*he
  linarith only [he]
end Lagoon.Keel
end Chambers.Sct.Inlet
