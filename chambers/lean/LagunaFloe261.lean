import LagunaFrozen261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable (X:Bar)
def splitSh:Sheet:=((X.q,X.pole X.m),(X.pole X.n,X.r))
def white:Prop:=X.Clearance ∧ -X.z*X.n<1-X.r
def floe:Prop:=X.n<X.m ∧ X.m<0
def bank:Prop:=X.n≤X.m ∧ X.m≤0
def proper:Prop:=X.white ∧ X.floe
def bright (f:Coeff):=X.proper ∧ X.splitSh.Ice ∧ X.splitSh.aimed f
def spark (f:Coeff):=∃ᶠ Y in 𝓝 X,Y.bright f
theorem closed_spark (f:Coeff):IsClosed {X:Bar|X.spark f}:=by
  have he:{X:Bar|X.spark f}=closure {X:Bar|X.bright f}:=by ext;exact mem_closure_iff_frequently.symm
  rw [he];exact isClosed_closure
variable {X}
theorem white.near (h:X.white):∀ᶠ Y in 𝓝 X,Y.white:=
  h.1.near.and ((cz.neg.mul cn).continuousAt.eventually_lt (continuous_const.sub cr).continuousAt h.2)
theorem proper.cs (h:X.proper):ContinuousAt splitSh X:=by
  have hm:=mul_ne_zero h.1.1.z.ne' h.2.2.ne
  have hn:=mul_ne_zero h.1.1.z.ne' (h.2.1.trans h.2.2).ne
  have hr:=sub_ne_zero.mpr h.1.1.low.ne'
  unfold splitSh q pole;fun_prop
theorem proper.side (h:X.proper):X.splitSh.Side:=by
  have hp:=sub_pos.mpr h.1.1.low
  have hm:=h.2.2
  have hn:=h.2.1.trans hm
  have hz:=h.1.1.z
  have hq:X.q∈Ioo 0 1:=⟨div_pos (mul_pos_of_neg_of_neg hm hn) hp,(div_lt_one hp).mpr h.1.1.excess⟩
  have he:X.pole X.n<0:=by
    have hh:(1-X.r)/(X.z*X.n)< -1:=(div_lt_iff_of_neg (mul_neg_of_pos_of_neg hz hn)).mpr (by linarith only [h.1.2])
    unfold pole;linarith only [hh]
  have hv:X.pole X.m<X.pole X.n:=by
    have hh:0< -X.n:=neg_pos.mpr hn
    have hu:0< -X.m:=neg_pos.mpr hm
    have hk:(1-X.r)/(X.z*(-X.n))<(1-X.r)/(X.z*(-X.m)):=by gcongr;exact h.2.1
    unfold pole;rw [mul_neg,mul_neg,_root_.div_neg,_root_.div_neg] at hk;linarith only [hk]
  have hi:X.splitSh.Stair:=⟨hv,he,h.1.1.r,h.1.1.low⟩
  exact ⟨hi.valid hq,hi.2⟩
theorem proper.tilt (h:X.proper):X.splitSh.helm.α=X.z:=by
  have hq:=h.side.ratio
  change X.splitSh.helm.α^2=(1-X.r)/(X.q*(X.pole X.m-1)*(X.pole X.n-1)) at hq
  have hp:=sub_pos.mpr h.1.1.low;have hm:=h.2.2;have hy:=h.2.1.trans hm;have hz:=h.1.1.z
  simp only [q,M,pole,add_sub_cancel_left] at hq
  field_simp [hm.ne,hy.ne] at hq
  nlinarith only [hq,h.side.z,hz]
theorem proper.field (h:X.proper):X.base=X.splitSh.helm.model:=by
  have hp:=sub_pos.mpr h.1.1.low;have hm:=h.2.2;have hy:=h.2.1.trans hm;have hz:=h.1.1.z;have hr:=h.1.1.r
  apply model h.side.live h.tilt rfl _ (div_mul_cancel₀ _ hp.ne')
  change X.splitSh.helm.α*((1+2*X.q)*X.r+X.splitSh.B)/X.r=X.D
  rw [h.tilt,D,h.side.coefs.1]
  change X.z*((1+2*X.q)*X.r+(1+X.q-X.q*(X.r+X.pole X.m+X.pole X.n)))/X.r=_
  unfold q M pole;field_simp [hm.ne,hy.ne];ring
theorem proper.free (h:X.proper):X.splitSh.Ice ↔ Cut.FreeWall X.base:=by
  rw [h.field]
  constructor
  · intro he;exact (h.side.free he.2.1).mpr he.2.2
  intro he;have hs:=h.side.sign.mp he.2
  exact ⟨h.side,hs,(h.side.free hs).mp he⟩
end Lagoon.Bar
end Chambers.Sct.Inlet
