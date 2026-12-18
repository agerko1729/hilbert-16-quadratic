import CoveCubic261

/-! A rotation chart for the simultaneous locus.
    The coordinates are the ratio of the two linear
    damping scales and a normalized trace at the double zero. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane}
def D (b:Plane):=3*b.1/(1-2*b.1)
def X (b:Plane):=(D b-b.1*b.2)/(1-b.2)
def K (b:Plane):=b.1*b.2^2*X b
def edge (r:ℝ):=1/(1-2*r)
def L (b:Plane):=1+(2-b.2)*X b
def Q (b:Plane):=(1+b.1*b.2)/L b
def T (b:Plane):=(1+2*Q b)⁻¹
def A (b:Plane):=T b/b.1-1
def n (b:Plane):=1-b.2*T b
def C (b:Plane):=(Q b-1/X b)*T b^2/n b^2
def E (b:Plane):=2*C b*n b-Q b*A b*T b^2/n b^2-A b*C b
def J (b:Plane):=(1+Q b)*T b^2-C b*A b^2-E b*A b
def plan (b:Plane):Params:=⟨Q b,C b,A b,E b,J b⟩
def map (b:Plane):Site:=recode (plan b)
def encode (p:Params) (z:ℝ):Plane:=(rho p,chi p z)
def Square (b:Plane):=b.1∈Ioo 0 (1/5) ∧ b.2∈Ioo 0 1
def Chart (b:Plane):=Square b ∧ edge b.1<K b
namespace Square
variable (h:Square b)
include h
theorem den:0<1-2*b.1:=by linarith only [h.1.2]
theorem tall:b.1<D b:=by
  rw [D,lt_div_iff₀ h.den];linarith only [h.1.1,sq_nonneg b.1]
theorem pos:0<X b:=div_pos (sub_pos.mpr ((mul_lt_of_lt_one_right h.1.1 h.2.2).trans h.tall)) (sub_pos.mpr h.2.2)
theorem length:1+X b<L b:=by unfold L;linarith only [mul_pos h.pos (sub_pos.mpr h.2.2)]
theorem scale:0<L b:=(add_pos one_pos h.pos).trans h.length
theorem numerator:0<1+b.1*b.2:=add_pos one_pos (mul_pos h.1.1 h.2.1)
theorem qp:0<Q b:=div_pos h.numerator h.scale
theorem tp:0<T b:=inv_pos.mpr (by linarith only [h.qp])
theorem tu:T b<1:=inv_lt_one_of_one_lt₀ (by linarith only [h.qp])
theorem width:0<n b:=sub_pos.mpr ((mul_lt_of_lt_one_right h.2.1 h.tu).trans h.2.2)
theorem hi:n b<1:=sub_lt_self _ (mul_pos h.2.1 h.tp)
theorem ring_eq:X b*(1-b.2)=D b-b.1*b.2:=div_mul_cancel₀ _ (sub_pos.mpr h.2.2).ne'
theorem balance:Q b*L b=1+b.1*b.2:=div_mul_cancel₀ _ h.scale.ne'
theorem weight:(K b-edge b.1)*(1+b.1)=(Q b*X b-1)*L b*(1+b.1*b.2):=by
  rw [show (Q b*X b-1)*L b=Q b*L b*X b-L b by ring,h.balance]
  unfold K edge L X D
  have hn:0<1-b.1*2:=by linarith only [h.den]
  field_simp [h.den.ne',(sub_pos.mpr h.2.2).ne'];ring
theorem floor:edge b.1<K b ↔ 1<Q b*X b:=by
  have ht:=h.weight
  have hy:=mul_pos h.scale h.numerator
  have hx:=add_pos one_pos h.1.1
  rw [mul_assoc] at ht
  constructor
  · intro he;exact sub_pos.mp (pos_of_mul_pos_left (ht ▸ mul_pos (sub_pos.mpr he) hx) hy.le)
  intro he;exact sub_pos.mp (pos_of_mul_pos_left (ht.symm ▸ mul_pos (sub_pos.mpr he) hy) hx.le)
theorem eq_C:0<C b ↔ edge b.1<K b:=by
  rw [h.floor,C,div_pos_iff_of_pos_right (sq_pos_of_pos h.width),mul_pos_iff_of_pos_right (sq_pos_of_pos h.tp),sub_pos,div_lt_iff₀ h.pos]
end Square
namespace Chart
variable (h:Chart b)
include h
theorem huge:5<X b:=by
  have hp:1<edge b.1:=by rw [edge,lt_div_iff₀ h.1.den];linarith only [h.1.1.1]
  have hu:b.2^2<1:=by nlinarith only [h.1.2.1,h.1.2.2]
  have he:1<K b:=hp.trans h.2
  unfold K at he
  linarith only [he,mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right h.1.1.1 hu) h.1.pos,
    mul_lt_mul_of_pos_right h.1.1.2 h.1.pos]
theorem narrow:Q b<1/5:=by
  rw [Q,div_lt_iff₀ h.1.scale]
  linarith only [h.huge,h.1.length,h.1.1.2,mul_lt_of_lt_one_right h.1.1.1 h.1.2.2]
theorem pos:0<A b:=by
  have ht:1/2<T b:=by rw [T,←one_div,lt_div_iff₀ (by linarith only [h.1.qp])];linarith only [h.narrow]
  rw [A,sub_pos,lt_div_iff₀ h.1.1.1]
  linarith only [ht,h.1.1.2]
theorem cp:0<C b:=h.1.eq_C.mpr h.2
end Chart
end Chambers.Sct.Jump.Shoal.Cove
